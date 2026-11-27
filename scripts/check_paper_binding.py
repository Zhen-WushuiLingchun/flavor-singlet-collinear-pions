"""Verify the local Overleaf checkout and the companion's bidirectional content binding."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path, PurePosixPath


def git(repo, *args):
    result = subprocess.run(["git", "-C", str(repo), *args], capture_output=True)
    if result.returncode:
        raise ValueError(f"git {' '.join(args)} failed in {repo.name}")
    return result.stdout


def sha(data):
    return hashlib.sha256(data).hexdigest()


def safe_path(name):
    if not isinstance(name, str) or not re.fullmatch(r"[\w./-]+", name):
        raise ValueError(f"invalid repository-relative path: {name!r}")
    parts = name.split("/")
    if any(s in ("", ".", "..", ".git") for s in parts):
        raise ValueError(f"invalid repository-relative path: {name!r}")
    return PurePosixPath(name)


def read(repo, name, revision=None):
    path = safe_path(name)
    if revision is not None:
        return git(repo, "show", f"{revision}:{path}")
    target = repo.joinpath(*path.parts).resolve()
    if not target.is_relative_to(repo):
        raise ValueError(f"path leaves {repo.name}: {path}")
    data = target.read_bytes()
    if b"\r\n" in data:
        # Git can check out an LF blob as CRLF on Windows. Keep binary and
        # -text files byte-exact, and accept LF conversion only when Git agrees.
        normalized = data.replace(b"\r\n", b"\n")
        working_id = git(repo, "hash-object", f"--path={name}", "--", str(target)).strip()
        clean_id = subprocess.run(["git", "-C", str(repo), "hash-object", "--stdin"],
                                  input=normalized, capture_output=True, check=True).stdout.strip()
        if clean_id == working_id:
            return normalized
    return data


def check_group(repo, entries, revision):
    if not isinstance(entries, dict) or not entries:
        raise ValueError(f"empty hash group in {repo.name}")
    for name, digest in entries.items():
        if re.fullmatch(r"[0-9a-f]{64}", str(digest)) is None:
            raise ValueError(f"invalid SHA-256 for {name}")
        if sha(read(repo, name, revision)) != digest:
            raise ValueError(f"SHA-256 mismatch: {repo.name}/{name}")


def check_final_receipt(repo, binding, revision):
    """Check the identity of the frozen targets and the export accepted by all six kernels."""
    content = binding["companion_content_commit"]
    if not re.fullmatch("[0-9a-f]{40}", content):
        raise ValueError("invalid companion content commit")
    for group in ("lean_manifests", "concordance", "frozen_statements"):
        check_group(repo, binding[group], content)
    raw = read(repo, "verification/final-93.json", revision)
    if sha(raw) != binding["official_receipt_sha256"]:
        raise ValueError("official receipt differs from the binding")
    receipt = json.loads(raw)
    targets = json.loads(read(repo, "verification/frozen-targets-93.json", content))
    exp = binding["export_sha256"]
    if not re.fullmatch("[0-9a-f]{64}", exp) or exp != receipt["solution_sha256"]:
        raise ValueError("export differs from the binding")
    if (receipt["library_source_commit"] != content or receipt["official_exit_code"] != 0
            or receipt["comparison_count"] != 93 or receipt["cold_build"]["exit_code"] != 0
            or targets["count"] != len({t["name"] for t in targets["targets"]})
            or targets["count"] != 93 or targets["challenge_sha256"] != receipt["challenge_sha256"]):
        raise ValueError("receipt and frozen comparison targets disagree")
    kernels = receipt["kernels"]
    if len(kernels) != 6 or any(k["exit_code"] != 0 or k["solution_sha256"] != exp for k in kernels.values()):
        raise ValueError("six same-export acceptances are required")


def verify(repo, staged=False):
    repo = repo.resolve()
    paper = repo / "paper"
    if Path(git(paper, "rev-parse", "--show-toplevel").decode().strip()).resolve() != paper:
        raise ValueError("paper/ must contain the separate local Overleaf checkout")
    if git(repo, "ls-files", "--", "paper"):
        raise ValueError("the companion index contains paper/ or a gitlink")
    revision = "" if staged else None
    binding = json.loads(read(repo, "docs/paper-binding.json", revision))
    head = git(paper, "rev-parse", "HEAD").decode().strip()
    if not re.fullmatch(r"[0-9a-f]{40}", head) or binding["overleaf_commit"] != head:
        raise ValueError("Overleaf HEAD differs from docs/paper-binding.json")
    groups = ("lean_manifests", "concordance", "frozen_statements")
    if binding["schema_version"] != 1:
        raise ValueError("unsupported companion binding schema")
    required = {
        "concordance": {"docs/paper-lean-cas.csv"},
        "frozen_statements": {f"docs/contracts/{name}.lean.txt" for name in
                              ("scalar-eight", "dr-statements", "double-soft-statements",
                               "batch2-statements", "batch2-fixtures")},
        "lean_manifests": {f"lean/{name}-manifest.json" for name in
                           ("source", "dr-source", "pion-projection", "migration", "double-soft", "batch2")},
    }
    final = binding["stage"] == "final-93"
    if final:
        required["frozen_statements"].update(
            f"docs/contracts/{name}.lean.txt" for name in ("batch3-statements", "batch3-supplement", "conversion-3-52"))
        required["lean_manifests"].add("lean/round8-manifest.json")
    for group in groups:
        if not required[group].issubset(binding[group]):
            raise ValueError(f"missing required file in {group}")
        check_group(repo, binding[group], revision)
    if final:
        check_final_receipt(repo, binding, revision)
    inputs = binding["paper_inputs"]
    if not {"main.tex", "manuscript_section_revised.tex", "jheppub.sty", "latexmkrc"} <= inputs.keys():
        raise ValueError("one of the manuscript inputs is missing")
    for source in (head, None):
        check_group(paper, inputs, source)
        raw = read(paper, "verification/repo-binding.json", source)
        if sha(raw) != binding["overleaf_binding_sha256"]:
            raise ValueError("Overleaf binding file has changed")
        reverse = json.loads(raw)
        if reverse["schema_version"] != 1 or reverse["stage"] != binding["stage"]:
            raise ValueError("binding versions or verification stages differ")
        for group in ("lean_manifests", "concordance"):
            if reverse[group] != binding[group]:
                raise ValueError(f"Overleaf and companion disagree on {group}")
        if final and any(reverse[key] != binding[key] for key in
                         ("companion_content_commit", "export_sha256", "official_receipt_sha256")):
            raise ValueError("Overleaf and companion identify different verified exports")
    index_changes = git(paper, "diff", "--cached", "--name-only", "-z", head, "--",
                        *inputs, "verification/repo-binding.json")
    if index_changes:
        raise ValueError("the Overleaf index contains pending changes to bound inputs")
    print(f"Paper binding verified at {head} ({len(inputs)} inputs, "
          f"{sum(len(binding[k]) for k in groups)} companion files, {binding['stage']}).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--staged", action="store_true", help="inspect the companion Git index")
    args = parser.parse_args()
    try:
        verify(Path(__file__).resolve().parents[1], args.staged)
    except (ValueError, OSError, TypeError, KeyError) as exc:
        sys.exit(f"Paper binding failed: {exc}")
