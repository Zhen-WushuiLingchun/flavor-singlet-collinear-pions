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
    """Bind the frozen targets, original official run and final Nanoda verdict to one export."""
    content = binding["companion_content_commit"]
    if not re.fullmatch("[0-9a-f]{40}", content):
        raise ValueError("invalid companion content commit")
    for group in ("lean_manifests", "concordance", "frozen_statements"):
        check_group(repo, binding[group], content)
    raw = read(repo, "verification/final-93.json", revision)
    if sha(raw) != binding["verification_receipt_sha256"] or raw != read(repo, "verification/final-93.json", content):
        raise ValueError("verification receipt differs from the bound content")
    receipt = json.loads(raw)
    targets = json.loads(read(repo, "verification/frozen-targets-93.json", content))
    exp = binding["export_sha256"]
    if not re.fullmatch("[0-9a-f]{64}", exp) or exp != receipt["solution_sha256"]:
        raise ValueError("export differs from the binding")
    source = receipt["library_source_commit"]
    if not re.fullmatch("[0-9a-f]{40}", source):
        raise ValueError("invalid library source commit")
    tree = git(repo, "rev-parse", source + ":lean").decode().strip()
    if tree != receipt["lean_tree"] or tree != git(repo, "rev-parse", content + ":lean").decode().strip():
        raise ValueError("the bound content and verified source have different Lean trees")
    if git(repo, "diff", "--cached", "--name-only", content, "--", "lean") or git(repo, "diff", "--name-only", "--", "lean"):
        raise ValueError("the Lean index or working tree differs from the verified content")
    frozen_names = [entry["name"] for entry in targets["targets"]]
    official = receipt["original_official_run"]
    if (targets["count"] != 93 or len(frozen_names) != 93 or len(set(frozen_names)) != 93
            or sorted(official["compared_targets"]) != sorted(frozen_names)
            or receipt["cold_build"]["modules"] != 1134 or receipt["cold_build"]["exit_code"] != 0
            or targets["challenge_sha256"] != receipt["challenge_sha256"]
            or official["comparison_count"] != 93 or official["exit_code"] != 1):
        raise ValueError("original official run or cold build disagrees with the frozen targets")
    peers = {"Lean default", "Lean paranoid", "lean4lean", "con-leche", "con-ron"}
    exits = official["kernel_exits"]
    if set(exits) != peers | {"nanoda"} or any(exits[k] != 0 for k in peers) or exits["nanoda"] != 137:
        raise ValueError("the original five native verdicts and Nanoda OOM are required")
    last = receipt["final_nanoda"]
    for run in (official, last):
        if run["solution_sha256"] != exp or run["challenge_sha256"] != targets["challenge_sha256"]:
            raise ValueError("runs refer to different exports or challenges")
        if not re.fullmatch("[0-9a-f]{64}", run["source_receipt_sha256"]):
            raise ValueError("missing run receipt digest")
    if (last["threads"] != 1 or last["binary_sha256"] != official["nanoda_binary_sha256"]
            or not re.fullmatch("[0-9a-f]{64}", last["binary_sha256"])):
        raise ValueError("final Nanoda binary or worker count differs")
    if (last["outer_sandbox_sha256"] != official["sandbox_sha256"]
            or last["mode"] != "supplemental" or last["address_space_limit"] != "unlimited"
            or last["core_limit_bytes"] != 0 or last["existing_swap_kib"] != 16777216):
        raise ValueError("final Nanoda invocation does not match its approved runtime settings")
    if (last["disposition_authority"] != "L-046" or last["original_automatic_status"] != "INDETERMINATE_UNEXPECTED_EXIT"
            or last["windows_dump_inventory_unchanged"] is not False or last["new_nanoda_dump_count"] != 0
            or len(last["new_windows_dumps"]) != 1 or not last["new_windows_dumps"][0].endswith("_usr_lib_snapd_snapd-7.dmp")):
        raise ValueError("original automatic status or crash-dump attribution differs from the disposition")
    if any(not re.fullmatch("[0-9a-f]{64}", last[key]) for key in ("pid_mapping_sha256", "kernel_observation_sha256")):
        raise ValueError("missing Nanoda PID mapping or kernel observation digest")
    message = f"Out of memory: Killed process {last['kernel_global_pid']} (nanoda_bin)"
    if (last["verdict"] != "out_of_memory" or last["native_exit_code"] != 137 or last["kernel_global_pid"] != 7308
            or not any(message in line for line in last["matched_kernel_messages"])):
        raise ValueError("the final Nanoda verdict requires the kernel OOM record for the observed process")
    if receipt["accepted_kernel_count"] != len(peers):
        raise ValueError("five checkers accepted the export")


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
    if binding["stage"] not in ("working-binding", "final-93"):
        raise ValueError("unrecognized verification stage")
    final = binding["stage"] == "final-93"
    if not final and git(repo, "ls-files", "--", "verification/final-93.json"):
        raise ValueError("the final receipt requires a final binding")
    if final:
        required["concordance"].add("docs/concordance-inputs.md")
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
    required_inputs = {"main.tex", "manuscript_section_revised.tex", "jheppub.sty", "latexmkrc",
                       "biblio.bib", "JHEP.bst"}
    if not required_inputs <= inputs.keys():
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
                         ("companion_content_commit", "export_sha256", "verification_receipt_sha256")):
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
