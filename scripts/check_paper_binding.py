"""Verify the local Overleaf checkout and the companion's bidirectional content binding."""
import argparse
import csv
import hashlib
import io
import json
import re
import subprocess
import sys
import zipfile
from pathlib import Path, PurePosixPath

sys.path.insert(0, str(Path(__file__).resolve().parent))
from arxiv_source import strip_main_tex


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


# JHEP.bst emits entries in citation order. Read literal \cite and \nocite
# commands, including their optional notes, at the point each input is read.
# Comments, quoted source and the embedded filecontents copy of jheppub are inert.
TEX_INERT = re.compile(
    r"\\(?:begin\{(?P<literal>filecontents\*?|verbatim\*?|lstlisting)\}.*?\\end\{(?P=literal)\}"
    r"|verb\*?(?P<delimiter>[^\w\s]).*?(?P=delimiter)|[\\%])|%[^\n]*(?:\n|$)",
    re.DOTALL,
)
TEX_TOKEN = re.compile(
    r"\\(?P<command>[Cc]ite(?:t|p|alt|alp|author|yearpar|year|num)?|nocite|input|include)"
    r"\b\*?\s*(?:\[(?:[^\[\]]|\[[^\[\]]*\])*\]\s*)*"
    r"\{(?P<argument>[^{}]*)\}|\\end\s*\{(?P<end>document)\}"
)
ARXIV = r"(?:\d{4}\.\d{4,5}|[A-Za-z][A-Za-z.-]*/\d{7})(?:v\d+)?"


def tex_citations(paper, head, inputs, name="main.tex", ancestors=()):
    if name in ancestors or name not in inputs:
        raise ValueError(f"recursive or unbound manuscript input: {name}")
    source = read(paper, name, head).decode("utf-8-sig")
    # An escaped percent is literal. A TeX comment consumes the end of the line.
    source = TEX_INERT.sub(lambda m: "" if m[0].startswith("%") else " ", source)
    for token in TEX_TOKEN.finditer(source):
        if token["end"]:
            return True
        command, argument = token["command"], token["argument"]
        if command in ("input", "include"):
            path = PurePosixPath(argument.strip())
            child = str(path if path.suffix else path.with_suffix(".tex"))
            ended = yield from tex_citations(paper, head, inputs, child, (*ancestors, name))
            if ended:
                return True
        else:
            yield from (key.strip() for key in argument.split(","))


def paper_reference_order(paper, head, binding):
    bib = read(paper, "biblio.bib", head).decode("utf-8-sig")
    # The bound database uses literal entry keys and literal eprint identifiers.
    headers = list(re.finditer(r"(?im)^[ \t]*@(\w+)\s*[{(]\s*([^,\s{}()]+)\s*,", bib))
    identifiers = {}
    for index, entry in enumerate(headers):
        if entry[1].lower() in ("comment", "preamble", "string"):
            continue
        key = entry[2]
        if key in identifiers:
            raise ValueError(f"duplicate bibliography key: {key}")
        end = headers[index+1].start() if index+1 < len(headers) else len(bib)
        match = re.search(r'(?i)(?:^|,)\s*eprint\s*=\s*[{"](' + ARXIV + r')[}"]', bib[entry.end()-1:end])
        identifiers[key] = match[1] if match else None

    numbers = {}
    for key in tex_citations(paper, head, binding["paper_inputs"]):
        if key != "*" and key not in identifiers:
            raise ValueError(f"cited key {key!r} is missing from biblio.bib")
        for cited in identifiers if key == "*" else (key,):
            numbers.setdefault(cited, len(numbers) + 1)
    recorded = binding.get("printed_numbers")
    if (not isinstance(recorded, dict) or any(type(n) is not int for n in recorded.values())
            or recorded != numbers):
        actual = recorded if isinstance(recorded, dict) else {}
        different = [k for k in dict.fromkeys([*numbers, *actual])
                     if type(actual.get(k)) is not int or actual.get(k) != numbers.get(k)]
        raise ValueError("printed number table differs from the TeX citation order: " + ", ".join(different))
    return numbers, identifiers


def arxiv_base(identifier):
    return re.sub(r"v\d+$", "", identifier, flags=re.I).lower()


def citation_cells(name, text):
    """Return (location, prose) or (location, (key, printed number, arXiv))."""
    suffix = PurePosixPath(name).suffix.lower()

    def table_cells(columns, values, where):
        if len(columns) != len(values):
            raise ValueError(f"{where}: malformed printed number table row")
        row = dict(zip(columns, values))
        yield where, (row.get("key", "").strip(" \x60"), row["printed number"], row.get("arxiv", ""))
        for field, value in row.items():
            if field not in ("key", "printed number", "arxiv"):
                yield where, value

    if suffix == ".json":
        def strings(obj, where):
            if isinstance(obj, str):
                yield where, obj
            elif isinstance(obj, dict):
                fields = {k.lower().replace("_", " "): v for k, v in obj.items()}
                if "printed number" in fields:
                    yield where, (fields.get("key", ""), fields["printed number"], fields.get("arxiv", ""))
                for k, value in obj.items():
                    if k.lower().replace("_", " ") != "printed number":
                        yield from strings(value, f"{where}.{k}")
            elif isinstance(obj, list):
                for n, value in enumerate(obj):
                    yield from strings(value, f"{where}[{n}]")
        yield from strings(json.loads(text), name)
        return
    if suffix in (".csv", ".tsv"):
        rows = csv.reader(io.StringIO(text, newline=""), delimiter="\t" if suffix == ".tsv" else ",")
        columns = [s.strip().lower().replace("_", " ") for s in next(rows, [])]
        for row in rows:
            where = f"{name}:{rows.line_num}"
            if "printed number" in columns:
                yield from table_cells(columns, row, where)
            else:
                for col, cell in enumerate(row, 1):
                    yield f"{where} (column {col})", cell
        return
    columns = []
    paragraph = []
    for lineno, line in enumerate(text.splitlines(), 1):
        where = f"{name}:{lineno}"
        if suffix != ".md":
            yield where, line
            continue
        if "|" in line:
            cells = [s.strip() for s in re.split(r"(?<!\\)\|", line.strip().strip("|"))]
            header = [s.lower() for s in cells]
            if "printed number" in header:
                columns = header
            elif columns:
                if not all(re.fullmatch("[:-]+", s) for s in cells):
                    yield from table_cells(columns, cells, where)
        else:
            columns = []
        if columns or not line.strip():
            if paragraph:
                yield f"{name}:{lineno-len(paragraph)}", "\n".join(paragraph)
                paragraph = []
        else:
            paragraph.append(line)
    if paragraph:
        yield f"{name}:{lineno+1-len(paragraph)}", "\n".join(paragraph)


def check_printed_numbers(repo, paper, head, binding, revision):
    numbers, identifiers = paper_reference_order(paper, head, binding)
    by_arxiv = {}
    for key in numbers:
        if identifiers[key]:
            by_arxiv.setdefault(arxiv_base(identifiers[key]), set()).add(key)
    key_pattern = "|".join(re.escape(k) for k in sorted(numbers, key=len, reverse=True))
    # Treat a key as a complete token, including internal BibTeX punctuation.
    identity = rf"(?<![\w./:+-])(?:({key_pattern})|(?i:arxiv:\s*)?({ARXIV}))(?![\w/+]|[.:-][\w-])"
    before = re.compile(identity + r"[\x60)\]\s,;:]*$")
    # A comma after a complete citation can introduce the next paper.
    after = re.compile(r"^(?:\s+of the manuscript)?[\s(\x60:]*" + identity)
    # Only use the adjacent identifier in the same prose cell. A single cell
    # can cite different papers. Numeric CAS indices and perturbative orders
    # (aa[1], C^[2], Z^{[2]}) are not citations. Read JSON arrays as data.
    mention = re.compile(r"(?:(?P<label>\b(?:references?|refs?\.?))\s*|(?<![\w^{\\]))"
                         r"\[\s*(?P<bracket>\d+(?:\s*[,–-]\s*\d+)*)\s*\]"
                         r"|\b(?:refs?\.|references?)\s+(?P<plain>\d+)\b", re.I)
    # The README quotes a guide label and supplies its TeX key and arXiv
    # identifier. Exclude only that quoted label from printed-number checks.
    key_note = re.compile(
        r'(?P<quote>"Ref\. (?P<suffix>\d+)") is a mistaken label: it is the manuscript'
        r"'s citation key \x60(?P<key>Ref\d+)\x60, not a printed reference number, and denotes "
        r'[^()\n]*\(arXiv:(?P<arxiv>' + ARXIV + r')\), (?=reference \[\d+\] of the manuscript)'
    )
    count = 0
    files = git(repo, "ls-files", "-z", "--", ".", ":(exclude)lean/**")
    for name in filter(None, files.decode().split("\0")):
        suffix = PurePosixPath(name).suffix.lower()
        raw = git(repo, "show", ":" + name) if revision is not None else (repo / name).read_bytes()
        if b"\0" in raw:
            continue
        for where, cell in citation_cells(name, raw.decode("utf-8-sig")):
            if isinstance(cell, tuple):
                key, printed, arxiv = cell
                digits = re.fullmatch(r"(?:\[(\d+)\]|(\d+))", str(printed).strip())
                arxiv_keys = by_arxiv.get(arxiv_base(arxiv), set()) if arxiv and arxiv != "none" else set()
                if not key and len(arxiv_keys) == 1:
                    key = next(iter(arxiv_keys))
                if key not in numbers or not digits or int(digits[1] or digits[2]) != numbers[key]:
                    raise ValueError(f"{where}: printed number {printed!r} disagrees with key {key!r}")
                if arxiv and arxiv != "none" and key not in arxiv_keys:
                    raise ValueError(f"{where}: arXiv {arxiv} disagrees with key {key}")
                count += 1
                continue
            for match in mention.finditer(cell):
                if name == "README.md" and match["plain"]:
                    note = key_note.match(cell, match.start() - 1) if match.start() else None
                    if note:
                        key = note["key"]
                        if key != "Ref" + note["suffix"] or key not in by_arxiv.get(arxiv_base(note["arxiv"]), ()):
                            raise ValueError(f"{where}: the quoted guide label, TeX key and arXiv identifier disagree")
                        continue
                # In code, numeric arrays are data. In prose a bare single
                # number in brackets needs an identifier, just like 'Ref. n'.
                explicit = bool(match["label"] or match["plain"])
                if not explicit and suffix not in (".md", ".csv", ".tsv", ".json"):
                    continue
                ids = [m for m in (before.search(cell[:match.start()]), after.match(cell[match.end():])) if m]
                number = match["plain"] or match["bracket"]
                if not number.isdigit():
                    if explicit or ids:
                        raise ValueError(f"{where}: cannot identify each paper in {match[0]!r}")
                    continue
                candidates = [{m[1]} if m[1] else by_arxiv.get(arxiv_base(m[2]), set()) for m in ids]
                keys = set.intersection(*candidates) if candidates else set()
                if len(keys) != 1:
                    raise ValueError(f"{where}: cannot identify the paper for {match[0]!r}")
                key = keys.pop()
                if int(number) != numbers[key]:
                    raise ValueError(f"{where}: printed number {match[0]!r} should be [{numbers[key]}] ({key})")
                count += 1
    return len(numbers), count


def check_arxiv_main(paper, head, binding, archive):
    expected = binding["arxiv_main_sha256"]
    stripped = strip_main_tex(read(paper, "main.tex", head))
    if sha(stripped) != expected:
        raise ValueError("arXiv main.tex digest differs from the comment-free bound manuscript")
    if archive is not None:
        with zipfile.ZipFile(archive) as submission:
            if sorted(submission.namelist()) != ["jheppub.sty", "main.bbl", "main.tex"]:
                raise ValueError("unexpected file list in the arXiv source package")
            if submission.read("main.tex") != stripped:
                raise ValueError("the packaged main.tex differs from the bound arXiv source")


def verify(repo, staged=False, arxiv_zip=None):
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
    keys, mentions = check_printed_numbers(repo, paper, head, binding, revision)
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
    required_inputs = {"main.tex", "jheppub.sty", "latexmkrc", "biblio.bib", "JHEP.bst"}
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
    check_arxiv_main(paper, head, binding, arxiv_zip)
    index_changes = git(paper, "diff", "--cached", "--name-only", "-z", head, "--",
                        *inputs, "verification/repo-binding.json")
    if index_changes:
        raise ValueError("the Overleaf index contains pending changes to bound inputs")
    print(f"Paper binding verified at {head} ({len(inputs)} inputs, "
          f"{sum(len(binding[k]) for k in groups)} companion files, {binding['stage']}; "
          f"{keys} citation keys, {mentions} printed reference numbers).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--staged", action="store_true", help="inspect the companion Git index")
    parser.add_argument("--arxiv-zip", type=Path, help="also check main.tex in the submission ZIP")
    args = parser.parse_args()
    try:
        verify(Path(__file__).resolve().parents[1], args.staged, args.arxiv_zip)
    except (ValueError, OSError, TypeError, KeyError, zipfile.BadZipFile) as exc:
        sys.exit(f"Paper binding failed: {exc}")
