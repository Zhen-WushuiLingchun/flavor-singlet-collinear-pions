"""Exercise the root selection used to export a Lean library for kernel replay."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def exported_names(path):
    names = {0: ()}
    declared = set()
    with path.open("rb") as stream:
        header = json.loads(next(stream))["meta"]
        if header["format"]["version"] != "3.1.0":
            raise ValueError("Expected Lean export format 3.1.0")
        for line in stream:
            record = json.loads(line)
            if "in" in record:
                component = record.get("str") or record["num"]
                part = component["str"] if "str" in component else component["i"]
                names[record["in"]] = (*names[component["pre"]], part)
            elif "inductive" in record:
                for group in ("types", "ctors", "recs"):
                    for item in record["inductive"][group]:
                        declared.add(names[item["name"]])
            elif any(kind in record for kind in ("def", "thm", "opaque", "axiom", "quot")):
                item = next(iter(record.values()))
                declared.add(names[item["name"]])
    return header, declared


def check(lean, driver, work):
    source = work / "SelectionProbe.lean"
    shutil.copyfile(Path(__file__).with_name(source.name), source)
    env = {**os.environ, "LEAN_PATH": str(work)}
    env.pop("LEAN_SRC_PATH", None)
    subprocess.run([lean, "--trust=0", "-o", "SelectionProbe.olean", source.name],
                   cwd=work, env=env, check=True)
    (work / "modules.txt").write_text("SelectionProbe\n", encoding="utf-8")
    theorem = ("SelectionProbe", "halveSteps_zero")
    definition = ("SelectionProbe", "halveSteps")
    unsafe = ("SelectionProbe", "runtimeOnly")

    def invoke(tag, parts, expect_rejection=False):
        roots = work / f"{tag}-roots.ndjson"
        out = work / f"{tag}-export.ndjson"
        roots.write_text(json.dumps(parts) + "\n", encoding="utf-8")
        command = [lean, "--trust=0", "--run", str(driver), "modules.txt",
                   roots.name, f"{tag}-inventory.ndjson"]
        with out.open("wb") as stdout:
            proc = subprocess.run(command, cwd=work, env=env, stdout=stdout, stderr=subprocess.PIPE)
        if expect_rejection:
            expected = "unsafe or partial required declaration " + ".".join(map(str, parts))
            if not proc.returncode or expected not in proc.stderr.decode("utf-8", "replace"):
                raise ValueError(f"Unexpected rejection result for {tag}: {proc.returncode} {proc.stderr!r}")
        elif proc.returncode:
            raise ValueError(f"Export failed: {proc.stderr!r}")
        return out, proc.returncode

    successful, rc = invoke("mathematics", theorem)
    header, emitted = exported_names(successful)
    with (work / "mathematics-inventory.ndjson").open(encoding="utf-8") as stream:
        inventory = list(map(json.loads, stream))
    required = {tuple(row["parts"]) for row in inventory if not (row["unsafe"] or row["partial"])}
    partial = {tuple(row["parts"]) for row in inventory if row["partial"]}
    if not ({theorem, definition} <= required <= emitted):
        raise ValueError("A mathematical definition or theorem was lost")
    if unsafe in emitted or not partial or partial & emitted:
        raise ValueError("Unexpected auxiliary root selection")
    helper = next(p for p in sorted(partial) if p[:-1] == definition)
    _, partial_rc = invoke("explicit-partial", helper, True)
    _, unsafe_rc = invoke("explicit-unsafe", unsafe, True)
    return {"lean": header["lean"], "driver_sha256": digest(driver), "fixture_sha256": digest(source),
            "checked_project_roots": len(required), "excluded_partial": sorted(partial),
            "safe_export_exit": rc, "explicit_partial_exit": partial_rc, "explicit_unsafe_exit": unsafe_rc}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--driver", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="lean-export-root-probe-") as tmp:
        report = check(args.lean, args.driver.resolve(), Path(tmp))
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
