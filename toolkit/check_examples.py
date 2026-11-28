"""Elaborate the toolkit examples and audit the axioms of every new declaration.

Run lake build in toolkit/ first. Then run this script from that directory.
The audit inventories declarations by their compiled module, including private
and generated declarations. Example objects live in a temporary directory.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time


FORBIDDEN = re.compile(rb"\b(?:sorry|admit|native_decide)\b")
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}
MODULE_RESULT = re.compile(r"MODULE ([A-Za-z0-9_.]+) (\d+)")
AXIOM_RESULT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
AUDIT_BODY = """
open Lean Elab Command

elab "print_toolkit_axioms" : command => do
  let env ← getEnv
  let modules : Array Name := #[MODULES]
  let constants := env.constants.toList
  for mod in modules do
    let some index := env.getModuleIdx? mod
      | throwError "missing audit module {mod}"
    let names := constants.foldl (init := #[]) fun names (name, _) =>
      if env.getModuleIdxFor? name == some index then names.push name else names
    logInfo m!"MODULE {mod} {names.size}"
    for name in names.qsort Name.lt do
      elabCommand (← BACKTICK(#print axioms $(mkIdent name)))

print_toolkit_axioms
""".replace("BACKTICK", chr(96))


def run(lake, toolkit, args, extra_path=None):
    env = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"}}
    if extra_path is not None:
        env["LEAN_PATH"] = str(extra_path)
    command = [lake, "env", "lean", "--trust=0", "-DwarningAsError=true", "--json", *args]
    start = time.monotonic()
    proc = subprocess.run(command, cwd=toolkit, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return {
        "command": [str(arg) for arg in command],
        "exit_code": proc.returncode,
        "seconds": round(time.monotonic() - start, 2),
        "stdout": proc.stdout.decode("utf-8", errors="replace"),
        "stdout_sha256": hashlib.sha256(proc.stdout).hexdigest(),
    }


def read_axioms(stdout, expected):
    audited = {}
    count = None
    for line in stdout.splitlines():
        message = json.loads(line)["data"]
        header = MODULE_RESULT.fullmatch(message)
        if header is not None:
            mod, count = header.group(1), int(header.group(2))
            if mod in audited or mod not in expected:
                raise ValueError(f"Unexpected audit module {mod}")
            audited[mod] = {"count": count, "declarations": {}}
            continue
        row = AXIOM_RESULT.fullmatch(message)
        if count is None or row is None:
            raise ValueError(f"Unexpected Lean output: {message}")
        name = row.group(1)
        axioms = sorted(axiom.strip() for axiom in (row.group(2) or "").split(",") if axiom.strip())
        declarations = audited[mod]["declarations"]
        if name in declarations or set(axioms) - ALLOWED:
            raise ValueError(f"Invalid axiom entry for {name}: {axioms}")
        declarations[name] = axioms
    if audited.keys() != set(expected):
        raise ValueError(f"Missing audit modules: {set(expected) - audited.keys()}")
    for mod, row in audited.items():
        if row["count"] != len(row["declarations"]):
            raise ValueError(f"Incomplete axiom inventory for {mod}")
        if mod.startswith("PionToolkit.") and row["count"] != 0:
            raise ValueError(f"Expected an import-only facade in {mod}")
        if mod.startswith("examples.") and row["count"] < 2:
            raise ValueError(f"Expected named positive and negative theorems in {mod}")
    return audited


def audit(toolkit, lake, receipt):
    facades = sorted((toolkit / "PionToolkit").glob("*.lean"))
    examples = sorted((toolkit / "examples").glob("*.lean"))
    if not facades or [p.stem for p in facades] != [p.stem for p in examples]:
        raise ValueError("Expected one named example file per toolkit facade")
    receipt["sources_sha256"] = {}
    for file in [*facades, *examples]:
        data = file.read_bytes()
        if FORBIDDEN.search(data):
            raise ValueError(f"Forbidden proof shortcut in {file}")
        receipt["sources_sha256"][file.relative_to(toolkit).as_posix()] = hashlib.sha256(data).hexdigest()
    modules = [*(f"PionToolkit.{p.stem}" for p in facades), *(f"examples.{p.stem}" for p in examples)]
    receipt["examples"] = {}
    with tempfile.TemporaryDirectory(prefix="pion-toolkit-") as directory:
        scratch = Path(directory)
        objects = scratch / "examples"
        objects.mkdir()
        for source in examples:
            name = source.relative_to(toolkit).as_posix()
            obj = objects / f"{source.stem}.olean"
            result = run(lake, toolkit, ["--root=.", "-o", obj, name])
            receipt["examples"][name] = result
            if result["exit_code"] != 0 or not obj.is_file():
                raise RuntimeError(f"Elaboration failed for {name}:\n{result['stdout']}")
            result["olean_sha256"] = hashlib.sha256(obj.read_bytes()).hexdigest()
        probe = scratch / "Audit.lean"
        imports = "\n".join(["import Lean", *(f"import {mod}" for mod in modules)])
        probe_text = imports + "\n" + AUDIT_BODY.replace("MODULES", ", ".join(chr(96) + mod for mod in modules))
        probe.write_text(probe_text, encoding="utf-8", newline="\n")
        result = run(lake, toolkit, [f"--root={scratch}", probe], extra_path=scratch)
        receipt["axiom_audit"] = {
            **result,
            "audit_source_sha256": hashlib.sha256(probe.read_bytes()).hexdigest(),
        }
        if result["exit_code"] != 0:
            raise RuntimeError(f"Lean axiom audit failed:\n{result['stdout']}")
        receipt["axioms_by_module"] = read_axioms(result["stdout"], modules)
    receipt["passed"] = True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolkit", type=Path, default=Path.cwd())
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    receipt = {"passed": False, "allowed_axioms": sorted(ALLOWED)}
    try:
        audit(args.toolkit.resolve(), args.lake, receipt)
    finally:
        if args.output:
            args.output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    counts = {mod: row["count"] for mod, row in receipt["axioms_by_module"].items()}
    print(f"Audited {sum(counts.values())} declarations in {len(counts)} modules.")
    for mod, row in receipt["axioms_by_module"].items():
        for name, axioms in row["declarations"].items():
            print(f"{mod} {name}: {', '.join(axioms) or 'no axioms'}")


if __name__ == "__main__":
    main()
