"""Replay the paired SymPy and Wolfram checks into a new output directory."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import perf_counter

import sympy as sp
from sympy.parsing.mathematica import parse_mathematica


CAS = Path(__file__).resolve().parent
PROJECT = CAS.parent
GROUPS = ("disk_bg", "seed", "phase_soft", "gap", "dr_action", "qtds")


def read(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8-sig"))


def sha(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def write(path: Path, payload: dict) -> None:
    path.write_text(json.dumps(payload, sort_keys=True, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def compare_phase(left: dict, right: dict) -> dict:
    sym = left["zero_residual_counts_and_witnesses"]
    native = right["zero_residual_counts"] | right["witnesses"]
    assert sym.keys() == native.keys()
    normalized = []
    for key, value in sym.items():
        other = native[key]
        if key == "current_three_claim_residual":
            # The Wolfram generator calls the total invariant sjk inside its local Module.
            other = re.sub(r"\$[0-9]+", "", other).replace("sjk", "sijk")
            assert sp.cancel(sp.sympify(value) - parse_mathematica(other)) == 0
        elif key == "phase_flip_exponent_only_control_at_zero":
            assert value == "-I/2, not 0" and parse_mathematica(other) == -sp.I / 2
        elif key == "adjacent_naive_zero_negative_control":
            assert value == re.sub(r"\$[0-9]+", "", other)
        elif isinstance(value, list) and isinstance(other, str):
            assert value == json.loads(other.replace("{", "[").replace("}", "]")), key
        else:
            assert value == other, (key, value, other)
            continue
        normalized.append(key)
    return {"compared_values": len(sym), "explicit_output_normalizations": normalized,
            "soft_eps2_witnesses": {k: v for k, v in sym.items() if k.endswith("equal_split_eps2_witness")}}


def main() -> None:
    if not __debug__:
        raise RuntimeError("The exact checks require Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="New output directory")
    parser.add_argument("--wolfram", help="Native WolframScript executable")
    parser.add_argument("--check", choices=GROUPS, action="append", help="Replay one or more groups, or all by default")
    args = parser.parse_args()
    wolfram = args.wolfram or shutil.which("wolframscript")
    if not wolfram:
        parser.error("Native WolframScript is required")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    groups = args.check or list(GROUPS)
    provenance = read(CAS / "source-provenance.json")
    receipt = {"status": "RUNNING", "python": sys.version.split()[0], "sympy": sp.__version__,
               "source_provenance_sha256": sha(CAS / "source-provenance.json"), "groups": {}}
    for group in groups:
        if group in receipt["groups"]:
            raise ValueError(f"Group requested twice: {group}")
        for row in provenance["checks"][group]["files"]:
            assert sha(CAS / row["path"]) == row["sha256"], row["path"]
        work = out / group
        work.mkdir()
        steps = {}
        current = {"status": "RUNNING", "steps": steps}
        receipt["groups"][group] = current

        def run(name: str, command: list[str]) -> Path:
            stdout, stderr = work / f"{name}.stdout", work / f"{name}.stderr"
            started = perf_counter()
            with stdout.open("xb") as output, stderr.open("xb") as error:
                finished = subprocess.run(command, cwd=work, stdout=output, stderr=error)
            steps[name] = {"exit_code": finished.returncode, "seconds": round(perf_counter() - started, 3),
                           "stdout_sha256": sha(stdout), "stderr_sha256": sha(stderr)}
            if finished.returncode:
                raise RuntimeError(f"{group}/{name} exited {finished.returncode}; see {stderr}")
            return stdout

        def python(name: str, script: str, *extra: str | Path) -> Path:
            return run(name, [sys.executable, "-B", str(CAS / script), *map(str, extra)])

        def native(name: str, script: str, *extra: str | Path) -> Path:
            return run(name, [wolfram, "-local", "-file", str(CAS / script), *map(str, extra)])

        try:
            if group == "disk_bg":
                sp_json, wl_json = work / "sympy.json", work / "wolfram.json"
                python("sympy", "disk_bg/generate.py", "--out", sp_json)
                # WolframScript's nested Get can garble a non-ASCII Windows path.
                # Keep the generator bytes and use the run directory for its output.
                driver = work / "replay.wls"
                source = (CAS / "disk_bg/generate.wl").read_bytes()
                driver.write_bytes(b'Global`resultPath = "wolfram.json";\n' + source
                                   + b'\nIf[Global`worldsheetDeltaResult["status"] =!= "PASS", Exit[1]];\n')
                native("wolfram", str(driver))
                a, b = read(sp_json), read(wl_json)
                assert a["status"] == b["status"] == "PASS" and a["common"] == b["common"]
                assert {r["id"]: r["passed"] for r in a["checks"]} == {r["id"]: r["passed"] for r in b["checks"]}
                extra = {"wolfram": b["version"], "assertions_each": len(a["checks"]), "exact_common_blocks": list(a["common"])}
            elif group == "seed":
                py_log = python("sympy", "seed/seed_sympy.py")
                wl_log = native("wolfram", "seed/seed_wolfram.wls")
                comparison = work / "comparison.json"
                lean_table = PROJECT / "lean/YMEYM/DiskKernelRows.lean"
                python("compare", "seed/compare_seed.py", py_log, wl_log, lean_table, comparison)
                extra = {"comparison_sha256": sha(comparison), "lean_table_sha256": sha(lean_table)}
            elif group == "phase_soft":
                a = read(python("sympy", "phase_soft/phase_soft_sympy.py"))
                b = read(native("wolfram", "phase_soft/phase_soft_wolfram.wls"))
                extra = {"wolfram": b["wolfram"], **compare_phase(a, b)}
            elif group == "gap":
                a = read(python("sympy", "phase_soft/leading_gap_sympy.py"))
                b = read(native("wolfram", "phase_soft/leading_gap_wolfram.wls"))
                assert a["results"] == b["results"]
                extra = {"wolfram": b["wolfram"], "exact_results": a["results"]}
            elif group == "dr_action":
                a = read(python("sympy", "dr_action/bg_sympy.py"))
                b = read(native("wolfram", "dr_action/planar_wolfram.wls"))
                assert a["data"] == b["data"] and len(a["data"]) == 53
                extra = {"wolfram": b["cas"], "compared_values": len(a["data"]),
                         "assertions": {"sympy": len(a["checks"]), "wolfram": len(b["checks"])},
                         "exact_cut": {k: v for k, v in a["data"].items() if k.startswith("cut8.")}}
            else:
                result = read(python("dual", "finite_source/examples/check.py", "--out", work / "exact", "--wolfram", wolfram))
                assert result["status"] == "CROSS_CAS_CHECKED"
                extra = {"wolfram": result["wolfram_version"], "monomials": result["contact_difference_monomials"],
                         "exact_fields": result["compared_fields"]}
            current.update(status="CROSS_CAS_CHECKED", **extra)
            print(f"{group} passed", flush=True)
        except BaseException:
            current["status"] = receipt["status"] = "FAILED_OR_INTERRUPTED"
            write(out / "receipt.json", receipt)
            raise
    receipt["status"] = "CROSS_CAS_CHECKED"
    write(out / "receipt.json", receipt)


if __name__ == "__main__":
    main()
