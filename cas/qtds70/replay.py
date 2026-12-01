"""Run the nine-state QTDS check and compare exact coefficients across CAS engines."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from time import perf_counter


HERE = Path(__file__).resolve().parent
PHASES = ("sympy-field", "wolfram-field", "sympy-mapped", "wolfram-mapped")
SOURCES = ("checks_sympy.py", "checks_wolfram.wls", "qtds_core/gen_part3.py",
           "qtds_core/gen_part4.py", "replay.py", "requirements.txt")
WORD = tuple(range(1, 9))
PAIRS = tuple(combinations(WORD, 2))
TAGS = tuple("".join(map(str, labels)) for labels in combinations(WORD, 4))
CURRENT_WORDS = tuple("".join(str(WORD[(start+i) % len(WORD)]) for i in range(length))
                      for length in (3, 5) for start in range(len(WORD)))
MAP = "s_ij=(19i+7j)u+(11i-13j)v+ij+i+j, 1<=i<j<=n"
NORMALIZATION = {
    "pair": "s_ij=2*k_i.k_j",
    "source_momentum": "P=-sum_i k_i",
    "physical_tag": "t_i=-sum_(j!=i) s_ij",
    "propagator": "-1/K_w^2",
    "W4": "t1*t2*t3*t4/12",
}


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def read(path):
    return json.loads(path.read_bytes())


def write(path, value):
    temporary = path.with_suffix(".tmp")
    temporary.write_bytes((json.dumps(value, indent=2) + "\n").encode("utf-8"))
    temporary.replace(path)


def expect(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label}: observed {actual!r}, expected {expected!r}")


def terms(rows):
    result = {}
    for monomial, value in rows:
        key = tuple(sorted(monomial)) if monomial and isinstance(monomial[0], str) else tuple(monomial)
        if key in result or Fraction(value) == 0:
            raise ValueError(f"Repeated or zero term: {monomial} = {value}")
        result[key] = Fraction(value)
    return result


def compare_terms(actual, expected, label):
    for monomial in sorted(actual.keys() | expected.keys()):
        expect(actual.get(monomial, 0), expected.get(monomial, 0), f"{label}, term {monomial}")


def compare_field(left, right):
    for result in (left, right):
        expect(result["free_sij"], len(PAIRS), "independent pair invariants")
        expect(result["source_mass_constraint"], "none", "source virtuality constraint")
        expect(result["excluded_loci"], [f"K_{word}^2" for word in CURRENT_WORDS], "excluded loci")
        expect(result["formal_currents"], list(CURRENT_WORDS), "formal current alphabet")
        expect([run["orientation"] for run in result["runs"]], [1, -1], "alternating assignments")
    for sympy, wolfram in zip(left["runs"], right["runs"], strict=True):
        orientation = sympy["orientation"]
        for run in (sympy, wolfram):
            expect(run["cyclic_source_partitions"], 29, "source partitions")
            expect(sorted(run["current_residuals"]), sorted(CURRENT_WORDS), "current coverage")
            expect(sorted(run["source_t_subset_residuals"]), list(TAGS), "tag residual coverage")
            expect(sorted(run["coefficients"]), list(TAGS), "source coefficient coverage")
            for word, residual in run["current_residuals"].items():
                expect(Fraction(residual), 0, f"assignment {orientation}, current {word}")
            for tag, residual in run["source_t_subset_residuals"].items():
                expect(Fraction(residual), 0, f"assignment {orientation}, source tags {tag}")
        for tag in TAGS:
            values = [terms(run["coefficients"][tag][side]) for run in (sympy, wolfram)
                      for side in ("cayley", "qtds")]
            for value, representation in zip(values[1:], ("SymPy QTDS", "Wolfram Cayley", "Wolfram QTDS")):
                compare_terms(value, values[0], f"assignment {orientation}, tags {tag}, {representation}")
    return {"independent_pair_invariants": len(PAIRS), "orientations": [1, -1],
            "source_partitions_each": 29, "current_dictionary_residuals_each": len(CURRENT_WORDS),
            "squarefree_source_coefficients_each": len(TAGS), "residual": "0"}


def compare_mapped(left, right):
    expected_p_squared = {(1, 0): sum(19*i+7*j for i, j in PAIRS),
                          (0, 1): sum(11*i-13*j for i, j in PAIRS),
                          (0, 0): sum(i*j+i+j for i, j in PAIRS)}
    base = left["amplitude_canonical"]
    for result in (left, right):
        expect(result["orientation"], 1, "mapped alternating assignment")
        expect(result["map"], MAP, "bivariate map")
        expect(result["variables"], ["u", "v"], "bivariate variable order")
        expect(Fraction(result["mapped_residual"]), 0, "mapped residual")
        expect(terms(result["P_squared"]["numerator"]), expected_p_squared, "mapped P squared numerator")
        expect(terms(result["P_squared"]["denominator"]), {(0, 0): 1}, "mapped P squared denominator")
        for side in ("amplitude_canonical", "amplitude_qtds_canonical"):
            for part in ("numerator", "denominator"):
                compare_terms(terms(result[side][part]), terms(base[part]), f"mapped {side} {part}")
    if not base["numerator"] or not base["denominator"]:
        raise ValueError("The normalization check requires a nonzero amplitude")
    return {"variables": ["u", "v"], "orientation": 1, "numerator_terms": len(base["numerator"]),
            "denominator_terms": len(base["denominator"]), "residual": "0"}


def compare(results):
    for phase, data in results.items():
        expect(data["mode"], phase.split("-")[1], "phase mode")
        expect(data["pions"], len(WORD), "pion multiplicity")
        expect(data["normalization"], NORMALIZATION, "normalization")
    return {"field": compare_field(results["sympy-field"], results["wolfram-field"]),
            "mapped": compare_mapped(results["sympy-mapped"], results["wolfram-mapped"])}


def run_phase(out, phase, wolfram):
    engine, mode = phase.split("-")
    folder = out / phase
    folder.mkdir(exist_ok=True)
    attempt = folder / f"attempt-{len(list(folder.glob('attempt-*'))) + 1:03d}"
    attempt.mkdir()
    output = f"{phase}.json"
    env = os.environ.copy()
    if engine == "sympy":
        command = [sys.executable, "-B", str(HERE / "checks_sympy.py"), mode, output]
        published_command = ["python", "-B", "cas/qtds70/checks_sympy.py", mode, output]
        env["SYMPY_GROUND_TYPES"] = "flint"
    else:
        command = [wolfram, "-local", "-file", str(HERE / "checks_wolfram.wls")]
        published_command = ["wolframscript", "-local", "-file", "cas/qtds70/checks_wolfram.wls"]
        env["QTDS70_MODE"] = mode
    started = perf_counter()
    stdout = attempt / "stdout.txt"
    stderr = attempt / "stderr.txt"
    with stdout.open("xb") as log, stderr.open("xb") as errors:
        finished = subprocess.run(command, cwd=attempt, env=env, stdout=log, stderr=errors)
    elapsed = perf_counter()-started
    result_path = attempt / output
    if finished.returncode or not result_path.is_file():
        raise RuntimeError(f"{phase} exited {finished.returncode}; inspect {attempt}")
    result = read(result_path)
    step = {"command": published_command, "cwd_relative_to_run": attempt.relative_to(out).as_posix(),
            "exit_code": finished.returncode, "wall_seconds": round(elapsed, 3),
            "kernel_seconds": round(result["elapsed_seconds"], 6), "software": result["software"],
            "output": result_path.relative_to(out).as_posix(), "sha256": sha(result_path)}
    if engine == "wolfram":
        step["environment"] = {"QTDS70_MODE": mode}
    return step, result


def run(out, resume, wolfram):
    if resume:
        if not out.is_dir():
            raise FileNotFoundError(f"Missing run directory: {out}")
    else:
        out.mkdir(parents=True)
    receipt_path = out / "receipt.json"
    source_hashes = {name: sha(HERE / name) for name in SOURCES}
    if receipt_path.is_file() and resume:
        receipt = read(receipt_path)
        expect(receipt["source_sha256"], source_hashes, "checkpoint source hashes")
    else:
        receipt = {"started_utc": now(), "source_sha256": source_hashes, "phases": {}}
    completed = receipt.get("status") == "CROSS_CAS_CHECKED"
    if not completed:
        receipt["status"] = "RUNNING"
        write(receipt_path, receipt)
    results = {}
    try:
        for phase in PHASES:
            if phase in receipt["phases"]:
                old = receipt["phases"][phase]
                result_path = out / old["output"]
                expect(sha(result_path), old["sha256"], f"{phase} checkpoint output hash")
                results[phase] = read(result_path)
            else:
                if completed:
                    raise ValueError(f"Completed receipt is missing {phase}")
                receipt["phases"][phase], results[phase] = run_phase(out, phase, wolfram)
                write(receipt_path, receipt)
        comparison = compare(results)
    except (Exception, KeyboardInterrupt) as error:
        if not completed:
            receipt["status"] = "FAILED_OR_INTERRUPTED"
            write(receipt_path, receipt)
        if isinstance(error, ValueError):
            with (out / "mismatch.txt").open("a", encoding="utf-8") as log:
                log.write(f"{now()} {error}\n")
        raise
    if completed:
        expect(comparison, receipt["comparison"], "completed comparison")
    else:
        receipt.update(status="CROSS_CAS_CHECKED", completed_utc=now(), comparison=comparison)
        write(receipt_path, receipt)
    return comparison


def verify_recorded():
    receipt = read(HERE / "verification.json")
    expect(receipt["status"], "CROSS_CAS_CHECKED", "recorded status")
    expect(sorted(receipt["source_sha256"]), sorted(SOURCES), "recorded source coverage")
    for path, digest in receipt["source_sha256"].items():
        expect(sha(HERE / path), digest, f"recorded source hash {path}")
    results = {}
    for phase in PHASES:
        step = receipt["phases"][phase]
        expect(step["exit_code"], 0, f"recorded exit code {phase}")
        path = HERE / step["output"]
        expect(sha(path), step["sha256"], f"recorded output hash {phase}")
        results[phase] = read(path)
    result = compare(results)
    expect(result, receipt["comparison"], "recorded comparison")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path, help="directory for a fresh run")
    mode.add_argument("--verify-recorded", action="store_true", help="verify the packaged exact outputs")
    parser.add_argument("--resume", action="store_true", help="reuse completed phases with verified hashes")
    parser.add_argument("--wolfram", help="path to the native WolframScript executable")
    args = parser.parse_args()
    if args.verify_recorded:
        if args.resume:
            parser.error("--resume requires --out")
        result = verify_recorded()
    else:
        wolfram = args.wolfram or shutil.which("wolframscript")
        if not wolfram:
            parser.error("A native WolframScript executable is required")
        result = run(args.out.resolve(), args.resume, str(Path(wolfram).resolve()))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
