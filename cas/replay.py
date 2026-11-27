"""Replay the Round 8 exact comparisons in a new, self-contained run directory."""

from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

from compare_appendix import compare


HERE = Path(__file__).resolve().parent
INPUTS = HERE / "inputs"
WOLFRAM = HERE / "wolfram"
FROZEN = HERE / "frozen"


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    with path.open("x", encoding="utf-8") as out:
        json.dump(value, out, indent=2)
        out.write("\n")


def execute(command, cwd, label):
    result = subprocess.run(command, cwd=cwd, capture_output=True)
    (cwd / f"{label}.stdout").write_bytes(result.stdout)
    (cwd / f"{label}.stderr").write_bytes(result.stderr)
    if result.returncode != 0:
        raise RuntimeError(f"Exit {result.returncode}, see {cwd / (label + '.stderr')}")
    return result.stdout


def python_script(name, args, cwd, label="python"):
    return execute([sys.executable, "-B", "-X", "utf8", str(HERE / name), *map(str, args)], cwd, label)


def native(name, cwd):
    script = WOLFRAM / name
    shutil.copyfile(script, cwd / name)
    return execute(["wolframscript", "-file", name], cwd, "wolfram")


def appendix_a(work):
    python_script("capture_frozen.py", [work / "frozen-python"], work)
    expected = read(INPUTS / "appendix-a.json")
    inputs = read(work / "frozen-python/inputs.json")
    assert inputs == expected
    shutil.copyfile(INPUTS / "appendix-a.json", work / "inputs.json")
    native("appendix-a.wls", work)
    fresh = read(work / "wolfram-results.json")
    assert fresh["results"] == read(INPUTS / "appendix-a-wolfram.json")["results"]
    counts, domains, _ = compare(inputs, fresh)
    assert domains == read(HERE / "round8-appendix-a.json")["ungeneric_cut_differences"]
    return {"wolfram": fresh["version"], "counts": counts, "multi_channel_intersections": domains}


def pfaffian(work):
    shutil.copyfile(INPUTS / "check23-exact-inputs.json", work / "check23-exact-inputs.json")
    native("check23_wolfram.wl", work)
    actual = read(work / "check23-wolfram-results.json")
    prior = read(INPUTS / "check23-wolfram-results.json")
    for key in ("minor", "reduced", "psi"):
        assert actual[key] == prior[key], key
    python_script("qualify_pfaffian.py", [work], work)
    reference = read(HERE / "check23-reviewed.json")
    candidate = read(work / "check23-reviewed.json")
    for key in ("frozen_original", "witness_input_sha256", "invalid_frozen_pairs", "degenerate_branch",
                "nondegenerate", "scattering", "psi_changes", "negative"):
        assert reference[key] == candidate[key], key
    return {"wolfram": actual["wolfram"], "sympy": candidate["sympy"],
            "minor": len(actual["minor"]), "scattering": len(candidate["scattering"]),
            "psi_deletion_changes": sum(len(x["values"]) for x in candidate["psi_changes"])}


def check22_domains(work):
    python_script("check22_domains.py", [work / "domain-replay"], work)
    produced = work / "domain-replay"
    assert read(produced / "inputs.json") == read(INPUTS / "check22-domains.json")
    actual = read(produced / "comparison.json")
    expected = read(HERE / "round8-check22-domains.json")
    for key in ("paper_lines", "frozen_laurent_orders", "cases"):
        assert actual[key] == expected[key], key
    return {"wolfram": actual["wolfram"], "sympy": actual["sympy"],
            "original_rows": actual["original_rows"], "added_regular_cut_rows": actual["new_single_cut_samples"]}


def residues(work):
    python_script("replay_frozen_residues.py", [work / "residue-replay"], work)
    produced = work / "residue-replay"
    assert read(produced / "residue-inputs.json") == read(INPUTS / "residue-inputs.json")
    actual = read(produced / "comparison.json")
    expected = read(HERE / "round8-residues.json")
    for key in ("expected_cases", "nonzero", "paired_exact_values"):
        assert actual[key] == expected[key], key
    return {"wolfram": actual["version"], "cases": actual["expected_cases"], "nonzero": actual["nonzero"]}


def conversion(work):
    name = "check_30_conversion.py"
    original = FROZEN / "conversion" / name
    shutil.copyfile(original, work / name)
    execute([sys.executable, "-B", "-X", "utf8", name], work, "python")
    frozen = read(FROZEN / "conversion/check_30_conversion.json")
    actual = read(work / "check_30_conversion.json")
    assert actual["parts"] == frozen["parts"] and actual["status"] == "PASS"
    values = json.loads(native("conversion.wls", work))
    expected = read(HERE / "round8-conversion.json")["data"]
    assert {k: v for k, v in values.items() if k != "version"} == {
        k: v for k, v in expected.items() if k != "version"}
    assert values["rows"] == [[r["k.P"], r["lhs"], r["rhs"]]
                             for r in actual["parts"]["B_embedding"]["rows"]]
    return {"wolfram": values["version"], "sympy": actual["sympy"], "cases": len(values["rows"]),
            "coefficients": [values[k] for k in ("numeratorCoefficient", "denominatorCoefficient", "residual")]}


def soft_shift(work):
    python_script("check_soft_cas.py", [work / "soft-shift.json"], work)
    actual = read(work / "soft-shift.json")
    assert actual["data"] == read(HERE / "round8-soft-shift.json")["data"]
    return {"wolfram": actual["wolfram"], "sympy": actual["sympy"],
            "common_shift_values": sum(map(len, actual["data"]["common_shift"].values()))}


def assembly(work):
    python_script("check_assembly_cas.py", [work / "assembly-replay"], work)
    produced = work / "assembly-replay"
    assert read(produced / "assembly-inputs.json") == read(INPUTS / "assembly-inputs.json")
    actual = read(produced / "receipt.json")
    expected = read(HERE / "round8-assembly.json")
    for key in ("matched_frozen_fields", "values", "soft_path", "face_forms"):
        assert actual[key] == expected[key], key
    return {"wolfram": actual["wolfram"], "sympy": actual["sympy"],
            "projected_tree_values": actual["projected_tree_values"],
            "cayley_tree_values": actual["cayley_tree_values"]}


def elementary(work):
    native("batch3-elementary.wl", work)
    actual = read(work / "identities.json")
    assert actual == read(HERE / "batch3-elementary.json")
    return {"status": "REPLAYED_HISTORICAL_WOLFRAM", "records": [x["id"] for x in actual]}


SUITES = {
    "appendix-a": appendix_a, "pfaffian": pfaffian, "residues": residues, "conversion": conversion,
    "soft-shift": soft_shift, "assembly": assembly, "check22-domains": check22_domains, "elementary": elementary,
}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["all", *SUITES])
    parser.add_argument("--output", type=Path, required=True, help="a new output directory")
    args = parser.parse_args()
    path = args.output.resolve()
    manifest = read(HERE / "round8-files.sha256.json")
    for filename, expected in manifest.items():
        assert digest(HERE / filename) == expected, filename
    path.mkdir(parents=True, exist_ok=False)
    found = {}
    for label in SUITES if args.suite == "all" else [args.suite]:
        target = path / label
        target.mkdir()
        started = datetime.now(timezone.utc)
        result = SUITES[label](target)
        found[label] = {"status": "CROSS_CAS_CHECKED", **result,
                        "seconds": (datetime.now(timezone.utc) - started).total_seconds()}
        write_json(target / "replay.json", found[label])
        print(f"{label}: exact values matched", flush=True)
    write_json(path / "replay.json", {"python": sys.version, "suites": found,
                                    "input_manifest_sha256": digest(HERE / "round8-files.sha256.json")})


if __name__ == "__main__":
    main()

