"""Compare the independent Wolfram output with frozen exact Python values."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

PAPER_SHA = "3fb28e722b585e4efca6004e13536caa432a42f419f922cf2e526c1e125e05cc"


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def compare(inputs, result):
    if inputs.keys() != result["results"].keys():
        raise AssertionError("Expected the same frozen checks")
    counts = {}
    comparison = {}
    domain_controls = []
    for check, rows in inputs.items():
        counts[check] = Counter()
        comparison[check] = []
        for index, (row, native) in enumerate(zip(rows, result["results"][check], strict=True), 1):
            kind = row["kind"]
            counts[check][kind] += 1
            expected = row["expected"]
            label = f"check_{check} line {row['line']} row {index}"
            if kind in {"YM", "witness_cut"} or (kind == "Cayley" and not row.get("expand")):
                assert native == expected, (label, native, expected)
            elif kind == "Cayley":
                assert native["value"] == native["tree_sum"] == expected, (label, native, expected)
                assert native["trees"] == {4: 1, 6: 4, 8: 21, 10: 126}[len(row["word"])], label
            else:
                for key, value in expected.items():
                    assert native[key] == value, (label, key, native[key], value)
                if kind == "soft":
                    assert native["difference"] == "0" and native["domain"], (label, native)
                elif kind == "polynomial":
                    assert native["regular_samples"], (label, native)
                    if row["omit"]:
                        assert native["coefficients"] is None, (label, native)
                    else:
                        assert native["degree"] <= row["degree_bound"], (label, native)
                else:
                    assert {tuple(x) for x in native["other_poles_at_0"]} == {
                        tuple(x) for x in row["other_poles_at_0"]}, (label, native)
                    if kind == "cut_order":
                        assert not native["other_poles_at_0"] and native["selected_transverse"], (label, native)
                    if kind == "cut_diff":
                        assert native["difference_numerator_at_0"] == "0", (label, native)
                        if not native["selected_transverse"] or native["other_poles_at_0"]:
                            domain_controls.append({"line": row["line"], "index": index,
                                                    "n": len(row["word"]), "cut": row["cut"],
                                                    "other_poles": native["other_poles_at_0"],
                                                    "selected_transverse": native["selected_transverse"]})
            comparison[check].append({"line": row["line"], "kind": kind, "expected": expected, "wolfram": native})
    return counts, domain_controls, comparison


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    args = parser.parse_args()
    run = args.run
    frozen, native, versions = (read(run / name) for name in ("inputs.json", "wolfram-results.json", "capture.json"))
    counts, domain_controls, evidence = compare(frozen, native)
    receipt = {
        "status": "CROSS_CAS_CHECKED",
        "paper_sha256": PAPER_SHA,
        "python": versions["python"],
        "sympy": versions["sympy"],
        "wolfram": native["version"],
        "wolfram_command": ["wolframscript", "-file", "appendix-a.wls"],
        "wolfram_exit_code": 0,
        "counts": counts,
        "frozen_hashes": versions["unchanged_frozen_sha256"],
        "input_sha256": digest(run / "inputs.json"),
        "driver_sha256": digest(run / "appendix-a.wls"),
        "native_sha256": digest(run / "wolfram-results.json"),
        "ungeneric_cut_differences": domain_controls,
        "results": evidence,
    }
    with (run / "comparison.json").open("x", encoding="utf-8") as fh:
        json.dump(receipt, fh, indent=2)
        fh.write("\n")
    print(json.dumps({"counts": counts, "ungeneric_cut_differences": domain_controls}, indent=2))


if __name__ == "__main__":
    main()

