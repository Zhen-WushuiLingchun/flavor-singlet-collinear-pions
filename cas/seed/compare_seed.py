"""Compare exact CAS payloads and independently generated P2 against Lean source."""

import argparse
import hashlib
import json
from pathlib import Path
import re

import sympy as sp


FREE_VARIABLES = sp.symbols("s12 s13 s14 s23 s24 s34 s25 s35 s45")
CHART_VARIABLES = sp.symbols("s12 s13 s14 s23 s24 x")
WORDS = ("234", "243", "324", "342", "423", "432")


def file_sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_run(path):
    """Parse the successful run's entire receipt and reject unrecognized lines."""
    checks, data = {}, {}
    version = summary = None
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        tag, _, remainder = line.partition("|")
        if tag == "VERSION":
            assert version is None
            version = remainder
        elif tag == "SUMMARY":
            assert summary is None
            summary = remainder
        elif tag in ("CHECK", "DATA"):
            name, value = remainder.split("|")
            target = checks if tag == "CHECK" else data
            assert name not in target, (path, name)
            target[name] = value
        else:
            raise ValueError(f"Unrecognized run line in {path}: {line}")
    assert version is not None
    assert summary == f"checks|{len(checks)}|failures|0", (path, summary)
    assert all(value == "0" for value in checks.values()), path
    return version, checks, data


def from_packed(value, variables):
    if value == "0":
        return sp.S.Zero
    numerator, denominator = re.split(r"/(?=[0-9]+(?:,[0-9]+)*:)", value, maxsplit=1)

    def polynomial(text):
        terms = []
        for term in text.split(";"):
            powers, coefficient = term.split(":")
            monomial = sp.prod(var**int(power) for var, power in zip(variables, powers.split(","), strict=True))
            terms.append(sp.Rational(coefficient) * monomial)
        return sp.Add(*terms)

    return polynomial(numerator) / polynomial(denominator)


def lean_reference_table(path):
    declaration = path.read_text(encoding="utf-8").split("def P2six ", 1)[1].split("omit [CharZero K]", 1)[0]
    raw_rows = re.findall(r"!\[([^][!]+)\]", declaration)
    assert len(raw_rows) == 6
    table = {}
    for row, raw_row in zip(WORDS, raw_rows, strict=True):
        for column, entry in zip(WORDS, raw_row.split(","), strict=True):
            formula = re.sub(r"\bs\s+(\d+)\s+(\d+)\b", r"s\1\2", entry.strip())
            assert re.fullmatch(r"[s0-9+*()\s-]+", formula), formula
            poly = sp.Poly(sp.sympify(formula), *FREE_VARIABLES, domain=sp.QQ)
            table[f"free_P2_{row}_{column}"] = poly
    return table


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sympy_log", type=Path)
    parser.add_argument("wolfram_log", type=Path)
    parser.add_argument("lean_source", type=Path)
    parser.add_argument("output_json", type=Path)
    args = parser.parse_args()

    sympy_version, sympy_checks, sympy_data = read_run(args.sympy_log)
    wolfram_version, wolfram_checks, wolfram_data = read_run(args.wolfram_log)
    assert sympy_checks == wolfram_checks
    assert sympy_data.keys() == wolfram_data.keys()
    for key, value in sympy_data.items():
        assert value == wolfram_data[key], (key, value, wolfram_data[key])
    reference = lean_reference_table(args.lean_source)
    assert {key for key in sympy_data if key.startswith("free_P2_")} == reference.keys()
    for key, expected in reference.items():
        result = sp.Poly(from_packed(sympy_data[key], FREE_VARIABLES), *FREE_VARIABLES, domain=sp.QQ)
        assert result == expected, (key, result - expected)

    a, b, c, d, e, _ = CHART_VARIABLES
    f = -(a+b+c+d+e)
    t2, t3, t4 = -a-d-e, -b-d-f, -c-e-f
    d2, d4 = a+f, c+d
    contour = from_packed(sympy_data["2K3_C6"], CHART_VARIABLES)
    period = from_packed(sympy_data["K1P2_C6_over3"], CHART_VARIABLES)
    expected_denominator = sp.Poly(d2*d4, *CHART_VARIABLES).monic()
    for contribution in (contour, period):
        assert sp.Poly(sp.denom(sp.cancel(contribution)), *CHART_VARIABLES).monic() == expected_denominator
    residue_inputs = (
        ("2K3_C6_residue_d2", t2*t3*t4*(t4**2-t3**2)/48, {b: -c-d-e}),
        ("2K3_C6_residue_d4", t2*t3*t4*(t2**2-t3**2)/48, {c: -d}),
    )
    for key, expected, rule in residue_inputs:
        value = from_packed(sympy_data[key], CHART_VARIABLES)
        assert value != 0 and sp.expand(value - expected.subs(rule)) == 0, key

    witnesses = {
        key: str(from_packed(value, CHART_VARIABLES))
        for key, value in sympy_data.items() if key.startswith("witness_")
    }
    for index in (1, 2):
        for key in ("s56", "tau2_Z0_234_234_endpoint", "P2_endpoint_234_234"):
            name = f"path{index}_{key}"
            witnesses[name] = str(from_packed(sympy_data[name], sp.symbols("tau", seq=True)))
    record = {
        "checks_per_engine": len(sympy_checks),
        "canonical_data_records_equal": len(sympy_data),
        "lean_reference_polynomial_entries_equal": len(reference),
        "contour_period_expected_denominator": str(sp.factor(d2*d4)),
        "residues_factored": [key for key, _, _ in residue_inputs],
        "witnesses": witnesses,
        "inputs": [
            {"file": path.name, "sha256": file_sha(path), "version": version}
            for path, version in (
                (args.sympy_log, sympy_version),
                (args.wolfram_log, wolfram_version),
                (args.lean_source, None),
            )
        ],
    }
    args.output_json.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
