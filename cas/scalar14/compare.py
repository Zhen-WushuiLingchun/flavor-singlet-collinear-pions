"""Compare finished replays with recorded exact coefficients and sample values."""

from argparse import ArgumentParser
from fractions import Fraction
from gzip import open as gzip_open
from hashlib import sha256
import json
from pathlib import Path
import re
from time import perf_counter

import sympy as sp

from generators import source_vertex
from polynomials import PolynomialReader, denominator_key, poly_hash
from sympy_h3 import HERE, canonical_json, file_sha256, first_term, replay_files, write_json


REFERENCE = HERE / "recorded"
REF_INPUT = "h3-reconstruction.json.gz"
REF_CERTIFICATE = "h3-chiral-certificate.json.gz"
REF_WOLFRAM = "wolfram-samples.json"


class Difference(Exception):
    def __init__(self, witness):
        self.witness = witness
        super().__init__(str(witness))


def read_json(path):
    if path.suffix == ".gz":
        with gzip_open(path, "rb") as stream:
            return json.load(stream)
    with path.open("rb") as stream:
        return json.load(stream)


def equal(left, right, location):
    if left != right:
        raise Difference({"location": location, "replay": left, "reference": right})


def equal_poly(left, right, location):
    if left != right:
        monomial, difference = first_term(left - right)
        key = tuple(monomial)
        raise Difference({
            "location": location, "monomial_exponents": monomial,
            "replay_coefficient": str(left.get(key, 0)), "reference_coefficient": str(right.get(key, 0)),
            "residual": difference,
        })


def checked_checkpoint(directory, name, receipt, predecessor, files):
    checkpoint = read_json(directory / f"{name}.json.gz")
    expected_hash = receipt["checkpoints"][name]["sha256"]
    if (
        checkpoint["stage"] != name or checkpoint["sha256"] != expected_hash
        or sha256(canonical_json(checkpoint["data"])).hexdigest() != expected_hash
        or checkpoint["binding"].get("predecessor") != predecessor
    ):
        raise ValueError(f"Invalid completed-stage binding for {name}")
    equal(checkpoint["binding"]["python"], receipt["python"], f"{name} Python version")
    equal(checkpoint["binding"]["sympy"], receipt["sympy"], f"{name} SymPy version")
    input_hashes = {key: file_sha256(path) for key, path in files.items()}
    equal(input_hashes, checkpoint["binding"]["input_and_source_sha256"], f"{name} input and source digests")
    return checkpoint["data"], expected_hash


def compare_source(rebuilt, history, reader):
    counts = {"cayley_columns": len(rebuilt["diagrams"]), "cayley_graphs": 0, "cayley_poles": 0,
              "h3_coefficients": len(rebuilt["H3"]), "singlet_contact": 1, "singlet_exchanges": 0}
    equal(rebuilt["variables"], history["variables"], "invariant names and order")
    equal(len(rebuilt["diagrams"]), len(history["diagrams"]), "Cayley columns")
    for column, (fresh_word, old_word) in enumerate(zip(rebuilt["diagrams"], history["diagrams"]), 1):
        equal(len(fresh_word), len(old_word), f"column {column} diagram count")
        for graph, ((fresh, ds), (old, hs)) in enumerate(zip(fresh_word, old_word), 1):
            locus = f"column {column}, graph {graph}"
            equal_poly(reader(fresh), reader(old), f"{locus} numerator")
            equal(len(ds), len(hs), f"{locus} pole count")
            for index, (d, h) in enumerate(zip(ds, hs), 1):
                equal_poly(reader(d), reader(h), f"{locus} pole {index}")
            counts["cayley_graphs"] += 1
            counts["cayley_poles"] += len(ds)
    equal(len(rebuilt["H3"]), len(history["H3"]), "H3 coefficients")
    for column, (fresh, old) in enumerate(zip(rebuilt["H3"], history["H3"]), 1):
        equal_poly(reader(fresh), reader(old), f"H3 coefficient column {column}")
    chiral, old_chiral = rebuilt["chiral"], history["chiral"]
    equal_poly(reader(chiral["contact"]), reader(old_chiral["contact"]), "singlet contact polynomial")
    equal(len(chiral["exchange_terms"]), len(old_chiral["exchange_terms"]), "singlet exchange count")
    for i, ((n, ds), (m, hs)) in enumerate(zip(chiral["exchange_terms"], old_chiral["exchange_terms"]), 1):
        equal(len(ds), 1, f"singlet exchange {i} replay denominator count")
        equal(len(hs), 1, f"singlet exchange {i} reference denominator count")
        a, b = reader(ds[0]), reader(hs[0])
        equal_poly(a.quo_ground(a.LC), b.quo_ground(b.LC), f"singlet exchange {i} monic denominator")
        equal_poly(reader(n).quo_ground(a.LC), reader(m).quo_ground(b.LC), f"singlet exchange {i} numerator")
        counts["singlet_exchanges"] += 1
    return counts


def compare_divisions(replayed, old, reader):
    by_factors = {}
    for step in replayed:
        key = denominator_key(reader(d) for d in step["denominators"])
        if key in by_factors:
            raise ValueError("Duplicate replay denominator group")
        by_factors[key] = step
    equal(len(replayed), len(old["steps"]), "division step count")
    details = []
    for index, archived in enumerate(old["steps"], 1):
        group = [reader(d) for d in archived["denominators"]]
        key = denominator_key(group)
        if key not in by_factors:
            raise Difference({"location": f"division step {index}", "missing_group": archived["denominators"]})
        fresh = by_factors.pop(key)
        for i, (d, h) in enumerate(zip(fresh["denominators"], group), 1):
            equal_poly(reader(d), h, f"step {index} denominator {i} in division order")
        numerator = reader(fresh["numerator"])
        equal_poly(numerator, reader(archived["numerator"]), f"step {index} numerator")
        fresh_q, old_q = fresh["quotients"], archived["quotients"]
        equal(len(fresh_q), len(old_q), f"step {index} quotient count")
        quotients = []
        for i, (q, r) in enumerate(zip(fresh_q, old_q), 1):
            poly_q = reader(q)
            equal_poly(poly_q, reader(r), f"step {index} quotient {i}")
            quotients.append(poly_q)
        remainder = reader(fresh["remainder"])
        equal_poly(remainder, reader(archived["remainder"]), f"step {index} remainder")
        equal_poly(remainder, reader.ring.zero, f"step {index} zero remainder")
        res = numerator - sum((d * q for d, q in zip(group, quotients)), reader.ring.zero) - remainder
        equal_poly(res, reader.ring.zero, f"step {index} polynomial identity")
        details.append({
            "step": index, "denominators": fresh["denominators"], "numerator_sha256": poly_hash(numerator),
            "quotient_sha256": [poly_hash(q) for q in quotients], "remainder": "0",
            "identity_residual": "0",
        })
    equal(len(by_factors), 0, "unmatched denominator groups")
    equal_poly(reader(old["polynomial_remainder"]), reader.ring.zero, "recorded final polynomial")
    return details


def compare_samples(sympy, wolfram, old):
    expected_words = sympy["hard_words"]
    equal(wolfram["hard_words"], expected_words, "sample hard-word ordering")
    equal(len(expected_words), 120, "hard-word count")
    vertices = {}
    for n in (4, 6):
        variables = [f"t{i}" for i in range(1, n + 1)]
        reader = PolynomialReader(variables)

        def normalize(value):
            return reader(re.sub(r"t\[(\d+)\]", r"t\1", value))

        contact = normalize(wolfram[f"contact{n}"])
        equal_poly(contact, normalize(old[f"contact{n}"]), f"Wolfram {n}-pion contact from its matrix series")
        equal_poly(contact, reader(str(source_vertex(tuple(sp.Symbol(v) for v in variables)))),
                   f"cross-CAS {n}-pion contact polynomial")
        vertices[f"contact{n}"] = str(contact)

    points = []
    histories = old["samples"]
    native = wolfram["samples"]
    exact = sympy["samples"]
    equal(len(native), len(histories), "Wolfram sample count")
    equal(len(exact), len(histories), "SymPy sample count")
    for old_point, wl_point, py_point in zip(histories, native, exact):
        name = old_point["name"]
        equal(wl_point["name"], name, "Wolfram sample name")
        equal(py_point["name"], name, "SymPy sample name")
        values = [old_point["values"], wl_point["disk"], wl_point["contact_and_exchange"],
                  py_point["disk"], py_point["contact_and_exchange"], wl_point["residuals"]]
        equal([len(v) for v in values], [120] * len(values), f"{name} exact value vector lengths")
        for w, (archived, wd, wc, pd, pc, wr) in zip(expected_words, zip(*values)):
            expected = str(Fraction(archived))
            for label, actual in [("Wolfram disk", wd), ("Wolfram chiral", wc),
                                  ("SymPy disk", pd), ("SymPy chiral", pc)]:
                equal(str(Fraction(actual)), expected, f"{name} {w} {label}")
            equal(str(Fraction(wr)), "0", f"{name} {w} residual")
        points.append({"name": name, "values": [str(Fraction(v)) for v in old_point["values"]],
                       "replayed_in_both_engines": 120, "residuals_equal_zero": 120})
    return {"contacts": vertices, "hard_words": expected_words, "samples": points}


def compare(args):
    started = perf_counter()
    sympy = read_json(args.sympy / "sympy.json")
    wolfram = read_json(args.wolfram)
    equal(sympy["status"], "PASS", "finished SymPy status")
    equal(wolfram["status"], "PASS", "finished Wolfram status")
    files = replay_files(args.inputs)
    generated, predecessor = checked_checkpoint(args.sympy, "reconstructed", sympy, None, files)
    two, predecessor = checked_checkpoint(args.sympy, "two-pole", sympy, predecessor, files)
    one, predecessor = checked_checkpoint(args.sympy, "one-pole", sympy, predecessor, files)
    samples, _ = checked_checkpoint(args.sympy, "samples", sympy, predecessor, files)
    equal(one["remaining"], [["0", []]], "replayed final residual")

    # Read reference results after both newly generated outputs exist.
    reader = PolynomialReader(generated["variables"])
    counts = compare_source(generated, read_json(args.reference / REF_INPUT), reader)
    divisions = compare_divisions(two["steps"] + one["steps"], read_json(args.reference / REF_CERTIFICATE), reader)
    exact_samples = compare_samples(samples, wolfram, read_json(args.reference / REF_WOLFRAM))
    return {
        "status": "PASS", "seconds": round(perf_counter() - started, 6),
        "python": sympy["python"], "sympy": sympy["sympy"], "wolfram": wolfram["version"],
        "input_reconstruction": counts, "division_comparison": divisions,
        "final_polynomial_residual": "0", "exact_samples": exact_samples,
        "reference_sha256": {f: file_sha256(args.reference / f)
                             for f in (REF_INPUT, REF_CERTIFICATE, REF_WOLFRAM)},
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sympy", type=Path, required=True, help="SymPy output directory")
    parser.add_argument("--inputs", type=Path, default=HERE / "inputs", help="Replay input directory")
    parser.add_argument("--wolfram", type=Path, required=True, help="Native result JSON")
    parser.add_argument("--out", type=Path, required=True, help="Fresh comparison JSON")
    parser.add_argument("--reference", type=Path, default=REFERENCE, help="Directory of reference results")
    args = parser.parse_args()
    if args.out.exists() or not args.out.parent.is_dir():
        parser.error("Use an unused comparison file path in an existing directory")
    try:
        result = compare(args)
    except Difference as error:
        write_json(args.out, {"status": "FAIL", "first_difference": error.witness})
        raise SystemExit(str(error)) from error
    write_json(args.out, result)
    print("Every recorded polynomial and sampled amplitude matched exactly.")


if __name__ == "__main__":
    main()
