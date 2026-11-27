"""Replay the exact tree values used in frozen check_25 in Python and Wolfram."""

from argparse import ArgumentParser
from fractions import Fraction
from hashlib import file_digest
from itertools import combinations, permutations
import json
from pathlib import Path
import platform
import random
from subprocess import run
import sys

import sympy as sp


HERE = Path(__file__).resolve().parent
FROZEN = HERE / "frozen/batch3-supplement"
RESIDUE_SOURCE = HERE / "wolfram/original-residues.wls"
sys.dont_write_bytecode = True
sys.path.insert(0, str(FROZEN))

from b3_lib import Cayley, gram_fn, projected_tree, table_momenta
from b3s_lib import conserved_table, embed


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def cases(rng):
    for n, reps in ((4, 4), (6, 4), (8, 1)):
        labels = list(range(1, n + 1))
        for _ in range(reps):
            yield n, conserved_table(labels, rng), list(permutations(labels, 2)), "trace_pair"
    labels = list(range(1, 7))
    inner = {(a, b): rng.randint(1, 9) for a, b in combinations(labels[:-1], 2)}
    yield 6, inner, list(combinations(labels, 2)), "massive_last"
    labels = list(range(1, 5))
    for _ in range(4):
        yield 4, conserved_table(labels, rng), [(1, 3)], "four_point_seed"


def reference(rng):
    matching, inputs = [], []
    for n, table, anchors, kind in cases(rng):
        word = list(range(1, n + 1))
        gram = [[0 if i == j else int(table[min(i, j), max(i, j)])
                 for j in word[:-1]] for i in word[:-1]]
        G = gram_fn(table)
        k = table_momenta(n)
        A = Cayley(G, k).amplitude(word)
        Y = [projected_tree(G, k, i, j, word)[0] for i, j in anchors]
        if kind == "trace_pair":
            assert A != 0 and all(y == (-1)**(n // 2) * A for y in Y)
        elif kind == "massive_last":
            assert len(set(Y)) > 1
        else:
            assert Y == [-table[2, 4]] and A == -table[1, 3] and Y == [A]
        inputs.append({"n": n, "twiceGram": gram, "pairs": [list(p) for p in anchors], "kind": kind})
        matching.append({"Y": [str(y) for y in Y], "A": str(A)})
    return inputs, matching


def soft_path_inputs(rng):
    n, ell = 6, 3
    hard = [i for i in range(1, n + 1) if i != ell]
    tables = [embed(conserved_table(hard, rng), n), conserved_table(range(1, n + 1), rng)]
    values = [[[0 if i == j else int(table[min(i, j), max(i, j)])
                for j in range(1, n)] for i in range(1, n)] for table in tables]
    return {"n": n, "ell": ell, "s0": values[0], "direction": values[1]}


def soft_path_reference(source):
    n, ell = source["n"], source["ell"]
    eps = sp.Symbol("eps")
    s0, direction = sp.Matrix(source["s0"]), sp.Matrix(source["direction"])
    G = (s0 + eps * direction) / 2
    p = {i: sp.eye(n - 1)[:, i - 1] for i in range(1, n)}
    p[n] = -sp.ones(n - 1, 1)
    hard = [i for i in range(1, n + 1) if i != ell]
    kh = p[ell] / eps

    def pair(v, w):
        return sp.cancel((v.T * G * w)[0])

    independently_extended = [
        A.row_join(-A * sp.ones(n - 1, 1)).col_join(
            (-sp.ones(1, n - 1) * A).row_join(sp.zeros(1, 1))
        )
        for A in (s0, direction)
    ]
    pairs = list(combinations(hard, 2))
    dot_pairs = [sp.Poly(2 * pair(p[i], p[j]), eps) for i, j in pairs]
    coeffs = [[str(poly.nth(k)) for k in (0, 1)] for poly in dot_pairs]
    hats = [str(2 * pair(kh, p[i])) for i in hard]
    null = [str(pair(p[i], p[i])) for i in range(1, n + 1)]
    diff = [str(sp.cancel(z)) for z in p[ell] - eps * kh]
    assert coeffs == [[str(A[i - 1, j - 1]) for A in independently_extended] for i, j in pairs]
    assert hats == [str(independently_extended[1][ell - 1, i - 1]) for i in hard]
    assert set(null + diff) == {"0"}
    return {"hard_pair_coefficients": coeffs, "soft_direction_pairings": hats,
            "null": null, "soft_vector_residual": diff}


def face_forms_reference():
    def face_forms_dim(n, faces):
        pairs = list(combinations(range(1, n + 1), 2))
        by_pair = {pair: index for index, pair in enumerate(pairs)}
        rows = []
        for ell in faces:
            hard = [i for i in range(1, n + 1) if i != ell]
            inner = list(combinations(hard, 2))
            incidence = sp.Matrix([[int(i in pair) for pair in inner] for i in hard])
            for vector in incidence.nullspace():
                row = [0] * len(pairs)
                for pair, value in zip(inner, vector, strict=True):
                    row[by_pair[pair]] = value
                rows.append(row)
        return len(pairs) - sp.Matrix(rows).rank()

    return {
        str(n): {
            "conservation": sp.Matrix([[int(i in pair) for pair in combinations(range(1, n + 1), 2)]
                                       for i in range(1, n + 1)]).rank(),
            "all_faces": face_forms_dim(n, range(1, n + 1)),
            "copy_faces_of_pair_1_4": face_forms_dim(n, [i for i in range(1, n + 1) if i not in (1, 4)]),
            "two_faces": face_forms_dim(n, [2, 3]),
            "one_face": face_forms_dim(n, [2]),
        } for n in (6, 8)
    }


def check_frozen_results(inputs, values, face_forms, frozen_path):
    """The original receipt records Booleans and counts for these exact tables."""
    original = json.loads(frozen_path.read_bytes())
    traces, seeds = [], []
    massive = None
    for source, result in zip(inputs, values, strict=True):
        n = source["n"]
        Y = [Fraction(y) for y in result["Y"]]
        A = Fraction(result["A"])
        if source["kind"] == "trace_pair":
            traces.append({
                "n": n,
                "pairs": len(Y),
                "independent": len(set(Y)) == 1,
                "equals_fA": all(y == (-1)**(n // 2) * A for y in Y),
                "nonzero": A != 0,
            })
        elif source["kind"] == "massive_last":
            massive = len(set(Y))
        else:
            s13 = source["twiceGram"][0][2]
            s24 = -sum(source["twiceGram"][1])
            seeds.append(Y == [-s24] and A == -s13 and s13 == s24 and Y == [A])
    summary = {
        "trace_pair_independence": traces,
        "massive_leg_distinct_values": massive,
        "four_point_base": seeds,
        "soft_path_realisation": True,
        "face_forms": face_forms,
        "forms_vanishing_on_all_faces_dim": face_forms["6"]["all_faces"],
        "conservation_forms_dim": face_forms["6"]["conservation"],
    }
    for field, value in summary.items():
        assert value == original[field], field
    return summary


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("run_dir", type=Path)
    args = parser.parse_args()
    run_dir = args.run_dir.resolve()
    run_dir.mkdir(parents=True)
    rng = random.Random(2026112725)
    inputs, expected = reference(rng)
    soft_path = soft_path_inputs(rng)
    expected_soft_path = soft_path_reference(soft_path)
    expected_face_forms = face_forms_reference()
    input_path = run_dir / "assembly-inputs.json"
    input_path.write_text(json.dumps({"trees": inputs, "soft_path": soft_path}, indent=2) + "\n", encoding="utf-8")
    raw = RESIDUE_SOURCE.read_text(encoding="utf-8")
    # Bind the native recurrence to the same source used for the cut values.
    recurrence = raw[raw.index("calc[k_,G_,word_,trace_,cut_,u_]:="):raw.index("verify[s_]:=")]
    driver_path = HERE / "wolfram/assembly_cas_driver.wls"
    script_path = run_dir / "assembly.wls"
    script_path.write_text(recurrence + driver_path.read_text(encoding="utf8"), encoding="utf8")
    command = ["wolframscript", "-file", script_path.name]
    result = run(command, cwd=run_dir, capture_output=True)
    (run_dir / "wolfram.stdout").write_bytes(result.stdout)
    (run_dir / "wolfram.stderr").write_bytes(result.stderr)
    result.check_returncode()
    actual = json.loads(result.stdout)
    assert actual["rows"] == expected
    assert actual["soft_path"] == expected_soft_path
    assert actual["face_forms"] == expected_face_forms
    frozen_path = FROZEN / "check_25_assembly.json"
    compared = check_frozen_results(inputs, actual["rows"], actual["face_forms"], frozen_path)
    input_files = [Path(__file__), driver_path, script_path, input_path, RESIDUE_SOURCE,
                   FROZEN / "check_25_assembly.py", frozen_path, FROZEN / "b3_lib.py", FROZEN / "b3s_lib.py"]
    receipt = {
        "status": "CROSS_CAS_CHECKED",
        "paper_labels": ["eq:chy-reduction-target", "eq:chy-four-calibration"],
        "python": platform.python_version(),
        "sympy": sp.__version__,
        "wolfram": actual["version"],
        "command": command,
        "exit_code": result.returncode,
        "matrices": len(inputs),
        "projected_tree_values": sum(len(c["Y"]) for c in expected),
        "cayley_tree_values": len(expected),
        "matched_frozen_fields": compared,
        "sources_sha256": {p.name: digest(p) for p in input_files},
        "values": actual["rows"],
        "soft_path": actual["soft_path"],
        "face_forms": actual["face_forms"],
    }
    (run_dir / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf8")
    print(f"Exact agreement on {receipt['projected_tree_values']} projected and "
          f"{receipt['cayley_tree_values']} Cayley tree values.")


if __name__ == "__main__":
    main()
