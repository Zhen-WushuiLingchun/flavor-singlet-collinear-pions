"""Generate the 120-column disk input and the five exact affine paths."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import random
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scalar14"))
from sympy_h3 import reconstruct


EDGES = tuple(combinations(range(1, 7), 2))
CROSS_EDGES = {(1, 4), (1, 5), (2, 4), (2, 5)}
LOCI = (
    ("skinny", 71231, (1,), {(1, 3), (1, 4), (1, 5)}),
    ("bulk", 71350, (1, 3, 5), set()),
    ("rectangle", 71469, (1, 2), CROSS_EDGES),
    ("hard14", 71588, (1, 2), CROSS_EDGES - {(1, 4)}),
    ("charge1", 71707, (2,), CROSS_EDGES),
)


def fixture(name, seed, zero_charges, zero_pairs):
    rows = [[1] * len(EDGES)]
    rows.extend([int(i in edge) for edge in EDGES] for i in zero_charges)
    rows.extend([int(pair == edge) for edge in EDGES] for pair in sorted(zero_pairs))
    constraints = sp.Matrix(rows)
    rng = random.Random(seed)
    point = sum((rng.randrange(1, 35) * v for v in constraints.nullspace()), sp.zeros(15, 1))
    assert constraints * point == sp.zeros(len(rows), 1)
    return {"case": name, "sij": [str(a) for a in point],
            "direction14": [rng.randrange(1, 39) for _ in range(14)]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("period_inputs", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generated = reconstruct(args.period_inputs)
    data = {name: generated[name] for name in ("variables", "H3", "diagrams")}
    data["fixtures"] = [fixture(*inputs) for inputs in LOCI]
    with args.output.open("x", encoding="utf-8", newline="\n") as handle:
        json.dump(data, handle, separators=(",", ":"))
        handle.write("\n")


if __name__ == "__main__":
    main()
