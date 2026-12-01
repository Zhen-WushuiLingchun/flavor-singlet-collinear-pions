"""Regenerate the exact six-pion and singlet recoil path from a seed."""
import argparse
import json
from pathlib import Path
import random

import sympy as sp


SEED = 13017
HARD_LEGS = 6
LEFT_CHART = (4, 5)


def build_path():
    z = sp.Symbol("z")
    rng = random.Random(SEED)
    left = [sp.Matrix([rng.randint(-5, 5) for _ in range(2)]) for _ in range(HARD_LEGS + 1)]
    right = [sp.Matrix([rng.randint(-5, 5) for _ in range(2)]) for _ in range(HARD_LEGS + 1)]
    right[-1] *= z

    anchor_matrix = sp.Matrix.hstack(*(left[i] for i in LEFT_CHART))
    if anchor_matrix.det() == 0:
        raise ValueError("The two recoil legs do not form a spinor basis")
    rhs = -sum((a * b.T for i, (a, b) in enumerate(zip(left, right, strict=True))
                if i not in LEFT_CHART), sp.zeros(2))
    solved = anchor_matrix.inv() * rhs
    for row, i in enumerate(LEFT_CHART):
        right[i] = solved.row(row).T

    momenta = [a * b.T for a, b in zip(left, right, strict=True)]
    if sum(momenta, sp.zeros(2)).applyfunc(sp.expand) != sp.zeros(2):
        raise ValueError("The path fails exact momentum conservation")
    if any(sp.expand(momentum.det()) != 0 for momentum in momenta) or momenta[-1].subs(z, 0) != sp.zeros(2):
        raise ValueError("The momenta must remain null and the singlet must be soft at z=0")

    def coefficients(spinors):
        return [[[tuple(map(str, pair.as_numer_denom()))
                  for pair in reversed(sp.Poly(component, z, domain=sp.QQ).all_coeffs())]
                 for component in pair] for pair in spinors]

    return {"seed": SEED, "lambda_coefficients": coefficients(left),
            "tilde_coefficients": coefficients(right)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with args.output.open("x", encoding="utf-8", newline="\n") as handle:
        json.dump(build_path(), handle, indent=2)
        handle.write("\n")


if __name__ == "__main__":
    main()
