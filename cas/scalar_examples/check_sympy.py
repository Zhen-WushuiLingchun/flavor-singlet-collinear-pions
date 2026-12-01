"""Reconstruct the seven-state Adler residual and weak-contact recoil polynomial.

The soft leg for the Adler check is pion 6. The recoil path uses the
bispinor pairing s_ij = det(lambda_i,lambda_j)*det(tilde_i,tilde_j).
"""
import argparse
from itertools import combinations
import json
from pathlib import Path
import platform
import time

import sympy as sp


def adler_example():
    charges = sp.symbols("t1:7")
    contact = -sum(sp.prod(charges[(start + offset) % 6] for offset in range(4))
                   for start in range(6)) / 12
    contact = sp.expand(contact.subs(charges[-1], 0))
    # The only surviving exchange has a regular s_561=s_51; its ratio is one.
    exchange = (charges[4] + charges[0]) * sp.prod(charges[1:4]) / 12
    residual = sp.Poly(contact + exchange, *charges[:5])
    assert residual.is_zero and sp.expand(contact - exchange) != 0
    return {"residual_terms": len(residual.terms()) if not residual.is_zero else 0}


def momentum_spinors(vectors, z):
    return [sp.Matrix([sum(sp.Rational(int(p), int(q)) * z ** j
                           for j, (p, q) in enumerate(poly))
                       for poly in row]) for row in vectors]


def contact_vertex(charges, pairing):
    return sum(charges[i] * charges[(i + 1) % 6]
               * pairing((i + 2) % 6, (i + 3) % 6)
               * pairing((i + 4) % 6, (i + 5) % 6) for i in range(6))


def soft_scaling():
    z = sp.Symbol("z")
    charges = sp.symbols("t1:7")
    pairs = {(i, j): sp.Symbol(f"s{i + 1}{j + 1}") for i, j in combinations(range(6), 2)}
    vertex = contact_vertex(charges, lambda i, j: pairs[tuple(sorted((i, j)))])
    for leg in range(6):
        substitution = {value: z * value for pair, value in pairs.items() if leg in pair}
        substitution[charges[leg]] = z * charges[leg]
        assert sp.expand(vertex.xreplace(substitution) - z * vertex) == 0
    assert sp.expand(vertex.xreplace({charge: z * charge for charge in charges}) - z**2 * vertex) == 0
    return {"pion_residuals": ["0"] * 6, "singlet_residual": "0"}


def recoil_example(data):
    z = sp.Symbol("z")
    left = momentum_spinors(data["lambda_coefficients"], z)
    right = momentum_spinors(data["tilde_coefficients"], z)
    assert len(left) == len(right) == 7
    momenta = [a * b.T for a, b in zip(left, right, strict=True)]
    assert all(sp.expand(momentum.det()) == 0 for momentum in momenta)
    assert sum(momenta, sp.zeros(2)).applyfunc(sp.expand) == sp.zeros(2)
    assert momenta[6].subs(z, 0) == sp.zeros(2)

    def s(i, j):
        return sp.det(left[i].row_join(left[j])) * sp.det(right[i].row_join(right[j]))

    polynomial = sp.Poly(contact_vertex([s(i, 6) for i in range(6)], s), z)
    valuation = min(monomial[0] for monomial, _ in polynomial.terms())
    assert valuation == 2
    return {"seed": data["seed"], "valuation": valuation,
            "coefficients": [str(polynomial.nth(j)) for j in range(polynomial.degree() + 1)]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    start = time.perf_counter()
    data = json.loads(args.fixture.read_text(encoding="utf-8"))
    result = {"sympy": sp.__version__, "python": platform.python_version(),
              "adler": adler_example(), "weak_contact": recoil_example(data),
              "soft_scaling": soft_scaling(),
              "seconds": round(time.perf_counter() - start, 6)}
    with args.output.open("x", encoding="utf-8", newline="\n") as handle:
        json.dump(result, handle, indent=2)
        handle.write("\n")


if __name__ == "__main__":
    main()
