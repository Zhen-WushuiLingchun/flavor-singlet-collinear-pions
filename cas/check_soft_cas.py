"""Compare canonical SymPy and native Wolfram data for the four-dimensional soft shift."""

from argparse import ArgumentParser
from hashlib import file_digest
from itertools import combinations
import json
from pathlib import Path
import platform
from subprocess import run

import sympy as sp


HERE = Path(__file__).resolve().parent
CHECK13 = HERE / "frozen/batch3/check_13_soft_shift.py"
CHECK24 = HERE / "frozen/batch3-supplement/check_24_four_dim.py"
Z = sp.Symbol("z")
WEIGHTS = {6: [1, -3, 2, 2, -3, 1], 7: [1, -3, 3, -2, 3, -3, 1]}
SHIFTS = {6: [9, 11, 21, -9, 1, 3], 7: [1, sp.Rational(2, 3), sp.Rational(4, 3),
          8, sp.Rational(29, 3), sp.Rational(22, 3), 6]}


def sha(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def exact(value):
    return str(sp.Rational(value))


def curve(t):
    return sp.Matrix([1, t, t**2, t**3])


def bilinear(v, w):
    return v[0] * w[3] + v[3] * w[0] - v[1] * w[2] - v[2] * w[1]


def vector_sum(vectors):
    return sum(vectors, start=sp.zeros(4, 1))


def point_data(momenta):
    n = len(momenta)
    return {
        "momenta": [[exact(x) for x in p] for p in momenta],
        "shell": [exact(bilinear(p, p)) for p in momenta],
        "conservation": [exact(v) for v in vector_sum(momenta)],
        "quadruple_determinants": [exact(sp.Matrix.hstack(*(momenta[i] for i in sub)).det())
                                   for sub in combinations(range(n), 4)],
        "pairings": [exact(bilinear(momenta[i], momenta[j])) for i, j in combinations(range(n), 2)],
    }


def table(momenta):
    return sp.Matrix(len(momenta), len(momenta), lambda i, j: 2 * bilinear(momenta[i], momenta[j]))


def shift_momenta(momenta, shifts, z):
    return [(1 - a * z) * p for p, a in zip(momenta, shifts, strict=True)]


def conserved_table(n):
    by_cyclic_distance = {6: [0, 1, 1, -4], 7: [0, 1, 2, -3]}
    return sp.Matrix(n, n, lambda i, j: by_cyclic_distance[n][min(abs(i - j), n - abs(i - j))])


def coefficients(expression, size):
    poly = sp.Poly(sp.expand(expression), Z, domain=sp.QQ)
    return [exact(poly.nth(i)) for i in range(size)]


def soft_channels(momenta, shifts):
    """Literal Appendix B channels at each root, with one-based labels."""
    n = len(momenta)
    phi = n - 1
    ordinary, half = [], []
    for ell, ai in enumerate(shifts):
        soft = shift_momenta(momenta, shifts, sp.S.One / ai)
        survivors = [i for i in range(n) if i != ell]
        for size in range(2, n - 2):
            for channel in combinations(survivors, size):
                q = vector_sum(soft[i] for i in channel)
                ordinary.append([ell + 1, [i + 1 for i in channel], exact(bilinear(q, q))])
        if ell != phi:
            hard = [i for i in survivors if i != phi]
            for size in range(1, n - 2):
                for channel in combinations(hard, size):
                    q = vector_sum(soft[i] for i in channel) + soft[phi] / 2
                    half.append([ell + 1, [i + 1 for i in channel], exact(bilinear(q, q))])
    return {"ordinary": ordinary, "half_parent": half}


def shift_data(momenta, shifts):
    n = len(momenta)
    physical = table(momenta)
    free = conserved_table(n)
    shifted = shift_momenta(momenta, shifts, Z)
    shifted_table = table(shifted)

    def s(i, j):
        return shifted_table[i - 1, j - 1]

    quartic = (
        2 * s(1, 2) * s(3, 4) * s(5, n) * s(2, n)
        - 3 * s(2, 3)**2 * s(1, 4) * s(5, n)
        + s(3, n)**4
        + s(1, n)
    )
    if n == 6:
        control = s(1, n) * s(2, n) * s(3, n) * s(4, 5)
        multiplicities = [1] * (n - 1) + [3]
    else:
        control = s(1, n) * s(2, n) * s(3, 4) * s(5, 6)
        multiplicities = [1] * (n - 1) + [2]
    pair_residual = [
        coefficients(s(i, j) - physical[i - 1, j - 1] * (1 - shifts[i - 1] * Z)
                     * (1 - shifts[j - 1] * Z), 3)
        for i, j in combinations(range(1, n + 1), 2)
    ]
    root_residual = [
        coefficients(sp.rem(control, (1 - a * Z)**m, Z), m)
        for a, m in zip(shifts, multiplicities, strict=True)
    ]
    return {
        "shifts": [exact(a) for a in shifts],
        "weighted_conservation": [exact(x) for x in vector_sum(
            a * p for a, p in zip(shifts, momenta, strict=True))],
        "gram4_on_shell": exact(physical[:4, :4].det()),
        "gram5_on_shell": exact(physical[:5, :5].det()),
        "gram5_compared_row_sums": [exact(sum(free.row(i))) for i in range(n)],
        "gram5_on_compared_table": exact(free[:5, :5].det()),
        "shifted_pair_residuals": pair_residual,
        "quartic_coefficients": coefficients(quartic, 9),
        "control_coefficients": coefficients(control, 9),
        "control_multiplicities": multiplicities,
        "control_root_residuals": root_residual,
        "control_singlet_cubic_residual": coefficients(sp.rem(control, (1 - shifts[-1] * Z)**3, Z), 3),
    }


def sympy_data():
    p6, p7 = [[c * curve(t) for t, c in enumerate(WEIGHTS[n], 1)] for n in (6, 7)]
    parallel = [p6[0] / 3, 2 * p6[0] / 3, *p6[1:]]
    base = [curve(t) for t in range(1, 4)]
    opposite = base + [-p for p in base]
    return {
        "points": {name: point_data(ps) for name, ps in (
            ("six", p6), ("seven", p7), ("proportional", parallel), ("opposite", opposite))},
        "shifts": {"six": shift_data(p6, SHIFTS[6]), "seven": shift_data(p7, SHIFTS[7])},
        "common_shift": soft_channels(p7, SHIFTS[7]),
    }


def verify(data):
    for name, point in data["points"].items():
        assert set(point["shell"] + point["conservation"]) == {"0"}, name
        generic = "0" not in point["quadruple_determinants"] + point["pairings"]
        assert generic == (name in {"six", "seven"}), name
    for name, shift in data["shifts"].items():
        assert set(shift["weighted_conservation"]) == {"0"}, name
        assert set(shift["gram5_compared_row_sums"]) == {"0"}, name
        assert shift["gram4_on_shell"] != "0", name
        assert shift["gram5_on_shell"] == "0", name
        assert shift["gram5_on_compared_table"] != "0", name
        assert all(set(row) == {"0"} for row in shift["shifted_pair_residuals"]), name
        assert shift["quartic_coefficients"][8] != "0", name
        assert shift["control_coefficients"][8] != "0", name
        assert sum(shift["control_multiplicities"]) == 8, name
        assert all(set(row) == {"0"} for row in shift["control_root_residuals"]), name
        assert (set(shift["control_singlet_cubic_residual"]) == {"0"}) == (name == "six"), name
    for name, count in (("ordinary", 350), ("half_parent", 180)):
        values = data["common_shift"][name]
        assert len(values) == count and all(v[2] != "0" for v in values), name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    if args.receipt.exists():
        raise FileExistsError(args.receipt)
    sympy = sympy_data()
    verify(sympy)
    wolfram_file = HERE / "wolfram/check_soft_cas.wls"
    command = ["wolframscript", "-file", wolfram_file.name]
    wolfram = run(command, cwd=wolfram_file.parent, check=True, capture_output=True, text=True)
    results = json.loads(wolfram.stdout)
    agreed = []
    for key, expected in sympy.items():
        assert results["data"][key] == expected, key
        agreed.append(key)
    sources = [Path(__file__), wolfram_file, CHECK13, CHECK24]
    with args.receipt.open("x", encoding="utf-8") as stream:
        json.dump({
            "status": "CROSS_CAS_CHECKED",
            "python": platform.python_version(),
            "sympy": sp.__version__,
            "wolfram": results["version"],
            "wolfram_exit_code": wolfram.returncode,
            "wolfram_command": command,
            "inputs_sha256": {path.name: sha(path) for path in sources},
            "labels": ["eq:main-soft-shift", "eq:main-uniqueness", "eq:soft-shift-channel"],
            "agreed_values": agreed,
            "data": sympy,
        }, stream, indent=2)
        stream.write("\n")
    print("SymPy and Wolfram agree on shell and chart data, Gram minors, shifted polynomial coefficients,"
          " soft-root remainders, and all 530 W2 channel values.")


if __name__ == "__main__":
    main()
