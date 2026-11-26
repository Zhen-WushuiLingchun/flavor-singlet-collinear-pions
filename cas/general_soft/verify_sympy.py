"""Compare actual Cayley Berends--Giele trees and candidate soft jets exactly."""

import hashlib
import json
import platform
import sys
import time
from functools import cache
from itertools import combinations
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
T = sp.Symbol("epsilon")
ZERO = sp.zeros(4, 1)


def mass(x):
    return x[0] * x[3] - x[1] * x[2]


def dot(x, y):
    return (x[0] * y[3] + x[3] * y[0] - x[1] * y[2] - x[2] * y[1]) / 2


def exact_zero(x):
    return sp.expand(x) == 0


def recoil(delta, h):
    """The analytic rule adds -delta to the total while retaining every hard null leg."""
    return [
        sp.Matrix([-delta[0], -delta[1], 0, 0]) if i == 1
        else sp.Matrix([0, 0, -delta[2], -delta[3]]) if i == 2
        else ZERO
        for i in range(h)
    ]


def shift(hard, differences):
    return [k + T * d for k, d in zip(hard, differences, strict=True)]


def partitions(lo, hi):
    for blocks in range(3, hi - lo + 1, 2):
        for cuts in combinations(range(lo + 1, hi), blocks - 1):
            boundaries = (lo, *cuts, hi)
            words = tuple(zip(boundaries[:-1], boundaries[1:], strict=True))
            if all((b - a) % 2 for a, b in words):
                yield words


@cache
def partitions_frozen(lo, hi):
    # The recursion revisits a given interval; its partition list is immutable.
    return tuple(partitions(lo, hi))


def cayley(legs):
    """Root-last amputation as in CayleyTrees.amplitude, with arbitrary input momenta."""
    @cache
    def momentum(a, b):
        return sum(legs[a:b], ZERO)

    @cache
    def numerator(a, b):
        acc = []
        for blocks in partitions_frozen(a, b):
            odd_sum = sum((momentum(lo, hi) for lo, hi in blocks[::2]), ZERO)
            vertex = (-1) ** ((len(blocks) - 1) // 2) * sp.expand(mass(odd_sum))
            acc.append(vertex * sp.prod(current(lo, hi) for lo, hi in blocks))
        return sp.Add(*acc)

    @cache
    def current(a, b):
        if b - a == 1:
            return sp.S.One
        if (b - a) % 2 == 0:
            return sp.S.Zero
        guard = sp.expand(mass(momentum(a, b)))
        if guard == 0:
            raise ValueError(f"noninvertible Cayley word [{a},{b})")
        return -numerator(a, b) / guard

    return sp.cancel(numerator(0, len(legs) - 1))


def jet(expr):
    n, d = sp.cancel(expr).as_numer_denom()
    nn, dd = sp.Poly(n, T), sp.Poly(d, T)
    n0, n1, d0, d1 = nn.nth(0), nn.nth(1), dd.nth(0), dd.nth(1)
    if d0 == 0:
        raise ValueError(f"Taylor jet requested at a pole: {expr}")
    return (n0 / d0, (n1 * d0 - n0 * d1) / d0**2)


def delta(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def root_at(legs, j):
    return legs[j + 1 :] + legs[: j + 1]


def rooted_hard(hard, direction, j):
    lifted = shift(hard, recoil(direction, len(hard)))
    lifted[j] += T * direction
    return cayley(root_at(lifted, j))


def actual(hard, p, q):
    h = shift(hard, recoil(p + q, len(hard)))
    legs = h + [T * p, T * q]
    assert all(exact_zero(mass(k)) for k in legs)
    assert all(exact_zero(k) for k in sum(legs, ZERO))
    return cayley(legs)


def angles(hard, p, q):
    left, right, parent = hard[-1], hard[0], p + q
    v_l = (dot(left, p) * q - dot(left, q) * p) / dot(left, parent)
    v_r = (dot(right, q) * p - dot(right, p) * q) / dot(right, parent)
    assert dot(left, v_l) == 0 and dot(right, v_r) == 0
    return v_l, v_r


def hard_direction(hard, v, j, projected):
    vecs = recoil(v, len(hard)) if projected else [ZERO] * len(hard)
    vecs[j] = vecs[j] + v
    moved = shift(hard, vecs)
    assert all(sp.expand(mass(k)).coeff(T, 1) == 0 for k in moved)
    if projected:
        assert all(exact_zero(k) for k in sum(moved, ZERO))
    # Always the same hard extension, with L used as the dependent root.
    return jet(cayley(moved))[1]


def show(values):
    return [str(x) for x in values]


def inspect_case(case):
    hard = [sp.Matrix([sp.Rational(x) for x in k]) for k in case["hard"]]
    p = sp.Matrix([sp.Rational(x) for x in case["p"]])
    q = sp.Matrix([sp.Rational(x) for x in case["q"]])
    h = len(hard)
    parent = p + q
    assert case["n"] == h + 2
    assert hard[1][2:] == [0, 0] and hard[2][:2] == [0, 0]
    assert (dot(p, q) == 0) == (case["kind"] == "slice")
    assert all(mass(k) == 0 and k != ZERO for k in hard + [p, q])
    assert sum(hard, ZERO) == ZERO
    endpoint_body = hard + [ZERO]
    guards = {
        (a, w): mass(sum(endpoint_body[a:a + w], ZERO))
        for w in range(3, h, 2)
        for a in range(len(endpoint_body) + 1 - w)
    }
    assert {key for key, v in guards.items() if v == 0} == {(0, h - 1), (1, h - 1)}
    assert all(dot(k, v) != 0 for k in (hard[-1], hard[0]) for v in (p, q, parent))

    exact = actual(hard, p, q)
    measured = jet(exact)
    axis_q0, axis_p0 = actual(hard, p, ZERO), actual(hard, ZERO, q)

    hard0 = cayley(hard)
    assert cayley(root_at(hard, 0)) == hard0
    u = shift(hard, recoil(parent, h))
    w_l = dot(u[-1], q) / (dot(u[-1], parent) + T * dot(p, q))
    w_r = dot(u[0], p) / (dot(u[0], parent) + T * dot(p, q))
    dl_parent = jet(rooted_hard(hard, parent, h - 1))[1]
    dr_parent = jet(rooted_hard(hard, parent, 0))[1]
    dl_q = jet(rooted_hard(hard, q, h - 1))[1]
    dr_p = jet(rooted_hard(hard, p, 0))[1]
    g1 = jet((w_l + w_r - 1) * hard0 + T * (w_l * dl_parent - dl_q + w_r * dr_parent - dr_p))

    # Compute S^(0) directly in the teacher's convention instead of using 1 - w_l - w_r.
    s0 = (
        (dot(u[-1], p - q) + T * dot(p, q)) / (dot(u[-1], parent) + T * dot(p, q))
        + (dot(u[0], q - p) + T * dot(p, q)) / (dot(u[0], parent) + T * dot(p, q))
    ) / 2
    v_l, v_r = angles(hard, p, q)
    ang_projected = hard_direction(hard, v_l, h - 1, True) + hard_direction(hard, v_r, 0, True)
    ang_dependent = hard_direction(hard, v_l, h - 1, False) + hard_direction(hard, v_r, 0, False)
    lower_recoiling = cayley(u)
    hard_recoil_jet = jet(lower_recoiling)
    g2_projected = jet(-s0 * hard0 - T * ang_projected)
    g2_dependent = jet(-s0 * lower_recoiling - T * ang_dependent)
    bad_frozen_hard = jet(-s0 * hard0 - T * ang_dependent)
    wrong_overall_sign = jet(s0 * hard0 + T * ang_projected)
    s0_without_pair_dot = (
        dot(u[-1], p - q) / dot(u[-1], parent) + dot(u[0], q - p) / dot(u[0], parent)
    ) / 2
    bad_no_pair_dot = jet(-s0_without_pair_dot * hard0 - T * ang_projected)

    return {
        "id": case["id"],
        "actual": show(measured),
        "hard0": str(hard0),
        "soft_pair_dot": str(dot(p, q)),
        "endpoint_units": show([dot(hard[-1], parent), dot(hard[0], parent)]),
        "endpoint_interval_masses": [
            [a, length, str(x)] for (a, length), x in sorted(guards.items())
        ],
        "axis_p_only": str(axis_q0),
        "axis_q_only": str(axis_p0),
        "g1": show(g1),
        "g1_residual": show(delta(measured, g1)),
        "g2_projected": show(g2_projected),
        "g2_projected_residual": show(delta(measured, g2_projected)),
        "g2_dependent": show(g2_dependent),
        "g2_dependent_residual": show(delta(measured, g2_dependent)),
        "angular_projected": str(ang_projected),
        "angular_dependent": str(ang_dependent),
        "hard_recoil_jet": show(hard_recoil_jet),
        "wrong_sign_residual": show(delta(measured, wrong_overall_sign)),
        "mixed_extension_residual": show(delta(measured, bad_frozen_hard)),
        "omit_pair_dot_residual": show(delta(measured, bad_no_pair_dot)),
    }


def main():
    start = time.perf_counter()
    fixture = (HERE / "fixture.json").read_bytes()
    cases = [inspect_case(c) for c in json.loads(fixture)["cases"]]
    data = {
        "system": "SymPy",
        "version": sp.__version__,
        "python": platform.python_version(),
        "fixture_sha256": hashlib.sha256(fixture).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "wall_seconds": time.perf_counter() - start,
        "cases": cases,
    }
    with (HERE / "sympy-result.json").open("x", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
        f.write("\n")
    checked = ["g1_residual", "g2_projected_residual", "g2_dependent_residual"]
    failed = [
        (c["id"], key, c[key])
        for c in cases
        for key in checked
        if c[key] != ["0", "0"]
    ]
    failed += [(c["id"], "Adler axis", c["axis_p_only"], c["axis_q_only"])
               for c in cases if c["axis_p_only"] != "0" or c["axis_q_only"] != "0"]
    print(json.dumps({"cases": len(cases), "failed": failed, "wall_seconds": data["wall_seconds"]}))
    return bool(failed)


if __name__ == "__main__":
    sys.exit(main())
