"""Exact worldsheet deltas for the proposed v1.17 manuscript.

The BG generator uses noncommutative word polynomials, not a transcription
of the paired double-current loop. Its commutator vertices are the literal
029 vertices in a different algebraic representation. The leading matrix
is inverted independently and checked against the closed KLT product.
This is bounded CROSS_CAS_CHECKED evidence, not an all-n sampling proof.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations
import json
from pathlib import Path
import sys

import sympy as sp


def add(*polys):
    result = defaultdict(lambda: sp.S.Zero)
    for poly in polys:
        for word, value in poly.items():
            result[word] += value
    return {word: sp.cancel(value) for word, value in result.items() if value != 0}


def scale(poly, value):
    return {word: sp.cancel(value * coefficient) for word, coefficient in poly.items()}


def multiply(left, right):
    result = defaultdict(lambda: sp.S.Zero)
    for a, x in left.items():
        for b, y in right.items():
            result[a + b] += x * y
    return dict(result)


def bracket(left, right):
    return add(multiply(left, right), scale(multiply(right, left), -1))


def splits(word, count):
    for cuts in combinations(range(1, len(word)), count - 1):
        edges = (0,) + cuts + (len(word),)
        yield tuple(word[edges[i]:edges[i + 1]] for i in range(count))


def cubic12(a, b, c):
    return bracket(a, bracket(c, b))


def cubic23(a, b, c):
    return bracket(bracket(b, a), c)


def quartic(a, b, c, d):
    return add(bracket(bracket(a, b), bracket(d, c)),
               bracket(bracket(a, c), bracket(b, d)))


def word_currents(table):
    def pair(i, j):
        return sp.S.Zero if i == j else table[tuple(sorted((i, j)))]

    def mass(word):
        return sum((pair(i, j) for i, j in combinations(word, 2)), sp.S.Zero)

    def dot(left, right):
        return sum((pair(i, j) for i in left for j in right), sp.S.Zero)

    @lru_cache(None)
    def current(word):
        if len(word) == 1:
            return ({word: sp.S.One}, {})
        n0, n2 = numerator(word)
        # The complete root is never passed here by the amputated numerator.
        return scale(n0, 1 / mass(word)), scale(n2, 1 / mass(word))

    @lru_cache(None)
    def numerator(word):
        leading, weight_two = {}, {}
        for left, right in splits(word, 2):
            a0, a2 = current(left)
            b0, b2 = current(right)
            leading = add(leading, bracket(a0, b0))
            weight_two = add(weight_two, bracket(a0, b2), bracket(a2, b0))
        for a, b, c in splits(word, 3):
            p, q, r = current(a)[0], current(b)[0], current(c)[0]
            weight_two = add(weight_two, scale(cubic12(p, q, r), dot(a, b)),
                             scale(cubic23(p, q, r), dot(b, c)))
        for a, b, c, d in splits(word, 4):
            weight_two = add(weight_two, quartic(*(current(x)[0] for x in (a, b, c, d))))
        return leading, weight_two

    return numerator


def kernel_product(table, gamma, delta):
    """The closed product obtained by eliminating letters right to left."""
    pair = lambda i, j: table[tuple(sorted((i, j)))]
    position = {a: i for i, a in enumerate(delta)}
    return -sp.prod(pair(1, a) + sum(pair(b, a) for b in gamma[:k]
                                   if position[b] < position[a])
                    for k, a in enumerate(gamma))


def matrices(n, table):
    columns = list(permutations(range(2, n - 1)))
    numerator = word_currents(table)
    currents = [numerator((1,) + beta + (n - 1,)) for beta in columns]
    z0 = sp.Matrix([[currents[i][0].get((n - 1, 1) + gamma, 0)
                     for gamma in columns] for i in range(len(columns))])
    z2 = sp.Matrix([[currents[i][1].get((n - 1, 1) + gamma, 0)
                     for gamma in columns] for i in range(len(columns))])
    # Independent matrix construction, with the literal product checked below.
    inverse = z0.inv().applyfunc(sp.cancel)
    literal = sp.Matrix([[kernel_product(table, gamma, delta)
                          for delta in columns] for gamma in columns])
    return columns, z0, z2, inverse, literal, (z2 * inverse).applyfunc(sp.cancel)


def rational(value):
    value = sp.Rational(value)
    return [int(value.p), int(value.q)]


def canonical(value, variables):
    """Reduced rational function with monic lex-leading denominator over QQ."""
    num, den = sp.fraction(sp.cancel(value))
    pn, pd = sp.Poly(num, *variables, domain=sp.QQ), sp.Poly(den, *variables, domain=sp.QQ)
    leading = pd.LC()
    terms = lambda p: [[list(powers), rational(coefficient / leading)]
                       for powers, coefficient in sorted(p.terms()) if coefficient != 0]
    return {"numerator": terms(pn), "denominator": terms(pd)}


def encoded_matrix(matrix, variables):
    return [[canonical(matrix[i, j], variables) for j in range(matrix.cols)]
            for i in range(matrix.rows)]


def residual_zero(matrix):
    return all(sp.cancel(entry) == 0 for entry in matrix)


def build():
    checks = []

    def check(name, condition):
        checks.append({"id": name, "passed": bool(condition)})

    units = [{(a,): sp.S.One} for a in range(1, 5)]
    vertex_terms = lambda p: [[list(word), int(value)] for word, value in sorted(p.items()) if value]
    vertices = {"cubic12": vertex_terms(cubic12(*units[:3])),
                "cubic23": vertex_terms(cubic23(*units[:3])),
                "quartic": vertex_terms(quartic(*units))}
    check("vertex_word_counts", [len(vertices[k]) for k in vertices] == [4, 4, 16])

    s, t = sp.symbols("q12 q23")
    a, x = sp.symbols("a x")
    # Gamma(1+z) is analytic at z=0. The pole factors in a*Beta have already
    # been extracted by Gamma(1+z)=z Gamma(z), not by endpoint substitution.
    log_ratio = sp.series(sp.loggamma(1 + a*s) + sp.loggamma(1 + a*t)
                          - sp.loggamma(1 + a*(s+t)), a, 0, 3).removeO()
    gamma_ratio = sp.series(sp.exp(log_ratio), a, 0, 3).removeO().expand()
    ratio_coeff = [sp.simplify(gamma_ratio.coeff(a, w)) for w in range(3)]
    check("beta_gamma_c0", ratio_coeff[0] == 1)
    check("beta_gamma_c1", ratio_coeff[1] == 0)
    check("beta_gamma_c2", sp.simplify(ratio_coeff[2] / sp.zeta(2) + s*t) == 0)
    table4 = {(1, 2): s, (2, 3): t, (1, 3): -s-t}
    root4 = word_currents(table4)((1, 2, 3))
    positions = {1: sp.S.Zero, 2: x, 3: sp.S.One}
    beta_words = []
    for word in permutations((1, 2, 3)):
        pt = 1 / sp.prod(positions[word[i]] - positions[word[i+1]] for i in range(2))
        left = sp.limit(x*pt, x, 0)
        right = sp.limit((1-x)*pt, x, 1)
        check("beta_PT_" + "".join(map(str, word)), sp.cancel(pt-left/x-right/(1-x)) == 0)
        leading = left/s + right/t
        coefficients = [sp.cancel(leading*ratio_coeff[0]),
                        sp.cancel(leading*ratio_coeff[1]),
                        sp.cancel(leading*ratio_coeff[2]/sp.zeta(2))]
        check("beta_BG_" + "".join(map(str, word)),
              sp.cancel(coefficients[0]-root4[0].get(word, 0)) == 0 and
              coefficients[1] == 0 and sp.cancel(coefficients[2]-root4[1].get(word, 0)) == 0)
        beta_words.append({"word": list(word), "PT": canonical(pt, [x]),
                           "PT_partial_fraction_weights": [int(left), int(right)],
                           "coefficients_zeta2_stripped_at_w2": [canonical(c, [s, t]) for c in coefficients]})
    common = {"vertex_word_terms": vertices,
              "beta": {"variables": [str(s), str(t)], "words": beta_words,
                       "gamma_ratio_coefficients": [canonical(c if w < 2 else c/sp.zeta(2), [s, t])
                                                    for w, c in enumerate(ratio_coeff)]}}

    generic = {}
    for n in (4, 5):
        pairs = [(i, j) for i in range(1, n) for j in range(i+1, n) if (i, j) != (1, n-1)]
        variables = list(sp.symbols(" ".join("q"+str(i)+str(j) for i, j in pairs)))
        table = dict(zip(pairs, variables))
        table[(1, n-1)] = -sum(variables)
        columns, z0, z2, inverse, literal, period = matrices(n, table)
        double = {p: 2*v for p, v in table.items()}
        _, dz0, dz2, _, dliteral, dperiod = matrices(n, double)
        m, phase = n-3, (-1)**n
        raw = [phase*z0, sp.zeros(len(columns)), phase*z2]
        doubled_raw = [phase*dz0, sp.zeros(len(columns)), phase*dz2]
        check(f"n{n}_kernel_inverse", residual_zero(inverse-literal))
        check(f"n{n}_ZS_identity", residual_zero(z0*literal-sp.eye(len(columns))))
        check(f"n{n}_P2_polynomial", all(sp.Poly(sp.cancel(e), *variables, domain=sp.QQ).total_degree() == 2
                                          for e in period if e != 0))
        for w in range(3):
            check(f"n{n}_raw_scale_w{w}", residual_zero(doubled_raw[w]-sp.Rational(2)**(w-m)*raw[w]))
        check(f"n{n}_dual_scale", residual_zero(dliteral-2**m*literal))
        check(f"n{n}_period_scale", residual_zero(dperiod-4*period))
        check(f"n{n}_raw_phase_pairing", residual_zero(raw[0]*(phase*literal)-sp.eye(len(columns))))
        common[f"n{n}"] = {"variables": [str(v) for v in variables], "columns": [list(c) for c in columns],
                              "extreme_pair": [1, n-1], "extreme_value": canonical(table[(1, n-1)], variables),
                              "raw_phase": phase, "Z0": encoded_matrix(z0, variables),
                              "Z2": encoded_matrix(z2, variables), "Smat": encoded_matrix(literal, variables),
                              "ZS": encoded_matrix(z0*literal, variables), "P2": encoded_matrix(period, variables),
                              "raw_coefficients_zeta2_stripped_at_w2": [encoded_matrix(c, variables) for c in raw],
                              "raw_dual": encoded_matrix(phase*literal, variables),
                              "full_raw_coefficients": [encoded_matrix(c, variables) for c in doubled_raw],
                              "full_raw_dual": encoded_matrix(phase*dliteral, variables),
                              "full_P2": encoded_matrix(dperiod, variables),
                              "kernel_determinant": canonical(literal.det(), variables)}
        generic[n] = (variables, table, columns, z0, z2, literal, period)

    # A genuine complex bilinear equal-split point, not a fitted endpoint.
    gram = sp.Matrix([[0, 1, 2, 0], [1, 0, -3, 0], [2, -3, 0, 0], [0, 0, 0, 1]])
    hard = [sp.eye(4)[:, i] for i in range(3)]
    parent = -sum(hard, sp.zeros(4, 1))
    momenta = hard + [parent/2, parent/2]
    dot = lambda u, v: (u.T*gram*v)[0]
    q = {(i+1, j+1): dot(momenta[i], momenta[j]) for i in range(4) for j in range(i+1, 4)}
    variables, table, columns, z0, z2, kernel, period = generic[5]
    values = [q[p] for p in table if p != (1, 4)]
    endpoint = dict(zip(variables, values))
    check("endpoint_nullness", all(dot(k, k) == 0 for k in momenta))
    check("endpoint_conservation", sum(momenta, sp.zeros(4, 1)) == sp.zeros(4, 1))
    check("endpoint_total_pair_zero", sum(q.values()) == 0)
    check("endpoint_hard_mass_zero", q[(1, 2)]+q[(1, 3)]+q[(2, 3)] == 0)
    check("endpoint_extreme_elimination", table[(1, 4)].subs(endpoint) == q[(1, 4)])
    tau = sp.Symbol("tau")
    path = {v: endpoint[v]+tau for v in variables}
    specialized = period.subs(endpoint)
    path_polynomial = period.subs(path).applyfunc(sp.expand)
    term_paths, residues, finite_terms = [], [], []
    for i in range(2):
        tr, rr, fr = [], [], []
        for j in range(2):
            terms = [sp.cancel((z2[i, k]*kernel[k, j]).subs(path)) for k in range(2)]
            poles = [sp.limit(tau*c, tau, 0) for c in terms]
            finite = [sp.limit(c-p/tau, tau, 0) for c, p in zip(terms, poles)]
            check(f"endpoint_pole_cancellation_{i}_{j}", sum(poles) == 0)
            check(f"endpoint_finite_part_{i}_{j}", sum(finite) == specialized[i, j])
            check(f"endpoint_cleared_path_{i}_{j}", sp.cancel(sum(terms)-path_polynomial[i, j]) == 0)
            tr.append([canonical(c, [tau]) for c in terms])
            rr.append([rational(c) for c in poles]); fr.append([rational(c) for c in finite])
        term_paths.append(tr); residues.append(rr); finite_terms.append(fr)
    check("endpoint_nonzero_individual_pole", any(v[0] != 0 for row in residues for entry in row for v in entry))
    subset_path = []
    for size in (2, 3):
        for subset in combinations(range(1, 5), size):
            mass = sum(table[p] for p in combinations(subset, 2)).subs(path)
            check("endpoint_path_mass_"+"".join(map(str, subset)), sp.cancel(mass) != 0)
            subset_path.append({"subset": list(subset), "mass_path": canonical(mass, [tau])})
    common["singular_endpoint"] = {"metric": [[int(v) for v in row] for row in gram.tolist()],
                                     "momenta": [[rational(v) for v in k] for k in momenta],
                                     "free_coordinate_values": [rational(v) for v in values],
                                     "finite_pairs": [{"pair": list(p), "value": rational(v)} for p, v in sorted(q.items())],
                                     "proper_subset_mass_paths": subset_path, "KLT_summand_paths": term_paths,
                                     "summand_pole_residues": residues, "summand_finite_parts": finite_terms,
                                     "cleared_P2_path": encoded_matrix(path_polynomial, [tau]),
                                     "P2_endpoint": encoded_matrix(specialized, variables),
                                     "full_P2_endpoint": encoded_matrix(4*specialized, variables)}
    return {"status": "PASS" if all(c["passed"] for c in checks) else "FAIL",
            "version": sp.__version__, "python_version": sys.version.split()[0],
            "implementation": "Noncommutative word-polynomial BG vertices; independent leading matrix inverse",
            "checks": checks, "common": common,
            "claim_ceiling": "Exact n4/n5 computational deltas only; all-n claims come from separate accepted Lean proofs"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    if args.out.exists():
        raise FileExistsError(args.out)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    data = build()
    args.out.write_text(json.dumps(data, sort_keys=True, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({k: data[k] for k in ("status", "version", "python_version")}) +
          " checks=" + str(len(data["checks"])), flush=True)
    raise SystemExit(0 if data["status"] == "PASS" else 1)


if __name__ == "__main__":
    main()
