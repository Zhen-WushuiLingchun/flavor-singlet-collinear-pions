"""Six-point audit in exact fraction fields, with independent word recursions.

Run from any directory with Python and SymPy. Output is line-oriented: CHECK
contains a named residual and DATA contains canonical rational-function data.
Coefficient lists use descending lexicographic powers of the stated variables.
The recipes are Ref18 (2.16), (3.1), (3.19), and the advisor TeX equations
eq:review-kernel-coefficients and eq:cayley-current-rules. No saved P2 input is used.
"""

from functools import cache
from itertools import combinations, permutations
from math import prod
import platform

import sympy as sp
from sympy.polys.fields import field


WORDS = tuple(permutations((2, 3, 4)))
WORD_IDS = tuple("".join(map(str, word)) for word in WORDS)
FREE_NAMES = "s12 s13 s14 s23 s24 s34 s25 s35 s45"
CHART_NAMES = "s12 s13 s14 s23 s24 x"
PATH_NAMES = "tau"

PATHS = (
    (((1, 1), (0, 1), (1, 0), (1, 2), (2, 1), (1, 3)),
     ((1, 2), (2, -1), (1, 1), (2, -3))),
    (((1, -1), (2, 1), (0, 1), (1, 2), (1, 1), (1, -2)),
     ((2, 3), (-1, 4), (3, 2), (2, -1))),
)

failures = []
checks = 0


def expr(value):
    return value.as_expr() if hasattr(value, "as_expr") else sp.sympify(value)


def packed(value, names):
    numerator, denominator = sp.cancel(expr(value)).as_numer_denom()
    if not numerator:
        return "0"
    variables = [sp.Symbol(name) for name in names.split()]
    num = sp.Poly(numerator, *variables, domain=sp.QQ)
    den = sp.Poly(denominator, *variables, domain=sp.QQ)
    scale = den.LC()

    def terms(poly):
        return ";".join(
            f"{','.join(map(str, powers))}:{coefficient / scale}"
            for powers, coefficient in poly.terms()
        )

    return f"{terms(num)}/{terms(den)}"


def check(key, residual, names=FREE_NAMES):
    global checks
    checks += 1
    value = packed(residual, names)
    print(f"CHECK|{key}|{value}")
    if value != "0":
        failures.append(key)


def data(key, value, names=FREE_NAMES):
    print(f"DATA|{key}|{packed(value, names)}")


def partitions(word, count):
    for internal in combinations(range(1, len(word)), count - 1):
        cuts = (0, *internal, len(word))
        yield tuple(word[start:end] for start, end in zip(cuts, cuts[1:]))


def bracket_words(bracket):
    """Read an iterated commutator as signed words in the free algebra."""
    if isinstance(bracket, int):
        return ((1, (bracket,)),)
    left, right = map(bracket_words, bracket)
    return tuple(
        term for m, a in left for n, b in right
        for term in ((m * n, a + b), (-m * n, b + a))
    )


def bg_matrices(pair, labels, zero, one):
    """Extract a second-word coefficient by signed block matching in Ref18's EOM."""
    number = len(labels) + 3
    orderings = tuple(permutations(labels))

    def channel(block):
        return sum((pair(i, j) for i, j in combinations(block, 2)), zero)

    def cross(first, second):
        return sum((pair(i, j) for i in first for j in second), zero)

    def matching(blocks, destination, bracket):
        for sign, order in bracket_words(bracket):
            start = 0
            coefficients = []
            for index in order:
                block = blocks[index]
                end = start + len(block)
                other = destination[start:end]
                if set(block) != set(other):
                    break
                coefficients.append(current(block, other))
                start = end
            else:
                yield sign, coefficients

    def numerator(first, second):
        lead, weight2 = zero, zero
        for blocks in partitions(first, 2):
            for sign, ((a0, a2), (b0, b2)) in matching(blocks, second, (0, 1)):
                lead += sign * a0 * b0
                weight2 += sign * (a0 * b2 + a2 * b0)
        for blocks in partitions(first, 3):
            for coefficient, bracket in (
                (-cross(blocks[1], blocks[2]), ((0, 1), 2)),
                (+cross(blocks[0], blocks[1]), (0, (2, 1))),
            ):
                for sign, currents in matching(blocks, second, bracket):
                    weight2 += sign * coefficient * prod(item[0] for item in currents)
        for blocks in partitions(first, 4):
            for coefficient, bracket in ((1, ((0, 1), (3, 2))), (-1, ((0, 2), (3, 1)))):
                for sign, currents in matching(blocks, second, bracket):
                    weight2 += sign * coefficient * prod(item[0] for item in currents)
        return lead, weight2

    @cache
    def current(first, second):
        if len(first) == 1:
            return (one, zero) if first == second else (zero, zero)
        propagator = channel(first)
        assert propagator, f"BG propagator identically zero for {first}"
        return tuple(value / propagator for value in numerator(first, second))

    def inverse(first, second):
        # Ref18 (2.16) unfolded; the dual basis has m(1234|1243)=-1/s12.
        return -prod(
            pair(1, j) + sum((pair(i, j) for i in first[:index]
                              if second.index(i) < second.index(j)), zero)
            for index, j in enumerate(first)
        )

    entries = [
        [numerator((1, *beta, number - 1), (number - 1, 1, *gamma)) for gamma in orderings]
        for beta in orderings
    ]
    z0 = [[entry[0] for entry in row] for row in entries]
    z2 = [[entry[1] for entry in row] for row in entries]
    kernel = [[inverse(gamma, delta) for delta in orderings] for gamma in orderings]
    return z0, z2, kernel


def multiply(left, right):
    return [[sum(a * b for a, b in zip(row, column)) for column in zip(*right)] for row in left]


def symmetric_table(raw, zero):
    return lambda i, j: zero if i == j else raw[tuple(sorted((i, j)))]


def free_table():
    ring, *variables = field(FREE_NAMES, sp.QQ)
    raw = {tuple(map(int, str(name)[1:])): value for name, value in zip(ring.symbols, variables)}
    raw[1, 5] = -sum(raw.values())
    for i in range(1, 6):
        raw[i, 6] = -sum(raw[tuple(sorted((i, j)))] for j in range(1, 6) if j != i)
    return symmetric_table(raw, ring.zero), ring


def matrix_items(matrix):
    for i, row in enumerate(matrix):
        for j, value in enumerate(row):
            yield f"{WORD_IDS[i]}_{WORD_IDS[j]}", i, j, value


def cayley_amplitude(word, pair):
    """Amputate the root of the odd-current recursion, without dividing by its shell."""
    def channel(labels):
        return sum(pair(i, j) for i, j in combinations(labels, 2))

    def vertex(blocks):
        alternating = tuple(label for block in blocks[::2] for label in block)
        return (-1) ** ((len(blocks) - 1) // 2) * channel(alternating)

    def join(labels):
        return sum(
            vertex(blocks) * prod(current(block) for block in blocks)
            for size in range(3, len(labels) + 1, 2) for blocks in partitions(labels, size)
            if all(len(block) % 2 == 1 for block in blocks)
        )

    @cache
    def current(labels):
        if len(labels) == 1:
            return 1
        return -join(labels) / channel(labels)

    return join(word[:-1])


def cayley_six_display(word, pair):
    o, i, j, k, a, b = word

    def channel(*labels):
        return sum(pair(u, v) for u, v in combinations(labels, 2))

    return (
        channel(o, j, a) - pair(o, j) * pair(k, b) / channel(o, i, j)
        - pair(j, a) * pair(i, b) / channel(j, k, a)
        - pair(o, a) * pair(i, k) / channel(i, j, k)
    )


def endpoint_rows(period):
    chart, a, b, c, d, e, x = field(CHART_NAMES, sp.QQ)
    f = -(a + b + c + d + e)
    hard = dict(zip(combinations(range(1, 5), 2), (a, b, c, d, e, f)))
    hard_pair = symmetric_table(hard, chart.zero)
    charges = {i: -sum(hard_pair(i, j) for j in range(1, 5)) for i in range(1, 5)}
    t1, t2, t3, t4 = charges.values()
    guards = {i: hard_pair(1, i) + hard_pair(*set((2, 3, 4)) - {i}) for i in (2, 3, 4)}

    def split_pair(i, j):
        i, j = sorted((i, j))
        if i == j or i > 4:
            return chart.zero
        if j <= 4:
            return hard_pair(i, j)
        return (x if j == 5 else 1 - x) * charges[i]

    def channel(*word):
        return sum(split_pair(i, j) for i, j in combinations(word, 2))

    def specialize(value):
        substitutions = {"s34": f, "s25": t2 / 2, "s35": t3 / 2, "s45": t4 / 2}
        return chart.from_expr(expr(value).subs({sp.Symbol(k): expr(v) for k, v in substitutions.items()}))

    p2 = [[specialize(value) for value in row] for row in period]
    column = []
    k1, k3 = [], []
    for key, (i, j, k) in zip(WORD_IDS, WORDS):
        actual = cayley_amplitude((1, i, j, k, 5, 6), split_pair)
        formula = cayley_six_display((1, i, j, k, 5, 6), split_pair)
        check(f"A6_at_split_recursion_{key}", actual - formula, CHART_NAMES)
        check(f"A6_three_term_cancellation_{key}",
              channel(1, j, 5) - (1 - x) * hard_pair(1, j) - x * hard_pair(i, k), CHART_NAMES)
        check(f"C6_arbitrary_split_{key}", actual + x * (1 - x) * charges[i] * charges[j]
              / ((1 - x) * hard_pair(j, k) + x * hard_pair(1, i)), CHART_NAMES)
        endpoint = chart.from_expr(expr(actual).subs(sp.Symbol("x"), sp.Rational(1, 2)))
        check(f"C6_equal_split_{key}", endpoint + charges[i] * charges[j] / (2 * guards[i]), CHART_NAMES)
        column.append(endpoint)
        data(f"C6_{key}", endpoint, CHART_NAMES)

        prefix = (i, j)
        before = tuple(label for label in prefix if label < k)
        after = tuple(label for label in prefix if label > k)
        allowed = before == tuple(range(2, k)) and after == tuple(range(4, k, -1))
        q = charges[k] / 2
        phase = q + sum(charges[label] for label in range(k + 1, 5)) + sum(
            hard_pair(higher, lower) for higher, lower in combinations((i, j, k), 2) if higher > lower
        )
        eta = (-1) ** (6 + k)
        k1.append(eta * q if allowed else chart.zero)
        k3.append(-eta * (q * phase**2 / 2 + q**3 / 6) if allowed else chart.zero)

    g1 = (t4, -t3, 0, 0, -t3, t2)
    g2 = (0, 0, t4, -t2, t3, -t2)
    g3 = [((c + e) * (b + c)) * u + b * e * v - (t1 * t4 * guards[2] if i == 0 else 0)
          for i, (u, v) in enumerate(zip(g1, g2))]
    # Raw Ref07 Eq. (5.13), in order of appearance on the printed page.
    r3_printed = {
        "234": a*t4*(a-t4),
        "243": a*(f+t4)*(a-f-t4),
        "324": t4*(a+d)*(a+d-t4),
        "432": -(a-f+t1)*(-d+t4+t1)*(-a-d+f+t4),
        "342": -(a+d-t4)*(d+f-t4-t1)*(a-f+t1),
        "423": (a-f-t4)*(a-d-f+t1)*(-d+t4+t1),
    }
    r3 = [r3_printed[key] for key in WORD_IDS]
    remixed = multiply([k1], p2)[0]
    h3 = [2 * cubic + period_term / 3 for cubic, period_term in zip(k3, remixed)]

    def dot(row):
        return sum(u * v for u, v in zip(row, column))

    for z, (key, (i, j, k)) in enumerate(zip(WORD_IDS, WORDS)):
        check(f"H1_equals_G1_{key}", 2 * k1[z] - g1[z], CHART_NAMES)
        check(f"R3_printed_equals_unified_{key}",
              r3[z] - hard_pair(1, i)*charges[k]*(hard_pair(1, i)-charges[k]), CHART_NAMES)
        check(f"six_H3_equals_R3_{key}", 6 * h3[z] - r3[z], CHART_NAMES)
        data(f"H3_{key}", h3[z], CHART_NAMES)
        data(f"R3_{key}", r3[z], CHART_NAMES)

    charge_product = prod(charges.values())
    for i in (2, 3, 4):
        positions = [index for index, word in enumerate(WORDS) if word[0] == i]
        j, k = (label for label in (2, 3, 4) if label != i)
        check(f"Cubic_pair_kinematics_{i}",
              2 * hard_pair(1, i) - charges[j] - charges[k] - guards[i], CHART_NAMES)
        check(f"Cubic_pair_{i}", sum(r3[z] * column[z] for z in positions)
              + hard_pair(1, i) * t2 * t3 * t4 / 2, CHART_NAMES)

    check("G1_C6", dot(g1), CHART_NAMES)
    check("G2_C6", dot(g2), CHART_NAMES)
    check("G3_C6", dot(g3) - charge_product / 2, CHART_NAMES)
    check("R3_C6", dot(r3) - charge_product / 2, CHART_NAMES)
    check("H3_C6", dot(h3) - charge_product / 12, CHART_NAMES)
    check("Ref07_unscaled_vs_contour_coefficient", dot(h3) / 2 - dot(r3) / 12, CHART_NAMES)
    check("source_coupling", dot(h3) - 4 * charge_product / 48, CHART_NAMES)
    data("H3_C6", dot(h3), CHART_NAMES)

    bare, period_correction = 2 * dot(k3), dot(remixed) / 3
    data("2K3_C6", bare, CHART_NAMES)
    data("K1P2_C6_over3", period_correction, CHART_NAMES)
    for i, solve, replacement in ((2, b, -c-d-e), (4, c, -d)):
        residue = chart.from_expr(expr(guards[i] * bare).subs(expr(solve), expr(replacement)))
        assert residue, f"expected nonzero contour residue at d_{i}=0"
        data(f"2K3_C6_residue_d{i}", residue, CHART_NAMES)
        check(f"period_residue_cancels_d{i}", (guards[i] * (bare + period_correction)).as_expr()
              .subs(expr(solve), expr(replacement)), CHART_NAMES)

    difference = [u - chart(v) / 6 for u, v in zip(h3, g3)]
    minor = t2 * difference[2] + t4 * difference[3]
    check("H3_minus_G3_over6_span_obstruction", minor - b * t2 * t4 * (b + e) / 6, CHART_NAMES)
    assert minor
    data("H3_minus_G3_over6_span_obstruction", minor, CHART_NAMES)
    witness = dict(zip(chart.symbols, (1, 2, 3, 4, 5, 0)))
    for key, quantity in (
        ("Ref07_Eq5_12_C6", dot((t4, t2, 0, 0, t2, -t3))),
        ("2K3_C6", bare), ("K1P2_C6_over3", period_correction),
        ("H3_C6", dot(h3)), ("span_obstruction", minor),
    ):
        data(f"witness_{key}", expr(quantity).subs(witness), CHART_NAMES)
    check("Ref07_Eq5_12_printed_witness", expr(dot((t4, t2, 0, 0, t2, -t3))).subs(witness) + 7, CHART_NAMES)


def spinor_path(input_data):
    """Conserve 4-dim. momenta by solving two hard anti-spinors for exact recoil."""
    ring, tau = field(PATH_NAMES, sp.QQ)
    left, right = input_data
    l1, l2, l3, l4, parent, normal = left
    r1, r2, parent_r, normal_r = right

    def outer(l, r):
        return tuple(tuple(ring(u) * ring(v) for v in r) for u in l)

    def det(matrix):
        (a, b), (c, d) = matrix
        return a*d - b*c

    a5 = tuple(p + tau * u for p, u in zip(parent, normal))
    a6 = tuple(p - tau * u for p, u in zip(parent, normal))
    b5 = tuple((p + tau * u) / 2 for p, u in zip(parent_r, normal_r))
    b6 = tuple((p - tau * u) / 2 for p, u in zip(parent_r, normal_r))
    fixed_momenta = (outer(l1, r1), outer(l2, r2), outer(a5, b5), outer(a6, b6))
    recoil = [[-sum(k[i][j] for k in fixed_momenta) for j in (0, 1)] for i in (0, 1)]
    determinant = l3[0] * l4[1] - l3[1] * l4[0]
    r3 = tuple((l4[1] * recoil[0][j] - l4[0] * recoil[1][j]) / determinant for j in (0, 1))
    r4 = tuple((-l3[1] * recoil[0][j] + l3[0] * recoil[1][j]) / determinant for j in (0, 1))
    momenta = (*fixed_momenta[:2], outer(l3, r3), outer(l4, r4), *fixed_momenta[2:])
    pair = lambda i, j: det(tuple(tuple(momenta[i-1][a][b] + momenta[j-1][a][b]
                                        for b in (0, 1)) for a in (0, 1)))
    return ring, tau, momenta, det, pair


def yang_mills_bridge():
    """Ref07 (2.35)-(2.37) with a nine-component momentum-copy metric."""
    ring, tau, matrices, _, pair = spinor_path(PATHS[0])
    zero = (ring.zero,) * 9
    trace = (*zero[:-1], ring.one)

    def add(*vectors):
        return tuple(sum(components) for components in zip(*vectors))

    def scale(coefficient, vector):
        return tuple(coefficient * component for component in vector)

    def determinant_metric(a, b):
        return (a[0] * b[3] + a[3] * b[0] - a[1] * b[2] - a[2] * b[1]) / 2

    def dot(a, b):
        return determinant_metric(a[:4], b[:4]) - determinant_metric(a[4:8], b[4:8]) + a[8]*b[8]

    def at_zero(value):
        numerator, denominator = sp.cancel(expr(value)).as_numer_denom()
        assert denominator.subs(ring.symbols[0], 0) != 0
        return (numerator / denominator).subs(ring.symbols[0], 0)

    def v3(p, q, a, b):
        return add(scale(dot(a, b), add(p, scale(-1, q))),
                   scale(dot(a, add(p, scale(2, q))), b),
                   scale(-dot(b, add(scale(2, p), q)), a))

    def v4(a, b, c):
        return add(scale(2*dot(a, c), b), scale(-dot(b, c), a), scale(-dot(a, b), c))

    momenta = [(*matrix[0], *matrix[1], *zero[4:]) for matrix in matrices]
    pion_polarizations = [(*zero[:4], *momentum[:4], ring.zero) for momentum in momenta]
    parent_half = tuple(ring.from_expr(at_zero(component)) for component in pion_polarizations[4])
    p, q = momenta[4:]
    ep, eq = pion_polarizations[4:]
    u = scale(1 / (2*tau), add(p, scale(-1, q)))
    check("strict_bridge_ea_u", dot(ep, u), PATH_NAMES)
    check("strict_bridge_eb_u", dot(eq, u), PATH_NAMES)
    check("strict_bridge_ea_eb", dot(ep, eq) + pair(5, 6)/2, PATH_NAMES)
    for index, component in enumerate(add(
            scale(1 / pair(5, 6), v3(p, q, ep, eq)), scale(ring(1)/2, add(p, scale(-1, q))))):
        check(f"strict_bridge_canceled_current_{index}", component, PATH_NAMES)

    def amplitudes(polarizations):
        @cache
        def momentum(word):
            return add(*(momenta[i - 1] for i in word))

        @cache
        def numerator(word):
            cubics = [v3(momentum(a), momentum(b), current(a), current(b)) for a, b in partitions(word, 2)]
            quartics = [v4(current(a), current(b), current(c)) for a, b, c in partitions(word, 3)]
            return add(*cubics, *quartics)

        @cache
        def current(word):
            if len(word) == 1:
                return polarizations[word[0] - 1]
            return scale(1 / dot(momentum(word), momentum(word)), numerator(word))

        return [dot(polarizations[0], numerator((*word, 5, 6))) for word in WORDS]

    # Compare the momentum-copy transport with the Ref07 null-rotation
    # transport, which fixes Q/2 when its reference vectors are orthogonal to Q.
    for trace_legs in ((1, 4), (2, 3)):
        copies = [trace if i in trace_legs else polarization
                  for i, polarization in enumerate(pion_polarizations, 1)]
        frozen = [*copies[:4], parent_half, parent_half]
        prefix = "".join(map(str, trace_legs))
        for key, word, copy, strict in zip(WORD_IDS, WORDS, amplitudes(copies), amplitudes(frozen)):
            cayley = cayley_amplitude((1, *word, 5, 6), pair)
            check(f"strict_bridge_{prefix}_YM_plus_Cayley_{key}", copy + cayley, PATH_NAMES)
            check(f"strict_bridge_{prefix}_transport_finite_{key}", at_zero(copy - strict), PATH_NAMES)
            data(f"strict_bridge_{prefix}_reduced_finite_{key}", -at_zero(strict), PATH_NAMES)

    d0, d1, a0, apole = sp.symbols("d0 d1 a0 apole")
    parameter = ring.symbols[0]
    expanded = sp.expand((d0 + parameter*d1)*(apole/parameter + a0)).coeff(parameter, 0)
    check("strict_bridge_laurent_finite_coefficient", expanded - (d0*a0 + d1*apole), "d0 d1 a0 apole")


def period_insertion():
    x0, x1, x2, c0, c1, c2 = sp.symbols("x0 x1 x2 c0 c1 c2")
    relation = x0*c0 + (x0+x1)*c1 + (x0+x1+x2)*c2
    jacobian = sp.Matrix([sp.expand(relation).coeff(x) for x in (x0, x1, x2)]).jacobian((c0, c1, c2))
    check("period_constant_insertion_full_rank", jacobian.det() - 1)


def path_checks(index, input_data, free_period):
    ring, tau, momenta, det, pair = spinor_path(input_data)
    for i, momentum in enumerate(momenta, 1):
        check(f"path{index}_null_{i}", det(momentum), PATH_NAMES)
    for a, b in ((0, 0), (0, 1), (1, 0), (1, 1)):
        check(f"path{index}_conservation_{a}{b}", sum(k[a][b] for k in momenta), PATH_NAMES)
        check(f"path{index}_equal_split_{a}{b}",
              expr(momenta[4][a][b] - momenta[5][a][b]).subs(ring.symbols[0], 0), PATH_NAMES)

    def value_at_zero(item):
        return sp.cancel(expr(item)).subs(ring.symbols[0], 0)

    assert pair(5, 6) and value_at_zero(pair(5, 6) / tau**2) != 0
    data(f"path{index}_s56", pair(5, 6), PATH_NAMES)
    for size in range(2, 5):
        for block in combinations(range(1, 6), size):
            channel = sum(pair(i, j) for i, j in combinations(block, 2))
            assert channel, (index, block)
            if block != (1, 2, 3, 4):
                assert value_at_zero(channel) != 0, (index, block)

    z0, z2, kernel = bg_matrices(pair, (2, 3, 4), ring.zero, ring.one)
    period = multiply(z2, kernel)
    for key, i, j, result in matrix_items(multiply(z0, kernel)):
        check(f"path{index}_Z0S_{key}", result - int(i == j), PATH_NAMES)
    substitutions = {sp.Symbol(name): expr(pair(*map(int, name[1:]))) for name in FREE_NAMES.split()}
    for key, i, j, value in matrix_items(period):
        check(f"path{index}_P2_denominator_{key}",
              sp.Poly(value.denom.as_expr(), ring.symbols[0]).monic().as_expr() - 1, PATH_NAMES)
        check(f"path{index}_P2_generic_{key}", value - ring.from_expr(
            expr(free_period[i][j]).subs(substitutions, simultaneous=True)), PATH_NAMES)
        data(f"path{index}_P2_endpoint_{key}", value_at_zero(value), PATH_NAMES)
    lead = value_at_zero(tau**2 * z0[0][0])
    assert lead not in (0, sp.nan, sp.zoo, sp.oo, -sp.oo), f"missing double pole on path {index}"
    data(f"path{index}_tau2_Z0_234_234_endpoint", lead, PATH_NAMES)
    data(f"path{index}_Z0_234_234", z0[0][0], PATH_NAMES)


def main():
    print(f"VERSION|sympy|{sp.__version__} Python {platform.python_version()}")
    pair, ring = free_table()
    z0, z2, kernel = bg_matrices(pair, (2, 3, 4), ring.zero, ring.one)
    period = multiply(z2, kernel)
    for key, i, j, result in matrix_items(multiply(z0, kernel)):
        check(f"free_Z0S_{key}", result - int(i == j))
    for key, _, _, result in matrix_items(period):
        check(f"free_P2_denominator_{key}", sp.Poly(result.denom.as_expr(), *ring.symbols).monic().as_expr() - 1)
        assert all(sum(powers) == 2 for powers in result.numer.monoms())
        data(f"free_P2_{key}", result)
    for key, word in zip(WORD_IDS, WORDS):
        order = (1, *word, 5, 6)
        check(f"A6_generic_recursion_{key}", cayley_amplitude(order, pair) - cayley_six_display(order, pair))

    b_ring, b_s, b_t = field("s12 s23", sp.QQ)
    b_pairs = symmetric_table({(1, 2): b_s, (2, 3): b_t, (1, 3): -b_s-b_t}, b_ring.zero)
    check("A4_recursion", cayley_amplitude((1, 2, 3, 4), b_pairs) - b_s - b_t, "s12 s23")
    z0four, z2four, s_four = bg_matrices(b_pairs, (2,), b_ring.zero, b_ring.one)
    check("four_point_orientation_Z0", z0four[0][0] + 1/b_s, "s12 s23")
    check("four_point_beta_BG", (z2four[0][0] * s_four[0][0]) + b_s*b_t, "s12 s23")
    alpha, s, t = sp.symbols("alpha s12 s23")
    log_f = sp.loggamma(1 + alpha*s) + sp.loggamma(1 + alpha*t) - sp.loggamma(1 + alpha*(s+t))
    check("four_point_beta_logGamma", sp.simplify(6/sp.pi**2 * sp.series(log_f, alpha, 0, 3)
          .removeO().coeff(alpha, 2)) + s*t, "s12 s23")
    endpoint_rows(period)
    for index, input_data in enumerate(PATHS, 1):
        path_checks(index, input_data, period)
    yang_mills_bridge()
    period_insertion()
    print(f"SUMMARY|checks|{checks}|failures|{len(failures)}")
    return bool(failures)


if __name__ == "__main__":
    raise SystemExit(main())
