"""Exact independent audit of the advisor draft's phase and soft formulae.

Run with Python 3 and SymPy. The driver prints canonical residuals, exact
witnesses and runtime versions. It reads no project calculation or CAS output.
The two null-recoil paths are generated from rank-one 2x2 momenta and can be
read as complex four-dimensional momenta. The finite tests do not establish
an all-multiplicity worldsheet or factorization identity.
"""

from functools import cache
from itertools import combinations, product
import json
import platform
from time import perf_counter

import sympy as sp


RESULTS = {}
I = sp.I


def verify(group, actual, expected=0):
    residual = sp.cancel(sp.expand(actual - expected))
    if residual != 0:
        raise AssertionError(f"{group} residual: {residual}")
    RESULTS[group] = RESULTS.get(group, 0) + 1


def pfaffian(matrix):
    """Laplace expansion along the first row, retaining matrix order."""
    @cache
    def minor(indices):
        if not indices:
            return sp.S.One
        return sum(
            (-1) ** (column + 1) * matrix[indices[0], indices[column]]
            * minor(indices[1:column] + indices[column + 1:])
            for column in range(1, len(indices))
            if matrix[indices[0], indices[column]] != 0
        )

    return minor(tuple(range(matrix.rows)))


def chy_and_sewing():
    for n in (4, 6, 8):
        z = [sp.Integer(i * i + 1) for i in range(n)]
        scalar_products = {
            (i, j): sp.Integer((3 * i + 2 * j + i * j) % 13 - 6)
            for i, j in combinations(range(n), 2)
        }
        dot_a = sp.Matrix(n, n, lambda i, j: (
            scalar_products[tuple(sorted((i, j)))] / (z[i] - z[j]) if i != j else 0
        ))
        for i, j in combinations(range(n), 2):
            included = [a for a in range(n) if a not in (i, j)]
            pfreduced = (-1) ** (i + j) / (z[i] - z[j])
            minor = dot_a.extract(included, included)
            polarization = -dot_a.copy()
            for a in (i, j):
                for b in range(n):
                    polarization[a, b] = polarization[b, a] = 0
            polarization[i, j] = 1 / (z[i] - z[j])
            polarization[j, i] = -polarization[i, j]
            whole_reduced = sp.diag(minor, polarization)
            dot_pfaffian = pfreduced * pfaffian(minor)
            verify("chy_pfaffian", pfreduced * pfaffian(whole_reduced),
                   (-1) ** (n // 2) * dot_pfaffian ** 2)
            s_pfaffian = pfreduced * pfaffian(2 * minor)
            verify("chy_pfaffian_scaling", s_pfaffian, 2 ** ((n - 2) // 2) * dot_pfaffian)
            jacobian = sp.Matrix(n - 3, n - 3, lambda r, c: (r + 2) ** c)
            verify("chy_measure_scaling", 1 / (2 * jacobian).det(),
                   sp.Rational(1, 2 ** (n - 3)) / jacobian.det())
            verify("chy_integrand_measure_scaling", s_pfaffian ** 2 / (2 * jacobian).det(),
                   2 * dot_pfaffian ** 2 / jacobian.det())

    s, t, z4 = sp.symbols("s t z4", nonzero=True)
    sij = sp.Matrix([[0, s, -s-t, t], [s, 0, t, -s-t],
                     [-s-t, t, 0, s], [t, -s-t, s, 0]])
    z = (0, 1, -1, z4)
    e4 = sum(sij[3, j] / (z4 - z[j]) for j in range(3))
    solution = sp.solve(sp.fraction(sp.cancel(e4))[0], z4)[0]
    pt = 1 / sp.prod(z[j] - z[(j + 1) % 4] for j in range(4))
    gauge = ((z[0] - z[1]) * (z[1] - z[2]) * (z[2] - z[0])) ** 2
    pf = sij[2, 3] / ((z[2] - z[3]) * (z[0] - z[1]))
    verify("chy_four_z", solution, -t / (2*s + t))
    jacobian = sp.cancel(sp.diff(e4, z4).subs(z4, solution))
    verify("chy_four_jacobian", jacobian, -(2*s + t)**4 / (4*s*t*(s+t)))
    verify("chy_four_s", (gauge * pt * pf**2).subs(z4, solution) / jacobian, s + t)
    verify("chy_four_dot", (gauge * pt * (pf/2)**2).subs(z4, solution) / (jacobian/2), (s+t)/2)

    u, w = sp.symbols("sik sijk", nonzero=True)
    v4 = -u
    j3 = -v4/w
    verify("current_three", j3, u/w)
    RESULTS["current_three_claim_residual"] = str(sp.cancel(j3 - (-u/w)))
    assert j3 - (-u/w) != 0
    # A five-word contact has one current vertex and one propagator. A
    # double-quartic contribution has two of each. Their signs differ.
    for vertices, expected in ((1, -1), (2, 1)):
        total_cayley_vertex_exponent = 2
        verify("current_five_graph_sign", (-1)**(total_cayley_vertex_exponent + vertices), expected)
    for n_left, n_right in product(range(4, 15, 2), repeat=2):
        n = n_left + n_right - 2
        verify("cut_phase_given_fn", (-1)**(n//2), -(-1)**(n_left//2 + n_right//2))


def insertion_word(hard, p, left, r, right):
    return hard[:p] + (left,) + hard[p:r] + (right,) + hard[r:]


def contour_formulae():
    xi, theta, q, phase = sp.symbols("xi theta q E", real=True)
    phase_even = lambda expr: (expr + sp.conjugate(expr)) / 2
    for coefficient in (-I*sp.exp(-I*theta)/2, I*sp.exp(I*theta)/2):
        verify("ref08_phase_even", sp.expand_complex(phase_even(coefficient)), -sp.sin(theta)/2)
    RESULTS["phase_flip_exponent_only_control_at_zero"] = "-I/2, not 0"
    for h in range(3, 11):
        hard = tuple(range(1, h+1))
        divider = (h+1)//2
        qj = dict(zip(hard, sp.symbols(f"q1:{h+1}")))
        for r in range(1, divider+1):
            for i in range(2, r+2):
                p = i-1
                phase18 = sum(qj[j] for j in range(2, i)) - sum(qj[j] for j in range(2, r+1))
                weight = sum(qj[j] for j in range(p+1, r+1))
                verify("ref08_left_arc_phase", phase18, -weight)
                assert insertion_word(hard, p, "b", r, "a") == (
                    tuple(range(1, i)) + ("b",) + tuple(range(i, r+1)) + ("a",) + tuple(range(r+1, h+1))
                )
        for p in range(divider+1, h+1):
            for r in range(p, h+1):
                phase18 = sum(qj[j] for j in range(p+1, h+1)) - sum(qj[j] for j in range(r+1, h+1))
                verify("ref08_right_arc_phase", phase18, sum(qj[j] for j in range(p+1, r+1)))
                assert insertion_word(hard, p, "a", r, "b") == (
                    tuple(range(1, p+1)) + ("a",) + tuple(range(p+1, r+1)) + ("b",) + tuple(range(r+1, h+1))
                )
    four_orderings = (insertion_word((1, 2, 3, 4), 1, "b", 2, "a"),
                      insertion_word((1, 2, 3, 4), 3, "a", 4, "b"))
    assert four_orderings == ((1, "b", 2, "a", 3, 4), (1, 2, 3, "a", 4, "b"))
    RESULTS["disk_four_gluon_orderings"] = four_orderings

    for n in (6, 8, 10):
        hard = tuple(range(2, n-1))
        charges = dict(zip(hard, sp.symbols(f"q2:{n-1}")))
        inv_variables = {(i, j): sp.Symbol(f"s{i}_{j}") for i, j in combinations(hard, 2)}
        q1 = -sum(charges.values())
        for ell in hard:
            low, high = list(range(2, ell)), list(range(n-2, ell, -1))
            for low_pos in combinations(range(len(hard)-1), len(low)):
                low_it, high_it = iter(low), iter(high)
                rho = tuple(next(low_it) if i in low_pos else next(high_it) for i in range(len(hard)-1)) + (ell,)
                pos = {label: i for i, label in enumerate(rho)}
                inv = sum(invariant for (i, j), invariant in inv_variables.items() if pos[i] > pos[j])
                tau = sum((1 if pos[odd] > pos[odd+1] else -1) * (charges[odd] + charges[odd+1])
                          for odd in range(3, n-2, 2))
                original = -q1-charges[2] + (-1)**ell * charges[ell] + tau + inv
                short = charges[ell] + 2*sum(charges[j] for j in range(ell+1, n-1)) + inv
                verify(f"ref08_contour_phase_n{n}", original, short)

    sine_exp = sp.series(sp.sin(xi*q)*sp.exp(I*xi*phase), xi, 0, 4).removeO()
    even = sp.expand(phase_even(sine_exp))
    k1, k2, k3 = q, q*phase, -(q*phase**2/2 + q**3/6)
    verify("kernel_series", sine_exp, xi*k1 + I*xi**2*k2 + xi**3*k3)
    verify("phase_even_kernel_series", even, xi*k1 + xi**3*k3)
    a, b, c, d, w, e = sp.symbols("p11 p12 p21 p22 wij qj", real=True)
    period_entry = sp.Matrix([[a,b], [c,d]])
    phase_row = sp.Matrix([[even, even.subs({q:e, phase:w})]])
    period_matrix = sp.eye(2) + xi**2*period_entry/6
    for j, entry in enumerate(phase_row * period_matrix):
        verify("kernel_period_product", sp.series(entry, xi, 0, 4).removeO(),
               phase_row[0,j] + xi**3*(sp.Matrix([[q,e]])*period_entry)[0,j]/6)
    f, contour_c, pion = sp.symbols("f contour_c pion", nonzero=True)
    verify("scalar_normalization", 4*f*contour_c*pion/(4*xi) * (2/f), 2*contour_c*pion/xi)
    verify("separated_normalization", (-sp.sin(theta)/2)/(4*xi), -sp.sin(theta)/(8*xi))
    verify("separated_field_theory_limit", sp.diff(-sp.sin(xi*q)/8, xi).subs(xi,0), -q/8)
    c0, d0 = sp.symbols("C D")
    gap_series = sp.series(-sp.sin(xi*q) * (c0 + xi**2*d0/6)/xi, xi, 0, 4).removeO()
    verify("separated_gap_cubic", gap_series.coeff(xi,2), (q**3*c0-q*d0)/6)
    gamma_log_quadratic = (a*a+b*b-(a+b)**2)/2
    verify("four_point_period_from_log_gamma", gamma_log_quadratic, -a*b)


def dot(metric, v, w):
    return (v.T*metric*w)[0]


def adjacent_and_conversion():
    eps, xi, channel = sp.symbols("eps xi sab", real=True)
    assert sp.limit(sp.sin(xi*channel)/channel, channel, 0) == xi
    RESULTS["adjacent_naive_zero_negative_control"] = str(sp.limit(sp.sin(xi*channel)/channel, channel, 0))
    for d in (2, 4, 5):
        g = sp.diag(-1, *([1]*(d-1)))
        metric = sp.diag(g, g, 1)
        zero = sp.zeros(d,1)
        p0 = sp.Matrix([1,1] + [0]*(d-2))
        k0 = sp.Matrix([1,-1] + [0]*(d-2))
        p = p0.col_join(zero).col_join(sp.zeros(1,1))
        k = (eps*k0).col_join(zero).col_join(sp.zeros(1,1))
        parent = zero.col_join(I*p0).col_join(sp.zeros(1,1))
        e = zero.col_join(I*eps*k0).col_join(sp.zeros(1,1))
        trace = zero.col_join(zero).col_join(sp.ones(1,1))
        verify("copy_metric_null_trace_current", dot(metric,p,p))
        verify("copy_metric_null_trace_current", dot(metric,parent,parent))
        verify("copy_metric_null_trace_current", dot(metric,parent,trace))
        verify("copy_metric_null_trace_current", dot(metric,trace,trace), 1)
        verify("copy_metric_null_trace_current", dot(metric,parent,k))
        verify("copy_metric_null_trace_current", dot(metric,parent,e), -dot(metric,p,k))
        ea, eb = e, parent
        ka, kb = k, p
        sab = dot(metric,ka+kb,ka+kb)
        n_ab = dot(metric,ea,eb)*(ka-kb) + 2*dot(metric,ea,kb)*eb - 2*dot(metric,eb,ka)*ea
        for a, expected in zip(n_ab/sab, -(ka-kb)/2):
            verify("adjacent_YM_current_copy", a, expected)
        n_equal = dot(metric,eb,eb)*(kb-kb) + 2*dot(metric,eb,kb)*eb - 2*dot(metric,eb,kb)*eb
        assert n_equal == sp.zeros(metric.rows, 1)
        q_internal = -p-k
        # Choose a nonzero copy test polarization, without using q's on-shell condition.
        eq_internal = zero.col_join(I*k0).col_join(sp.zeros(1,1))
        fk = (metric*ka)*(metric*ea).T - (metric*ea)*(metric*ka).T
        fq = (metric*q_internal)*(metric*eq_internal).T - (metric*eq_internal)*(metric*q_internal).T
        ratio = (parent.T*fk*metric.inv()*fq.T*parent)[0] / sab
        expected = -dot(metric,parent,ea)*dot(metric,parent,eq_internal)/2
        verify("soft_conversion_tensor_ratio", ratio, expected)
        verify("soft_conversion_tensor_order_zero", sp.limit(ratio,eps,0))

    # A nearby null split in the determinant representation. This is a
    # local three-point numerator test, which need not model the lower tree.
    def momentum(l, t):
        return sp.Matrix(l)*sp.Matrix(t).T

    ka = momentum((1,eps), (1,2*eps))
    kb = momentum((1,-eps), (1,-2*eps))
    sab = (ka+kb).det()
    verify("adjacent_null_path_sab", sab, 8*eps**2)
    for a in -sab*(ka-kb)/2:
        verify("adjacent_null_path_sine_weighted_numerator_limit",
               sp.limit(sp.sin(xi*sab)*a/sab,eps,0))


def partitions(word):
    if not word:
        yield ()
        return
    for length in range(1, len(word)+1, 2):
        for tail in partitions(word[length:]):
            yield (word[:length],) + tail


def soft_tree_path(n, hard_spins, q_spin):
    eps, x = sp.symbols("eps x")

    def momentum(l, t):
        return sp.Matrix(l)*sp.Matrix(t).T

    hard = n-2
    parent = momentum(*q_spin)
    momenta = {i: momentum(*hard_spins[i-1]) for i in range(2, hard)}
    last_solve = sp.Matrix.hstack(sp.Matrix(hard_spins[0][0]), sp.Matrix(hard_spins[-1][0]))
    right_side = -sum(momenta.values(), sp.zeros(2)) - eps*parent
    solved = last_solve.inv()*right_side
    momenta[1] = sp.Matrix(hard_spins[0][0])*solved.row(0)
    momenta[hard] = sp.Matrix(hard_spins[-1][0])*solved.row(1)
    momenta[n-1], momenta[n] = eps*x*parent, eps*(1-x)*parent
    verify(f"soft_n{n}_parent_null", parent.det())
    for value in momenta.values():
        verify(f"soft_n{n}_external_null", value.det())
    for component in sum(momenta.values(), sp.zeros(2)):
        verify(f"soft_n{n}_momentum_conservation", component)

    @cache
    def prop(word):
        return sp.expand(sum((momenta[i] for i in word), sp.zeros(2)).det())

    @cache
    def numer(word):
        return sum(vertex * sp.prod(current(block) for block in blocks)
                   for vertex, blocks in vertex_terms(word))

    @cache
    def current(word):
        if len(word)==1:
            return sp.S.One
        assert prop(word) != 0
        return -numer(word)/prop(word)

    def vertex_terms(word):
        for blocks in partitions(word):
            if len(blocks)>=3:
                vertex_word = sum(blocks[::2], ())
                yield (-1)**((len(blocks)-1)//2)*prop(vertex_word), blocks

    word = tuple(range(1,n))
    expected_poles = {tuple(range(1,hard)), tuple(range(2,hard+1))}
    actual_poles = set()
    for size in range(3,n-1,2):
        for i in range(len(word)-size+1):
            block = word[i:i+size]
            denominator = prop(block)
            if denominator.coeff(eps,0)==0:
                actual_poles.add(block)
                assert denominator.coeff(eps,1)!=0
    assert actual_poles == expected_poles
    RESULTS[f"soft_n{n}_small_blocks"] = sorted(actual_poles)

    regular, exceptional = [], []
    for vertex, blocks in vertex_terms(word):
        small = expected_poles.intersection(blocks)
        if small:
            (block,) = small
            weight = 1-x if block[0]==1 else x
            verify(f"soft_n{n}_exceptional_ratio", -vertex/prop(block), weight)
            exceptional.append(weight*numer(block))
        else:
            regular.append(vertex*sp.prod(current(block) for block in blocks))
    assert len(exceptional)==2
    # Differentiate the regular terms after exact cancellation of the two
    # order-one channels. Denominators now have nonzero constant terms.
    coeff0, coeff1, coeff2 = (sp.S.Zero,)*3
    for term in regular + exceptional:
        coeff0 += term.subs(eps,0)
        coeff1 += sp.diff(term,eps).subs(eps,0)
        coeff2 += sp.diff(term.subs(x,sp.Rational(1,2)),eps,2).subs(eps,0)/2
    assert sp.degree(sp.expand(coeff0),x) <= 1 and sp.degree(sp.expand(coeff1),x) <= 1
    for index, coeff in enumerate((coeff0, coeff1)):
        verify(f"soft_n{n}_affine_jet_{index}", coeff, (1-x)*coeff.subs(x,0)+x*coeff.subs(x,1))
        for split in (0, 1, sp.Rational(1,2)):
            verify(f"soft_n{n}_endpoint_jet_{index}", coeff.subs(x,split))
        verify(f"soft_n{n}_all_x_jet_{index}", coeff)
    assert coeff2 != 0
    RESULTS[f"soft_n{n}_equal_split_eps2_witness"] = str(coeff2)
    # A negative control that discards the exceptional root terms.
    control = sp.cancel(sum(term.subs(eps,0) for term in regular).subs(x,sp.Rational(1,2)))
    assert control != 0
    RESULTS[f"soft_n{n}_omit_exceptional_eps0_residual"] = str(control)


def main():
    start = perf_counter()
    chy_and_sewing()
    contour_formulae()
    adjacent_and_conversion()
    soft_tree_path(6, [((1,0),None),((2,1),(1,3)),((1,3),(4,-1)),((0,1),None)], ((2,3),(1,2)))
    soft_tree_path(8, [((1,0),None),((2,1),(1,3)),((1,3),(4,-1)),((4,-2),(-1,3)),
                       ((-3,1),(3,-2)),((0,1),None)], ((2,3),(1,2)))
    print(json.dumps({"run_id":"phase-soft-sympy-001", "python":platform.python_version(),
                      "sympy":sp.__version__, "seconds":round(perf_counter()-start,3),
                      "zero_residual_counts_and_witnesses":RESULTS}, indent=2))


if __name__ == "__main__":
    main()
