#!/usr/bin/env python3
"""Replay the ordered YM/Cayley comparison with exact SymPy arithmetic.

Run `python -B bg_sympy.py` from this directory. The output is a JSON record
of raw values and checked relations. YM uses the Feynman-gauge vector BG
recursion; Cayley uses scalar odd-block currents with the opposite propagator
sign. The eight-point residue is extracted from the full rational BG on a
massless, conserving path. No scattering-equation input is used.
"""

import json
import platform
from functools import cache
from itertools import combinations
from math import prod

import sympy as sp
from sympy.polys.fields import field


ZERO = sp.S.Zero
ONE = sp.S.One


def add(*vectors):
    return tuple(sum(components) for components in zip(*vectors))


def scale(a, vector):
    return tuple(a * component for component in vector)


def dot4(a, b):
    return (a[0]*b[3] + a[3]*b[0] - a[1]*b[2] - a[2]*b[1]) / 2


def dot9(a, b):
    return dot4(a[:4], b[:4]) - dot4(a[4:8], b[4:8]) + a[8]*b[8]


def partitions(word, arity):
    for cuts in combinations(range(1, len(word)), arity - 1):
        bounds = (0, *cuts, len(word))
        yield tuple(word[a:b] for a, b in zip(bounds, bounds[1:]))


def ym_numerator(momenta, eps, dot, quartic=True):
    """Root-off ordered Feynman numerator. Each child uses +1/P^2."""
    @cache
    def momentum(word):
        return add(*(momenta[i] for i in word))

    @cache
    def current(word):
        if len(word) == 1:
            return eps[word[0]]
        p = momentum(word)
        return scale(1 / dot(p, p), numerator(word))

    @cache
    def numerator(word):
        terms = []
        for left, right in partitions(word, 2):
            a, b = current(left), current(right)
            p, q = momentum(left), momentum(right)
            terms.append(add(
                scale(dot(a, b), add(p, scale(-1, q))),
                scale(dot(a, add(p, scale(2, q))), b),
                scale(-dot(b, add(scale(2, p), q)), a),
            ))
        if quartic:
            for left, middle, right in partitions(word, 3):
                a, b, c = current(left), current(middle), current(right)
                terms.append(add(scale(2 * dot(a, c), b),
                                 scale(-dot(b, c), a), scale(-dot(a, b), c)))
        return add(*terms)

    return numerator


def cayley(momenta, dot, word):
    """Amplitude is the amputated vertex sum, with -1/P^2 on pion edges."""
    @cache
    def momentum(labels):
        return add(*(momenta[i] for i in labels))

    @cache
    def current(labels):
        if len(labels) == 1:
            return 1
        p = momentum(labels)
        return -root_sum(labels) / dot(p, p)

    @cache
    def root_sum(labels):
        total = 0
        for arity in range(3, len(labels) + 1, 2):
            for blocks in partitions(labels, arity):
                if any(len(block) % 2 == 0 for block in blocks):
                    continue
                p_odd = add(*(momentum(block) for block in blocks[::2]))
                v = (-1)**((arity - 1)//2) * dot(p_odd, p_odd)
                total += v * prod(current(block) for block in blocks)
        return total

    return root_sum(word[:-1])


def outer(left, right):
    return tuple(a*b for a in left for b in right)


def spinors(n, cut_parameter=None):
    left = [(1, x) for x in (1, 2, -1, 3, -3, 4)[:n-2]] + [(1, 0), (0, 1)]
    right = [(2, 1), (-1, 3), (3, -2), (1, 4), (-2, -3), (4, 5)][:n-2]
    if cut_parameter is not None:
        right[2:4] = [(1, 18 - cut_parameter), (2, 4)]
    tail = [tuple(-sum(l[j]*r[i] for l, r in zip(left, right)) for i in range(2))
            for j in range(2)]
    return left, right + tail


def momenta4(n, cut_parameter=None):
    left, right = spinors(n, cut_parameter)
    convert = sp.Integer if cut_parameter is None else cut_parameter.field
    return {i: tuple(convert(x) for x in outer(l, r))
            for i, (l, r) in enumerate(zip(left, right), 1)}


def dimensionally_reduce(momenta, trace, copy_phase=1):
    # B ⊕ (-B) ⊕ 1 is isometric over C to B ⊕ B ⊕ 1 after multiplying
    # the copy by i. copy_phase=i instead evaluates the missing-i control.
    zero = next(iter(momenta.values()))[0] * 0
    z = (zero,) * 4
    p = {i: (*k, *z, zero) for i, k in momenta.items()}
    eps = {i: (*z, *z, zero + 1) if i in trace else (*z, *scale(copy_phase, k), zero)
           for i, k in momenta.items()}
    return p, eps


def amp_ym(p, eps, dot, word, quartic=True):
    return dot(eps[word[-1]], ym_numerator(p, eps, dot, quartic)(word[:-1]))


def channel_table(p, dot, order):
    """One representative per planar channel, identifying complements."""
    channels = {}
    for root in range(len(order)):
        rotated = order[root:] + order[:root]
        for width in range(2, len(order) - 1):
            labels = rotated[:width]
            channel = tuple(sorted(labels))
            complement = tuple(sorted(rotated[width:]))
            key = min(channel, complement)
            k = add(*(p[i] for i in labels))
            if key in channels:
                assert channels[key] == dot(k, k), (labels, key)
            channels[key] = dot(k, k)
    return channels


def expr(value):
    return value.as_expr() if hasattr(value, "as_expr") else sp.sympify(value)


def canonical(value):
    exact = expr(value)
    assert not exact.has(sp.Float), ("inexact value", exact)
    return sp.cancel(exact)


class Verification:
    def __init__(self):
        self.data = {}
        self.checks = []

    def raw(self, key, value):
        assert key not in self.data, key
        self.data[key] = str(canonical(value))

    def zero(self, key, value):
        assert canonical(value) == 0, (key, value)
        self.checks.append(key)

    def nonzero(self, key, value):
        assert canonical(value) != 0, (key, value)
        self.checks.append(key)


def symbolic_four(check):
    s, t = sp.symbols("s t")
    u = -s-t
    gram = sp.Matrix([[0, s, u, t], [s, 0, t, u], [u, t, 0, s], [t, u, s, 0]]) / 2
    p = {i: tuple(ONE if r == i-1 else ZERO for r in range(9)) for i in range(1, 5)}
    v = (*([ZERO] * 8), ONE)
    p_copy = {i: (ZERO,)*4 + p[i][:4] + (ZERO,) for i in p}
    full_gram = sp.diag(gram, -gram, 1)
    dot = lambda a, b: (sp.Matrix(1, 9, a) * full_gram * sp.Matrix(b))[0]
    order = tuple(p)
    pion = cayley(p, dot, order)
    check.raw("symbolic_four.cayley", pion)
    check.zero("symbolic_four.cayley_is_s_plus_t", pion-s-t)
    for trace, contact, exchange in (((1, 2), s/2, s/2+t), ((1, 3), s+t, 0)):
        tag = f"symbolic_four.trace{trace[0]}{trace[1]}"
        eps = {i: v if i in trace else p_copy[i] for i in p}
        total = amp_ym(p, eps, dot, order)
        cubic_only = amp_ym(p, eps, dot, order, quartic=False)
        check.raw(f"{tag}.ym", total)
        check.raw(f"{tag}.contact", total-cubic_only)
        check.raw(f"{tag}.exchange", cubic_only)
        check.zero(f"{tag}.ym_is_cayley", total-pion)
        check.zero(f"{tag}.contact_calibration", total-cubic_only-contact)
        check.zero(f"{tag}.exchange_calibration", cubic_only-exchange)


def sample(check, n, traces):
    k = momenta4(n)
    order = tuple(k)
    sample_tag = f"regular{n}"
    for i, p in k.items():
        check.zero(f"{sample_tag}.null{i}", dot4(p, p))
    for i, component in enumerate(add(*k.values())):
        check.zero(f"{sample_tag}.conservation{i}", component)
    channels = channel_table(k, dot4, order)
    check.raw(f"{sample_tag}.channel_count", len(channels))
    for channel, invariant in channels.items():
        check.nonzero(f"{sample_tag}.channel{channel}", invariant)

    pion = cayley(k, dot4, order)
    phase = (-1)**(n//2)
    check.raw(f"{sample_tag}.cayley", pion)
    check.nonzero(f"{sample_tag}.nonzero_cayley", pion)
    for a, b in traces:
        p, eps = dimensionally_reduce(k, (a, b))
        for i in order:
            check.zero(f"{sample_tag}.trace{a}{b}.transverse{i}", dot9(p[i], eps[i]))
        ym = amp_ym(p, eps, dot9, order)
        check.raw(f"{sample_tag}.trace{a}{b}.ym", ym)
        check.zero(f"{sample_tag}.trace{a}{b}.conversion", ym-phase*pion)
    a, b = traces[0]
    p, eps = dimensionally_reduce(k, (a, b))
    ward = amp_ym(p, {**eps, 3: p[3]}, dot9, order)
    check.raw(f"{sample_tag}.ward", ward)
    check.zero(f"{sample_tag}.ward", ward)
    scaled, scaled_eps = dimensionally_reduce({i: scale(2, q) for i, q in k.items()}, (a, b))
    check.zero(f"{sample_tag}.momentum_degree_two",
               amp_ym(scaled, scaled_eps, dot9, order)-4*phase*pion)
    if n in (4, 8):
        wrong_p, wrong_eps = dimensionally_reduce(k, (a, b), copy_phase=sp.I)
        wrong = amp_ym(wrong_p, wrong_eps, dot9, order)
        check.raw(f"{sample_tag}.missing_i_ym", wrong)
        check.zero(f"{sample_tag}.missing_i_control", wrong+phase*pion)
        check.nonzero(f"{sample_tag}.detect_missing_i", wrong-phase*pion)


def physical_cut(check):
    _, tau = field("tau", sp.QQ)
    k_path = momenta4(8, cut_parameter=tau)
    order = tuple(k_path)
    cut_word = (1, 2, 3)
    K_path = add(*(k_path[i] for i in cut_word))
    s_cut = dot4(K_path, K_path)
    check.raw("cut8.s123", s_cut)
    check.zero("cut8.simple_transverse_crossing", s_cut-tau)
    T = sp.Symbol("tau")

    def endpoint(value):
        numerator, denominator = canonical(value).as_numer_denom()
        d0 = denominator.subs(T, 0)
        assert d0 != 0, (numerator, denominator)
        return numerator.subs(T, 0) / d0

    for i, p in k_path.items():
        check.zero(f"cut8.path_null{i}", dot4(p, p))
    for i, component in enumerate(add(*k_path.values())):
        check.zero(f"cut8.path_conservation{i}", component)
    k = {i: tuple(endpoint(x) for x in vector) for i, vector in k_path.items()}
    channels = channel_table(k, dot4, order)
    zeros = [channel for channel, value in channels.items() if value == 0]
    assert zeros == [cut_word], zeros
    check.raw("cut8.other_channels_nonzero", len(channels)-1)
    check.checks.append("cut8.only_s123_vanishes")

    path_p, path_e = dimensionally_reduce(k_path, (1, 6))
    for i in order:
        check.zero(f"cut8.path_transverse{i}", dot9(path_p[i], path_e[i]))
    ym_res = endpoint(s_cut * amp_ym(path_p, path_e, dot9, order))
    pion_res = endpoint(s_cut * cayley(k_path, dot4, order))
    check.raw("cut8.ym_residue", ym_res)
    check.raw("cut8.cayley_residue", pion_res)
    check.nonzero("cut8.nonzero_ym_residue", ym_res)
    check.nonzero("cut8.nonzero_pion_residue", pion_res)

    K = tuple(endpoint(x) for x in K_path)
    left = {1: k[1], 2: k[2], 3: k[3], 0: scale(-1, K)}
    right = {i: k[i] for i in range(4, 9)} | {0: K}
    p_l, e_l = dimensionally_reduce(left, (0, 1))
    p_r, e_r = dimensionally_reduce(right, (0, 6))
    for i, side in enumerate((left, right), 1):
        for j, component in enumerate(add(*side.values())):
            check.zero(f"cut8.side{i}.conservation{j}", component)
        for channel, invariant in channel_table(side, dot4, tuple(side)).items():
            check.nonzero(f"cut8.side{i}.channel{channel}", invariant)
    jl = ym_numerator(p_l, e_l, dot9)(tuple(left)[:-1])
    jr = ym_numerator(p_r, e_r, dot9)(tuple(right)[:-1])
    ym_l, ym_r = dot9(e_l[0], jl), dot9(e_r[0], jr)
    pion_l, pion_r = cayley(left, dot4, tuple(left)), cayley(right, dot4, tuple(right))
    for suffix, value in (("ym_left", ym_l), ("ym_right", ym_r),
                          ("cayley_left", pion_l), ("cayley_right", pion_r),
                          ("ym_product", ym_l*ym_r), ("cayley_product", pion_l*pion_r)):
        check.raw(f"cut8.{suffix}", value)
    check.zero("cut8.positive_YM_sewing", ym_res-ym_l*ym_r)
    check.zero("cut8.negative_Cayley_sewing", pion_res+pion_l*pion_r)
    check.nonzero("cut8.reject_negative_YM_sewing", ym_res+ym_l*ym_r)
    check.nonzero("cut8.reject_positive_Cayley_sewing", pion_res-pion_l*pion_r)
    check.zero("cut8.left_conversion", ym_l-pion_l)
    check.zero("cut8.right_conversion", ym_r+pion_r)
    check.zero("cut8.full_conversion", ym_res-pion_res)

    for label, current, trace_value, polar, p_int in (
        ("left", jl, ym_l, e_l[0], p_l[0]), ("right", jr, ym_r, e_r[0], p_r[0])
    ):
        for i, value in enumerate(add(current, scale(-trace_value, polar))):
            check.zero(f"cut8.{label}.trace_direction{i}", value)
        check.zero(f"cut8.{label}.Ward", dot9(current, p_int))
    p_internal, q = p_r[0], p_r[4]
    check.nonzero("cut8.null_reference_not_collinear", dot9(p_internal, q))
    check.zero("cut8.null_reference", dot9(q, q))
    projector = dot9(jl, jr) - (
        dot9(jl, p_internal)*dot9(jr, q) + dot9(jl, q)*dot9(jr, p_internal)
    ) / dot9(p_internal, q)
    check.raw("cut8.vector_projector", projector)
    check.zero("cut8.projector_equals_residue", projector-ym_res)


def helicity_normalization(check, n):
    """Compare Ref07 (2.35) with (3.10) in the literal (A.3)-(A.4) metric."""
    if n == 3:
        left, right = [(1, 0), (0, 1), (-1, -1)], [(2, 1)] * 3
    else:
        left, right = spinors(n)
    tag = f"ref07.helicity{n}"
    order = tuple(range(1, n + 1))
    ref, ref_tilde = (1, 7), (1, 13)
    bracket = lambda a, b: a[0]*b[1] - a[1]*b[0]
    dot_ref07 = lambda a, b: 2*dot4(a, b)
    p, e = {}, {}
    for i, l, r in zip(order, left, right):
        p[i] = tuple(sp.Integer(x) for x in outer(l, r))
        e_plus = scale(ONE/bracket(ref, l), outer(ref, r))
        e_minus = scale(-ONE/bracket(r, ref_tilde), outer(l, ref_tilde))
        check.zero(f"{tag}.unit_pair{i}", 1 + dot_ref07(e_plus, e_minus))
        e[i] = e_minus if i in (1, 2) else e_plus
        check.zero(f"{tag}.transverse{i}", dot_ref07(p[i], e[i]))
    spinor_denominator = prod(bracket(left[j], left[(j+1) % n]) for j in range(n))
    check.nonzero(f"{tag}.angle_denominator", spinor_denominator)
    for labels, invariant in channel_table(p, dot_ref07, order).items():
        check.nonzero(f"{tag}.channel{labels}", invariant)

    parke_taylor = sp.Integer(bracket(left[0], left[1])**4) / spinor_denominator
    bg = amp_ym(p, e, dot_ref07, order)
    check.raw(f"{tag}.bg", bg)
    check.raw(f"{tag}.parke_taylor", parke_taylor)
    check.zero(f"{tag}.literal_ratio_two", bg-2*parke_taylor)
    ward_eps = {**e, 3: p[3]}
    ward = amp_ym(p, ward_eps, dot_ref07, order)
    check.raw(f"{tag}.ward", ward)
    check.zero(f"{tag}.ward", ward)
    if n == 4:
        cubic_ward = amp_ym(p, ward_eps, dot_ref07, order, quartic=False)
        check.raw(f"{tag}.cubic_only_ward", cubic_ward)
        check.nonzero(f"{tag}.reject_missing_quartic", cubic_ward)


def main():
    check = Verification()
    symbolic_four(check)
    sample(check, 4, ((1, 2), (1, 3)))
    sample(check, 6, ((1, 2), (1, 4), (3, 6)))
    sample(check, 8, ((1, 2), (1, 6), (3, 7)))
    physical_cut(check)
    for n in (3, 4, 5, 6, 8):
        helicity_normalization(check, n)
    print(json.dumps({"cas": f"SymPy {sp.__version__}, Python {platform.python_version()}",
                      "data": check.data, "checks": check.checks}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
