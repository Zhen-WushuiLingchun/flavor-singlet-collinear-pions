"""Group 6: the soft shift on generic four-dimensional momenta (Appendix B).

Contracts: ShiftContract, DegreeCountContract, FiveRelationContract, RankAfterDeletionContract,
ChannelTestContract, HalfParentTestContract, CommonShiftContract, GenericExistsContract.

Momenta are vectors of Q^4 with the split form of NullShiftDomain,
    B(v, w) = v0 w3 + v3 w0 - v1 w2 - v2 w1          (B(v, v) = 2 det [[v0, v1], [v2, v3]]).
Two families of configurations: points of the curve t -> (1, t, t^2, t^3) with conserved weights,
and rank-one matrices lambda * lambdatilde with rational spinors.  The last label is the singlet.
Exact rational arithmetic; SymPy is used for the polynomial identities in z.
"""
import itertools
import json
import random
import sys
from fractions import Fraction as F

import sympy as sp

rng = random.Random(2026112704)
ok = True
out = {'sympy': sp.__version__}


def B(v, w):
    return v[0] * w[3] + v[3] * w[0] - v[1] * w[2] - v[2] * w[1]


def lin(coeffs, vecs):
    return [sum(c * v[a] for c, v in zip(coeffs, vecs)) for a in range(4)]


def nullspace(vecs):
    """basis of {c : sum_i c_i vecs_i = 0} over Q (vecs: list of 4-vectors)"""
    m = sp.Matrix([[sp.Rational(v[a].numerator, v[a].denominator) for v in vecs] for a in range(4)])
    return [[F(int(x.p), int(x.q)) for x in col] for col in m.nullspace()]


def rank(vecs):
    return sp.Matrix([[sp.Rational(v[a].numerator, v[a].denominator) for v in vecs] for a in range(4)]).rank()


def det4(vs):
    return sp.Matrix([[sp.Rational(v[a].numerator, v[a].denominator) for a in range(4)] for v in vs]).det()


def curve_configuration(N):
    """p_i = c_i (1, t_i, t_i^2, t_i^3) with distinct positive t_i and a conserved c without zeros"""
    while True:
        ts = rng.sample(range(1, 4 * N), N)
        pts = [[F(t) ** a for a in range(4)] for t in ts]
        ker = nullspace(pts)
        w = [F(rng.randint(-3, 3)) for _ in ker]
        c = [sum(wk * kv[i] for wk, kv in zip(w, ker)) for i in range(N)]
        if all(x != 0 for x in c):
            return [[c[i] * pts[i][a] for a in range(4)] for i in range(N)]


def spinor_configuration(N):
    """p_i = lambda_i lambdatilde_i^T, total zero: the last two lambdatilde are solved for"""
    while True:
        lam = [[F(rng.randint(-6, 6)), F(rng.randint(-6, 6))] for _ in range(N)]
        lt = [[F(rng.randint(-6, 6)), F(rng.randint(-6, 6))] for _ in range(N - 2)]
        d = lam[N - 2][0] * lam[N - 1][1] - lam[N - 2][1] * lam[N - 1][0]
        if d == 0:
            continue
        for comp in range(2):
            r0 = -sum(lam[i][0] * lt[i][comp] for i in range(N - 2))
            r1 = -sum(lam[i][1] * lt[i][comp] for i in range(N - 2))
            x = (r0 * lam[N - 1][1] - r1 * lam[N - 1][0]) / d
            y = (lam[N - 2][0] * r1 - lam[N - 2][1] * r0) / d
            if comp == 0:
                lt.append([x, None])
                lt.append([y, None])
            else:
                lt[N - 2][1], lt[N - 1][1] = x, y
        p = [[lam[i][0] * lt[i][0], lam[i][0] * lt[i][1], lam[i][1] * lt[i][0], lam[i][1] * lt[i][1]]
             for i in range(N)]
        if is_generic(p):
            return p


def is_generic(p):
    N = len(p)
    four = all(det4([p[i] for i in c]) != 0 for c in itertools.combinations(range(N), 4))
    pair = all(B(p[i], p[j]) != 0 for i, j in itertools.combinations(range(N), 2))
    return four and pair


def base_checks(p):
    N = len(p)
    return (all(B(v, v) == 0 for v in p) and all(sum(v[a] for v in p) == 0 for a in range(4))
            and all(any(x != 0 for x in v) for v in p))


def random_shift(p):
    ker = nullspace(p)
    N = len(p)
    w = [F(rng.randint(-6, 6)) for _ in ker]
    return [sum(wk * kv[i] for wk, kv in zip(w, ker)) for i in range(N)], len(ker)


def shifted(p, a, z):
    return [[(1 - a[i] * z) * x for x in p[i]] for i in range(len(p))]


def channel(p, C):
    v = [sum(p[i][a] for i in C) for a in range(4)]
    return B(v, v)


def half_channel(p, I, phi):
    v = [sum(p[i][a] for i in I) + p[phi][a] / 2 for a in range(4)]
    return B(v, v)


def common_shift_report(p, a):
    """all conditions of CommonShiftContract for the shift a; returns (pass, counts)"""
    N = len(p)
    phi = N - 1
    good = all(x != 0 for x in a) and len(set(a)) == N
    good &= all(sum(a[i] * p[i][c] for i in range(N)) == 0 for c in range(4))
    n_ord = n_half = 0
    bad = []
    for ell in range(N):
        z = 1 / a[ell]
        ps = shifted(p, a, z)
        others = [i for i in range(N) if i != ell]
        for r in range(2, N - 2):
            for C in itertools.combinations(others, r):
                n_ord += 1
                if channel(ps, C) == 0:
                    bad.append(('ordinary', ell, C))
        if ell != phi:
            hard = [i for i in range(N) if i not in (ell, phi)]
            for r in range(1, N - 2):
                for I in itertools.combinations(hard, r):
                    n_half += 1
                    if half_channel(ps, I, phi) == 0:
                        bad.append(('half', ell, I))
    return good and not bad, {'ordinary_conditions': n_ord, 'half_parent_conditions': n_half, 'violations': len(bad)}


z = sp.Symbol('z')


def R(x):
    return sp.Rational(x.numerator, x.denominator)


configs = []
for N, kind in ((7, 'curve'), (8, 'curve'), (9, 'curve'), (7, 'spinor'), (8, 'spinor'), (9, 'spinor')):
    p = curve_configuration(N) if kind == 'curve' else spinor_configuration(N)
    rec = {'N': N, 'kind': kind}
    good = base_checks(p) and is_generic(p)
    rec['null_conserved_generic'] = bool(good)
    phi = N - 1

    # rank four after deleting any two columns
    rk = all(rank([p[i] for i in range(N) if i not in pr]) == 4 for pr in itertools.combinations(range(N), 2))
    rec['rank_after_deleting_two'] = bool(rk)
    good &= rk

    # five momenta: one relation, every coefficient nonzero
    five_ok = True
    n5 = 0
    for c5 in itertools.combinations(range(N), 5):
        ker = nullspace([p[i] for i in c5])
        n5 += 1
        five_ok &= (len(ker) == 1 and all(x != 0 for x in ker[0]))
    rec['five_relations'] = {'subsets': n5, 'pass': bool(five_ok)}
    good &= five_ok

    # a common shift
    tries = 0
    while True:
        tries += 1
        a, kdim = random_shift(p)
        if all(x != 0 for x in a) and len(set(a)) == N:
            passed, cnt = common_shift_report(p, a)
            if passed:
                break
        if tries > 50:
            passed, cnt = False, {}
            break
    rec['common_shift'] = {'kernel_dimension': kdim, 'tries': tries, **cnt, 'pass': bool(passed)}
    good &= passed and kdim == N - 4

    # ShiftContract: polynomial identities in z
    az = [R(x) for x in a]
    pz = [[(1 - az[i] * z) * R(x) for x in p[i]] for i in range(N)]
    sh = all(sp.expand(sum(pz[i][c] for i in range(N))) == 0 for c in range(4))
    sh &= all(sp.expand(B(pz[i], pz[i])) == 0 for i in range(N))
    sh &= all(sp.expand(B(pz[i], pz[j]) - (1 - az[i] * z) * (1 - az[j] * z) * R(B(p[i], p[j]))) == 0
              for i, j in itertools.combinations(range(N), 2))
    # the singleton half-parent divisor (k_i(z) + P(z)/2)^2 = (1 - a_i z)(1 - a_phi z) k_i.P
    for i in range(N - 1):
        v = [pz[i][c] + pz[phi][c] / 2 for c in range(4)]
        sh &= sp.expand(B(v, v) - (1 - az[i] * z) * (1 - az[phi] * z) * R(B(p[i], p[phi]))) == 0
    # soft points: leg x vanishes at z = 1/a_x and nowhere else among the soft points
    sh &= all(all(sp.simplify(c.subs(z, 1 / az[x])) == 0 for c in pz[x]) for x in range(N))
    sh &= all((1 - az[y] / az[x]) != 0 for x in range(N) for y in range(N) if x != y)
    # forced zeros: s_{x l}(z) = (1 - a_x/a_l) s_{x l} (1 - a_l z) + O((1 - a_l z)^2), coefficient nonzero
    forced = True
    for ell in range(N):
        for x in range(N):
            if x != ell:
                s = sp.expand(B(pz[x], pz[ell]))
                u = sp.Symbol('u')                      # u = 1 - a_l z
                su = sp.expand(s.subs(z, (1 - u) / az[ell]))
                lead = su.coeff(u, 1)
                forced &= (su.coeff(u, 0) == 0 and lead == (1 - az[x] / az[ell]) * R(B(p[x], p[ell])) and lead != 0)
    rec['shift_identities'] = bool(sh)
    rec['forced_zero_coefficients'] = bool(forced)
    good &= sh and forced

    # at the soft point of the singlet a half-parent channel is the ordinary channel of its hard block
    zs = 1 / a[phi]
    ps = shifted(p, a, zs)
    red = all(half_channel(ps, I, phi) == channel(ps, I)
              for r in range(1, N - 1) for I in itertools.combinations(range(N - 1), r))
    rec['singlet_soft_reduction'] = bool(red)
    good &= red

    # the five-leg tests (B.1), exhaustively over (l, C) with one choice of legs, and over all choices for N = 7
    n_test = 0
    test_ok = True
    for ell in range(N):
        others = [i for i in range(N) if i != ell]
        for r in range(2, N - 3):
            for C in itertools.combinations(others, r):
                rest = [i for i in others if i not in C]
                if len(rest) < 3:
                    continue
                choices = list(itertools.product(itertools.combinations(C, 2), itertools.combinations(rest, 3)))
                if N > 7:
                    choices = [rng.choice(choices)]
                for (i, j), (k3, l3, m3) in choices:
                    legs = [i, j, k3, l3, m3]
                    ker = nullspace([p[x] for x in legs])
                    b = [F(0)] * N
                    for x, c in zip(legs, ker[0]):
                        b[x] = c
                    v = lin([b[x] for x in C], [p[x] for x in C])
                    val = B(v, v)
                    n_test += 1
                    test_ok &= (b[ell] == 0 and all(sum(b[x] * p[x][c] for x in range(N)) == 0 for c in range(4))
                                and val == 2 * b[i] * b[j] * B(p[i], p[j]) and val != 0)
                    # the same point as a shift: a = a_l - b lies in the conservation kernel, and the
                    # channel at the soft point of l is val / a_l^2
                    if n_test % 97 == 0:
                        al = F(rng.randint(1, 7))
                        aa = [al - b[x] for x in range(N)]
                        pss = shifted(p, aa, 1 / al)
                        test_ok &= all(sum(aa[x] * p[x][c] for x in range(N)) == 0 for c in range(4))
                        test_ok &= (channel(pss, C) == val / al ** 2)
    rec['channel_tests'] = {'count': n_test, 'pass': bool(test_ok)}
    good &= test_ok

    # half-parent tests: one hard leg i in I, the singlet, three hard legs outside I and l
    n_half = 0
    half_ok = True
    for ell in range(N - 1):
        hard = [i for i in range(N - 1) if i != ell]
        for r in range(1, len(hard) - 2):
            for I in itertools.combinations(hard, r):
                rest = [i for i in hard if i not in I]
                i = rng.choice(I)
                k3, l3, m3 = rng.sample(rest, 3)
                legs = [i, phi, k3, l3, m3]
                ker = nullspace([p[x] for x in legs])
                b = [F(0)] * N
                for x, c in zip(legs, ker[0]):
                    b[x] = c
                v = [sum(b[x] * p[x][c] for x in I) + b[phi] * p[phi][c] / 2 for c in range(4)]
                val = B(v, v)
                n_half += 1
                half_ok &= (b[ell] == 0 and val == b[i] * b[phi] * B(p[i], p[phi]) and val != 0)
    rec['half_parent_tests'] = {'count': n_half, 'pass': bool(half_ok)}
    good &= half_ok
    # every half-parent partition of the N - 2 surviving hard legs has a side with three legs iff N >= 7
    rec['pass'] = bool(good)
    configs.append(rec)
    ok &= good
    print(N, kind, 'pass' if good else 'FAIL', rec['common_shift'], rec['channel_tests'], rec['half_parent_tests'])
out['configurations'] = configs

# ---- degree count ---------------------------------------------------------------------------------
deg = []
for N in (7, 8, 9):
    a = [sp.Rational(rng.randint(1, 30), rng.randint(1, 7)) for _ in range(N)]
    while len(set(a)) < N:
        a = [sp.Rational(rng.randint(1, 30), rng.randint(1, 7)) for _ in range(N)]
    FN = sp.expand((1 - a[-1] * z) ** 3 * sp.prod([1 - a[i] * z for i in range(N - 1)]))
    deg.append({'N': N, 'deg_F': int(sp.degree(FN, z)), 'exceeds_8': bool(sp.degree(FN, z) > 8)})
    ok &= (sp.degree(FN, z) == N + 2 and N + 2 > 8)
out['degree_count'] = deg
# controls: a double zero of the singlet at seven points gives degree 8; six points with a cubic zero give 8
a = [sp.Rational(i + 2, 3) for i in range(7)]
F7_double = sp.expand((1 - a[-1] * z) ** 2 * sp.prod([1 - a[i] * z for i in range(6)]))
F6 = sp.expand((1 - a[5] * z) ** 3 * sp.prod([1 - a[i] * z for i in range(5)]))
out['degree_controls'] = {'seven_points_double_zero_degree': int(sp.degree(F7_double, z)),
                          'six_points_cubic_zero_degree': int(sp.degree(F6, z))}
ok &= (sp.degree(F7_double, z) == 8 and sp.degree(F6, z) == 8)
# a nonzero polynomial of degree 8 with eight prescribed simple zeros exists; with nine it does not
r = [sp.Rational(1, i + 2) for i in range(9)]
V = sp.Matrix([[ri ** e for e in range(9)] for ri in r])        # 9 conditions on 9 coefficients
out['degree_controls']['vandermonde_rank_9_roots'] = int(V.rank())
out['degree_controls']['vandermonde_rank_8_roots'] = int(V[:8, :].rank())
ok &= (V.rank() == 9 and V[:8, :].rank() == 8)
print('degree count:', deg, out['degree_controls'])

# ---- existence at small N -------------------------------------------------------------------------
ex = []
for N in (5, 6, 7, 10):
    p = curve_configuration(N)
    ex.append({'N': N, 'generic': bool(base_checks(p) and is_generic(p))})
    ok &= ex[-1]['generic']
out['generic_exists'] = ex

# ---- controls on the genericity conditions -------------------------------------------------------
ctl = {}
# (1) an orthogonal pair: the channel {i, j} vanishes identically along every shift
N = 7
while True:
    p = spinor_configuration(N)
    break
lam_shared = None
# rebuild a configuration with p_0 . p_1 = 0: equal lambda for legs 0 and 1
while True:
    lam = [[F(rng.randint(-6, 6)), F(rng.randint(-6, 6))] for _ in range(N)]
    lam[1] = lam[0][:]
    lt = [[F(rng.randint(-6, 6)), F(rng.randint(-6, 6))] for _ in range(N - 2)]
    d = lam[N - 2][0] * lam[N - 1][1] - lam[N - 2][1] * lam[N - 1][0]
    if d == 0:
        continue
    cols = []
    for comp in range(2):
        r0 = -sum(lam[i][0] * lt[i][comp] for i in range(N - 2))
        r1 = -sum(lam[i][1] * lt[i][comp] for i in range(N - 2))
        cols.append(((r0 * lam[N - 1][1] - r1 * lam[N - 1][0]) / d, (lam[N - 2][0] * r1 - lam[N - 2][1] * r0) / d))
    lt.append([cols[0][0], cols[1][0]])
    lt.append([cols[0][1], cols[1][1]])
    p = [[lam[i][0] * lt[i][0], lam[i][0] * lt[i][1], lam[i][1] * lt[i][0], lam[i][1] * lt[i][1]] for i in range(N)]
    if base_checks(p) and B(p[0], p[1]) == 0:
        break
a, _ = random_shift(p)
while not (all(x != 0 for x in a) and len(set(a)) == N):
    a, _ = random_shift(p)
vals = [channel(shifted(p, a, 1 / a[ell]), (0, 1)) for ell in range(2, N)]
ctl['orthogonal_pair'] = {'p0.p1': str(B(p[0], p[1])), 'channel_01_at_soft_points': [str(v) for v in vals]}
ok &= all(v == 0 for v in vals)

# (2) four dependent momenta at N = 6: every conserved shift has a_4 = a_5
while True:
    q = spinor_configuration(7)[:3]
    s01, s02, s12 = B(q[0], q[1]), B(q[0], q[2]), B(q[1], q[2])
    al, be = F(rng.randint(1, 4)), F(rng.randint(1, 4))
    if al * s02 + be * s12 == 0:
        continue
    ga = -al * be * s01 / (al * s02 + be * s12)
    p3 = lin([al, be, ga], q)
    K = [sum(v[c] for v in q + [p3]) for c in range(4)]
    nvec = spinor_configuration(7)[0]
    if B(K, nvec) == 0 or B(K, K) == 0:
        continue
    tau = -B(K, K) / (2 * B(K, nvec))
    p4 = [tau * x for x in nvec]
    p5 = [-K[c] - p4[c] for c in range(4)]
    p = q + [p3, p4, p5]
    if base_checks(p) and all(B(p[i], p[j]) != 0 for i, j in itertools.combinations(range(6), 2)):
        break
ker = nullspace(p)
ctl['dependent_four_N6'] = {'rank_of_first_four': int(rank(p[:4])),
                            'rank_after_deleting_last_two': int(rank(p[:4])),
                            'kernel_dimension': len(ker),
                            'a4_equals_a5_on_kernel': all(kv[4] == kv[5] for kv in ker),
                            'pairings_nonzero': True}
ok &= (rank(p[:4]) == 3 and all(kv[4] == kv[5] for kv in ker))

# (3) a five-set containing four dependent momenta: the relation has a zero coefficient
p7 = p[:4] + [spinor_configuration(7)[1]]
ker = nullspace(p7)
ctl['five_relation_with_dependent_four'] = {'kernel_dimension': len(ker),
                                            'coefficients': [str(x) for x in ker[0]]}
ok &= (len(ker) == 1 and ker[0][4] == 0)

# (4) six points: the half-parent partition (2, 2) of the four surviving hard legs has no side with three
#     legs, so the paper's test is not available; this is where N >= 7 enters
ctl['half_parent_partitions'] = {str(N): sorted({(r, N - 2 - r) for r in range(1, N - 2)})
                                 for N in (6, 7)}
ctl['half_parent_all_have_three_side'] = {str(N): all(max(r, N - 2 - r) >= 3 for r in range(1, N - 2))
                                          for N in (6, 7, 8)}
ok &= (ctl['half_parent_all_have_three_side'] == {'6': False, '7': True, '8': True})
# observation, not a pass criterion: at six points a common shift is still found on a generic configuration
p6 = curve_configuration(6)
found6 = None
for attempt in range(20):
    a6, _ = random_shift(p6)
    if all(x != 0 for x in a6) and len(set(a6)) == 6:
        passed6, cnt6 = common_shift_report(p6, a6)
        if passed6:
            found6 = {'tries': attempt + 1, **cnt6}
            break
ctl['observation_six_points_common_shift'] = found6
out['controls'] = ctl
print('controls:', json.dumps(ctl)[:600])

json.dump({'pass': bool(ok), **out}, open('check_13_soft_shift.json', 'w'), indent=1)
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
