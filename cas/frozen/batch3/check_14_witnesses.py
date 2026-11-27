"""Explicit witnesses quoted in FROZEN-BATCH3.md, and two statements used by the Residues group.

  * W1: a table point of CutPoint at n = 6 with small integers, and the regular values there;
  * W2: an explicit generic four-dimensional configuration at N = 7 on the curve, with a common shift;
  * DistinctChannelsContract: channel polynomials of distinct channels are non-proportional linear forms
    in the independent table variables (n = 4..8, all pairs of channels);
  * every family of ampTerms lists each block once (n = 4..10).

Exact rational arithmetic, no random numbers.
"""
import itertools
import json
import sys
from fractions import Fraction as F

sys.path.insert(0, '.')
import b3_lib                                    # noqa: E402
from b3_lib import *                             # noqa: E402,F401

b3_lib.CAP = 3
ok = True
out = {}
TSER = b3_lib.Ser({1: F(1)})


def fsign(n):
    return (-1) ** (n // 2)


# ---- W1 -------------------------------------------------------------------------------------------
n, W, I, i, j = 6, [1, 2, 3, 4, 5, 6], [2, 3, 4], 3, 6
pairs = [(a, b) for a in range(1, n) for b in range(a + 1, n)]
km = table_momenta(n)


def channels_ok(s0):
    cay = Cayley(gram_fn(s0), km)
    w = W[:-1]
    for a in range(len(w)):
        for b in range(a + 2, len(w) + 1):
            X = w[a:b]
            if len(X) <= n - 2 and X != I and cay.prop(X) == 0:
                return False
    return all(v != 0 for v in s0.values())


free = [p for p in pairs if p not in ((3, 4), (4, 5))]
found = None
for vals in itertools.product((1, -1, 2, -2, 3), repeat=len(free)):
    s0 = dict(zip(free, map(F, vals)))
    s0[(3, 4)] = -(s0[(2, 3)] + s0[(2, 4)])                 # s_234 = 0
    s0[(4, 5)] = -sum(s0.values())                          # k_6 null
    if channels_ok(s0):
        kL, kR = dict(km), dict(km)
        KI = vsum(km[r] for r in I)
        kL[0], kR[0] = vscale(-1, KI), KI
        AL = projected_tree(gram_fn(s0), kL, i, 0, I + [0])[0]
        AR = projected_tree(gram_fn(s0), kR, 0, j, [1, 0, 5, 6])[0]
        if AL != 0 and AR != 0:
            found = s0
            break
s0 = found
s1 = {p: F(0) for p in pairs}
s1[(2, 3)], s1[(1, 5)] = F(1), F(-1)                        # a direction with total zero, s_234 -> t
ser = {p: s0[p] + TSER * s1[p] for p in pairs}
cs = Cayley(gram_fn(ser), km)
zY = cs.prop(I) * projected_tree(gram_fn(ser), km, i, j, W)[0]
zN = cs.prop(I) * cs.amplitude(W)
NL = Cayley(gram_fn(s0), kL).amplitude(I + [0])
NR = Cayley(gram_fn(s0), kR).amplitude([1, 0, 5, 6])
w1 = {'n': n, 'W': W, 'I': I, 'i': i, 'j': j,
      's0': {'s%d%d' % p: str(v) for p, v in s0.items()},
      's_I': str(Cayley(gram_fn(s0), km).prop(I)),
      'other_channels': {''.join(map(str, W[a:b])): str(Cayley(gram_fn(s0), km).prop(W[a:b]))
                         for a in range(5) for b in range(a + 2, 6) if b - a <= 4 and W[a:b] != I},
      'A_L': str(AL), 'A_R': str(AR), 'N_L': str(NL), 'N_R': str(NR),
      'value_ym': str(zY.coeff(0)), 'value_nlsm': str(zN.coeff(0)),
      'value_difference': str(zY.coeff(0) - fsign(n) * zN.coeff(0))}
good = (zY.val() is None or zY.val() >= 0) and zY.coeff(0) == AL * AR and zN.coeff(0) == -(NL * NR)
good &= (zY.coeff(0) - fsign(n) * zN.coeff(0) == 0) and AL == fsign(4) * NL and AR == fsign(4) * NR and AL * AR != 0
out['W1_cut_point'] = w1
ok &= good
print('W1:', w1['s0'], 'A_L', AL, 'A_R', AR, 'values', zY.coeff(0), zN.coeff(0), 'pass', good)


# ---- W2 -------------------------------------------------------------------------------------------
def B4(v, w):
    return v[0] * w[3] + v[3] * w[0] - v[1] * w[2] - v[2] * w[1]


def det(m):
    m = [row[:] for row in m]
    d = F(1)
    for c in range(len(m)):
        piv = next((r for r in range(c, len(m)) if m[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            d = -d
        d *= m[c][c]
        for r in range(c + 1, len(m)):
            f = m[r][c] / m[c][c]
            m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return d


N = 7
phi = 6
ts = [F(t) for t in range(1, 8)]
c = [F(x) for x in (1, -3, 3, -2, 3, -3, 1)]                # v1 + v2 + v3, fourth differences
p = [[c[x] * ts[x] ** e for e in range(4)] for x in range(N)]
v = [[F(x) for x in row] for row in ((1, -4, 6, -4, 1, 0, 0), (0, 1, -4, 6, -4, 1, 0), (0, 0, 1, -4, 6, -4, 1))]
base = all(B4(q, q) == 0 for q in p) and all(sum(q[e] for q in p) == 0 for e in range(4))
generic = all(det([p[x] for x in cc]) != 0 for cc in itertools.combinations(range(N), 4)) and \
    all(B4(p[x], p[y]) != 0 for x, y in itertools.combinations(range(N), 2))


def shift_ok(a):
    if any(x == 0 for x in a) or len(set(a)) < N:
        return False, 0, 0
    n_ord = n_half = 0
    for ell in range(N):
        z = 1 / a[ell]
        ps = [[(1 - a[x] * z) * y for y in p[x]] for x in range(N)]
        others = [x for x in range(N) if x != ell]
        for r in range(2, N - 2):
            for C in itertools.combinations(others, r):
                u = [sum(ps[x][e] for x in C) for e in range(4)]
                n_ord += 1
                if B4(u, u) == 0:
                    return False, n_ord, n_half
        if ell != phi:
            hard = [x for x in range(N) if x not in (ell, phi)]
            for r in range(1, N - 2):
                for Ib in itertools.combinations(hard, r):
                    u = [sum(ps[x][e] for x in Ib) + ps[phi][e] / 2 for e in range(4)]
                    n_half += 1
                    if B4(u, u) == 0:
                        return False, n_ord, n_half
    return True, n_ord, n_half


shift = None
for al, be, ga in itertools.product(range(1, 8), repeat=3):
    a = [(al * v[0][x] + be * v[1][x] + ga * v[2][x]) / c[x] for x in range(N)]
    good, n_ord, n_half = shift_ok(a)
    if good:
        shift = (al, be, ga, a, n_ord, n_half)
        break
al, be, ga, a, n_ord, n_half = shift
cons = all(sum(a[x] * p[x][e] for x in range(N)) == 0 for e in range(4))
out['W2_configuration'] = {'N': N, 't': [str(t) for t in ts], 'c': [str(x) for x in c],
                           'p': [[str(y) for y in q] for q in p],
                           'null_conserved': bool(base), 'generic': bool(generic),
                           'shift_combination': [al, be, ga], 'a': [str(x) for x in a],
                           'sum_a_p_zero': bool(cons), 'ordinary_conditions': n_ord,
                           'half_parent_conditions': n_half}
ok &= base and generic and cons and n_ord == 350 and n_half == 180
print('W2: c', [str(x) for x in c], 'a', [str(x) for x in a], 'combination', (al, be, ga))


# ---- distinct channels ----------------------------------------------------------------------------
def channel_form(n, S):
    """coefficients of s_S on the independent variables: pairs of 1..n-1 other than (1, 2)"""
    A = sorted(S) if n not in S else sorted(set(range(1, n + 1)) - set(S))
    edges = [(r, s) for r in range(1, n) for s in range(r + 1, n) if (r, s) != (1, 2)]
    form = {e: 0 for e in edges}
    for r, s in itertools.combinations(A, 2):
        if (r, s) == (1, 2):
            for e in edges:
                form[e] -= 1
        else:
            form[(r, s)] += 1
    return tuple(form[e] for e in edges)


def proportional(f, g):
    return all(f[x] * g[y] == f[y] * g[x] for x in range(len(f)) for y in range(x + 1, len(f)))


dc = []
for n in range(4, 9):
    chans = {}
    for r in range(2, n - 1):
        for S in itertools.combinations(range(1, n + 1), r):
            key = min(frozenset(S), frozenset(range(1, n + 1)) - frozenset(S), key=lambda x: (len(x), sorted(x)))
            chans.setdefault(key, channel_form(n, S))
            # the two members of a complementary pair give the same form
            ok &= (channel_form(n, S) == chans[key])
    forms = list(chans.values())
    nonzero = all(any(x != 0 for x in f) for f in forms)
    bad = sum(1 for f, g in itertools.combinations(forms, 2) if proportional(f, g))
    dc.append({'n': n, 'channels': len(forms), 'pairs': len(forms) * (len(forms) - 1) // 2,
               'all_nonzero': nonzero, 'proportional_pairs': bad})
    ok &= nonzero and bad == 0
out['distinct_channels'] = dc
# control: on four-dimensional kinematics the forms are no longer independent functions, which is why the
# statement is made before Gram relations are imposed; and a channel and its complement are proportional
out['distinct_channels_control'] = {'complement_same_form_n6': channel_form(6, (1, 2, 3)) == channel_form(6, (4, 5, 6))}
ok &= out['distinct_channels_control']['complement_same_form_n6']
print('distinct channels:', dc)

# ---- each block once ---------------------------------------------------------------------------------
sys.setrecursionlimit(10000)


def fam_terms(w):
    w = tuple(w)
    if len(w) == 1:
        return [()]
    res = []
    for pp in odd_splits(w):
        for combo in itertools.product(*[fam_terms(b) for b in pp]):
            res.append((w,) + tuple(X for cc in combo for X in cc))
    return res


nd = {}
for n in (4, 6, 8, 10):
    w = tuple(range(1, n))
    fams = [tuple(X for cc in combo for X in cc) for pp in odd_splits(w)
            for combo in itertools.product(*[fam_terms(b) for b in pp])]
    nd[n] = {'terms': len(fams), 'all_nodup': all(len(set(f)) == len(f) for f in fams)}
    ok &= nd[n]['all_nodup']
out['families_nodup'] = nd
print('families nodup:', nd)

# ---- the four-point base case (FourPointContract) -----------------------------------------------------
# projectedTree G k a c [a, b, c, d] = -2 k_b.k_d for every matrix G and all vectors: no hypothesis.
fp = []
for trial in range(8):
    d = 2 + trial % 3
    m = [[F((3 * a + 5 * b + 7 * trial + a * b * (trial + 1)) % 11 - 5) for b in range(d)] for a in range(d)]
    if trial % 2 == 0:
        m = [[m[min(a, b)][max(a, b)] for b in range(d)] for a in range(d)]
    g = lambda a, b, m=m: m[a][b]                # noqa: E731
    k = {r: {a: F((r * r + 3 * a + trial * (r + a)) % 13 - 6) for a in range(d)} for r in range(1, 9)}
    labels = [1 + trial % 4, 5, 7 - trial % 2, 8] if trial % 2 else [1, 2, 3, 4]
    a_, b_, c_, d_ = labels
    lhs = projected_tree(g, k, a_, c_, labels)[0]
    rhs = -2 * dot(g, k[b_], k[d_])
    fp.append({'labels': labels, 'symmetric': trial % 2 == 0, 'value': str(lhs), 'pass': lhs == rhs})
    ok &= (lhs == rhs)
# adjacent anchors give a different function: on a massless conserved point it is the same number,
# off such points it is not (here: generic vectors, labels 1 2 3 4, anchors 1 and 2)
m = [[F(1), F(2), F(0)], [F(2), F(-1), F(1)], [F(0), F(1), F(3)]]
g = lambda a, b: m[a][b]                          # noqa: E731
k = {r: {a: F((r * r + 3 * a) % 7 - 3) for a in range(3)} for r in range(1, 5)}
adj = projected_tree(g, k, 1, 2, [1, 2, 3, 4])[0]
opp = projected_tree(g, k, 1, 3, [1, 2, 3, 4])[0]
out['four_point'] = {'cases': fp, 'control_adjacent_anchors_generic_vectors': {'anchors_12': str(adj), 'anchors_13': str(opp)}}
ok &= (adj != opp and any(c['value'] != '0' for c in fp))
# the Cayley four-point tree is -(k_1 + k_3)^2; on the table kinematics both are -s_24 = s_12 + s_23
s4 = {(1, 2): F(3), (1, 3): F(-5), (2, 3): F(2)}
km4 = table_momenta(4)
y4 = projected_tree(gram_fn(s4), km4, 1, 3, [1, 2, 3, 4])[0]
a4 = Cayley(gram_fn(s4), km4).amplitude([1, 2, 3, 4])
out['four_point']['table'] = {'s12': '3', 's23': '2', 's13': '-5', 'projected': str(y4), 'cayley': str(a4)}
ok &= (y4 == a4 == s4[(1, 2)] + s4[(2, 3)])
print('four point:', [(c['labels'], c['value'], c['pass']) for c in fp], out['four_point']['table'])

json.dump({'pass': bool(ok), **out}, open('check_14_witnesses.json', 'w'), indent=1)
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
