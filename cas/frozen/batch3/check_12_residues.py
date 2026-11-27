"""Group 5: AnchorCurrentContract, YMResidueContract, NLSMResidueContract, ResidueCancelContract.

The functions rawYM and genericPions live on the table kinematics (PionProjection.gram, q).  A point
of the divisor s_I = 0 is a table s0; the regular value of  s_I * (function)  at s0 is computed as the
constant term of the Laurent series along a line  s0 + t s1  (exact rational coefficients) and is
cross-checked by exact evaluation at t = 10^-9.  The right-hand sides are the lower-point trees at s0.

Two kinds of points are used:
  * table points: sigma = axes 1..n-1, G = s0/2 off the diagonal, momenta = basis vectors;
  * vector points: explicit null conserved vectors in the diagonal metric diag(1,-1,...,1,-1).

Usage: python -I -X utf8 check_12_residues.py [full]     ("full" adds all blocks at n = 8)
"""
import itertools
import json
import random
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, '.')
import b3_lib                                    # noqa: E402
from b3_lib import *                             # noqa: E402,F401

b3_lib.CAP = 3
FULL = len(sys.argv) > 1 and sys.argv[1] == 'full'
rng = random.Random(2026112703)
ok = True
out = {'mode': 'full' if FULL else 'default'}
t_start = time.time()


def fsign(n):
    return (-1) ** (n // 2)


# ---- (a) at regular points: the tie between this library and the batch-1 statement ----------
reg = []
for n in (4, 6, 8):
    s = random_table(n, rng)
    W = list(range(1, n + 1))
    y, _ = projected_tree(gram_fn(s), table_momenta(n), 1, 3, W)
    a = Cayley(gram_fn(s), table_momenta(n)).amplitude(W)
    reg.append({'n': n, 'Y': str(y), 'A': str(a), 'pass': y == fsign(n) * a})
    ok &= (y == fsign(n) * a and a != 0)
out['regular_identity'] = reg
print('(a) at regular points:', [(r['n'], r['pass']) for r in reg])

# the projected tree does not depend on the pair (a corollary of (a); the paper quotes CHY for it)
s = random_table(6, rng)
vals = {projected_tree(gram_fn(s), table_momenta(6), i, j, list(range(1, 7)))[0]
        for i, j in itertools.combinations(range(1, 7), 2)}
out['trace_pair_independence_n6'] = {'pairs': 15, 'distinct_values': len(vals)}
ok &= (len(vals) == 1)

# ---- anchor currents ---------------------------------------------------------------------------
anc = []
for trial in range(24):
    d = rng.randint(2, 4)
    m = [[F(rng.randint(-5, 5)) for _ in range(d)] for _ in range(d)]
    if trial % 2 == 0:
        m = [[m[min(a, b)][max(a, b)] for b in range(d)] for a in range(d)]
    g = lambda a, b, m=m: m[a][b]                # noqa: E731
    L = 1 + trial % 6
    I = rng.sample(range(1, 9), L)
    i = rng.choice(I)
    j = rng.choice([r for r in range(1, 10) if r not in I])
    k = {r: {a: F(rng.randint(-6, 6)) for a in range(d)} for r in range(1, 10)}
    _, ym = projected_tree(g, k, i, j, I + [j])
    num = ym.numer(I)
    cur = ym.current(I)
    c = dot(ym.G, num, ANCHOR)
    good = all(v == 0 for key, v in num.items() if key != ('v',)) and num.get(('v',), 0) == c
    good &= all(v == 0 for key, v in cur.items() if key != ('v',))
    if L % 2 == 0:
        good &= (c == 0)
    anc.append({'len': L, 'coefficient': str(c), 'pass': good})
    ok &= good
out['anchor_current'] = anc
ok &= any(a['coefficient'] != '0' for a in anc)
# control: two anchors inside the block
I = [1, 2, 3]
g = lambda a, b: (F(1) if a == b else F(0)) * (1 if a % 2 == 0 else -1)   # noqa: E731
k = {r: {a: F(rng.randint(-6, 6)) for a in range(4)} for r in range(0, 6)}
_, ym = projected_tree(g, k, 1, 3, I + [4])
num = ym.numer(I)
out['anchor_current_control_two_anchors'] = {
    'non_anchor_components': sum(1 for key, v in num.items() if key != ('v',) and v != 0)}
ok &= any(v != 0 for key, v in num.items() if key != ('v',))
print('anchor currents: %d blocks; control with two anchors has %d other components'
      % (len(anc), out['anchor_current_control_two_anchors']['non_anchor_components']))


# ---- points of the divisor ---------------------------------------------------------------------
def pairs_of(n):
    return [(a, b) for a in range(1, n) for b in range(a + 1, n)]


def block_pairs(n, I):
    A = sorted(I) if n not in I else sorted(set(range(1, n + 1)) - set(I))
    return [(a, b) for a in A for b in A if a < b]


def other_channels_ok(n, s0, W, I):
    cay = Cayley(gram_fn(s0), table_momenta(n))
    w = W[:-1]
    for a in range(len(w)):
        for b in range(a + 2, len(w) + 1):
            X = w[a:b]
            if len(X) <= n - 2 and X != I and cay.prop(X) == 0:
                return False
    return True


def table_point(n, W, I):
    """a table with k_n null, s_I = 0, every other pair invariant and every other channel nonzero"""
    P = pairs_of(n)
    A = block_pairs(n, I)
    e1 = A[0]
    e2 = next(p for p in P if p not in A)
    while True:
        s = {pq: F(rng.randint(-9, 9)) for pq in P}
        s[e1] -= sum(s[p] for p in A)
        s[e2] -= sum(s.values())
        if all(v != 0 for pq, v in s.items() if A != [pq]) and other_channels_ok(n, s, W, I):
            return s


def direction(n):
    P = pairs_of(n)
    while True:
        s1 = {pq: F(rng.randint(-5, 5)) for pq in P}
        s1[P[-1]] -= sum(s1.values())
        return s1


def line(s0, s1, t):
    return {pq: s0[pq] + t * s1[pq] for pq in s0}


TSER = b3_lib.Ser({1: F(1)})


def lower_momenta(k, I):
    KI = vsum(k[r] for r in I)
    kL, kR = dict(k), dict(k)
    kL[0] = vscale(-1, KI)
    kR[0] = KI
    return kL, kR


def residue_case(n, W, I, i, j, s0, gpoint=None, kpoint=None, tag='table'):
    """returns a record; gpoint/kpoint give the point as (metric, vectors), default the table point"""
    pos = W.index(I[0])
    pre, post = W[:pos], W[pos + len(I):]
    assert W[pos:pos + len(I)] == I and post
    km = table_momenta(n)
    for attempt in range(5):
        s1 = direction(n)
        ser = line(s0, s1, TSER)
        cs = Cayley(gram_fn(ser), km)
        sI = cs.prop(I)
        if sI.c:
            break
    yv, _ = projected_tree(gram_fn(ser), km, i, j, W)
    zY = sI * yv
    zN = sI * cs.amplitude(W)
    regY = (not zY.c) or zY.val() >= 0
    regN = (not zN.c) or zN.val() >= 0
    vY, vN = zY.coeff(0), zN.coeff(0)
    # the lower-point trees at the point
    if gpoint is None:
        gpoint, kpoint = gram_fn(s0), km
    kL, kR = lower_momenta(kpoint, I)
    AL, _ = projected_tree(gpoint, kL, i, 0, I + [0])
    AR, _ = projected_tree(gpoint, kR, 0, j, pre + [0] + post)
    NL = Cayley(gpoint, kL).amplitude(I + [0])
    NR = Cayley(gpoint, kR).amplitude(pre + [0] + post)
    rec = {'tag': tag, 'n': n, 'W': W, 'I': I, 'i': i, 'j': j,
           'regular': bool(regY and regN),
           'ym_value': str(vY), 'ym_product': str(AL * AR),
           'nlsm_value': str(vN), 'nlsm_minus_product': str(-(NL * NR)),
           'difference_value': str(vY - fsign(n) * vN)}
    good = regY and regN and vY == AL * AR and vN == -(NL * NR) and vY - fsign(n) * vN == 0
    if len(I) % 2 == 1:
        nL, nR = len(I) + 1, n - len(I) + 1
        low = (AL == fsign(nL) * NL) and (AR == fsign(nR) * NR)
        rec['lower_identities'] = bool(low)
        good &= low
    else:
        good &= (AL == 0 and AR == 0 and NL == 0 and NR == 0 and vY == 0 and vN == 0)
    rec['pass'] = bool(good)
    rec['_series'] = (s0, s1, zY, zN)
    return rec


def exact_crosscheck(n, W, I, i, j, rec):
    """exact evaluation of s_I * rawYM and s_I * genericPions at t = 10^-9 on the same line"""
    s0, s1, zY, zN = rec['_series']
    eps = F(1, 10 ** 9)
    st = line(s0, s1, eps)
    km = table_momenta(n)
    c = Cayley(gram_fn(st), km)
    sI = c.prop(I)
    y = sI * projected_tree(gram_fn(st), km, i, j, W)[0]
    a = sI * c.amplitude(W)
    dy = (y - zY.coeff(0)) / eps - zY.coeff(1)
    da = (a - zN.coeff(0)) / eps - zN.coeff(1)
    scale = 1 + abs(zY.coeff(1)) + abs(zN.coeff(1)) + abs(zY.coeff(0)) + abs(zN.coeff(0))
    return float(abs(dy) / scale), float(abs(da) / scale)


cases = []
# n = 6: two orders, all blocks, two choices of the pair
for W in ([1, 2, 3, 4, 5, 6], [3, 1, 6, 2, 5, 4]):
    n = 6
    w = W[:-1]
    for a in range(len(w)):
        for b in range(a + 2, len(w) + 1):
            I = w[a:b]
            if len(I) > n - 2:
                continue
            for rep in range(2):
                i = rng.choice(I)
                j = rng.choice([r for r in W if r not in I])
                s0 = table_point(n, W, I)
                rec = residue_case(n, W, I, i, j, s0)
                if rep == 0 and len(I) == 3:
                    rec['crosscheck_t=1e-9'] = exact_crosscheck(n, W, I, i, j, rec)
                    ok &= max(rec['crosscheck_t=1e-9']) < 1e-4
                cases.append(rec)
                ok &= rec['pass']
print('n = 6: %d cases, all pass: %s   (%.1f s)' % (len(cases), all(c['pass'] for c in cases), time.time() - t_start))

# n = 8
n = 8
W = list(range(1, 9))
blocks8 = [[1, 2, 3], [3, 4, 5], [5, 6, 7], [2, 3, 4, 5, 6], [1, 2, 3, 4, 5], [4, 5], [2, 3, 4, 5], [1, 2, 3, 4, 5, 6]]
if FULL:
    blocks8 = [W[a:b] for a in range(7) for b in range(a + 2, 8) if b - a <= 6]
n8 = 0
for I in blocks8:
    i = rng.choice(I)
    j = rng.choice([r for r in W if r not in I])
    s0 = table_point(n, W, I)
    rec = residue_case(n, W, I, i, j, s0)
    cases.append(rec)
    ok &= rec['pass']
    n8 += 1
print('n = 8: %d cases, all pass: %s   (%.1f s)' % (n8, all(c['pass'] for c in cases[-n8:]), time.time() - t_start))

if FULL:
    n = 10
    W = list(range(1, 11))
    n10 = 0
    for I in ([1, 2, 3], [4, 5, 6, 7, 8], [2, 3, 4, 5, 6, 7, 8], [3, 4, 5, 6], [7, 8, 9]):
        i = rng.choice(I)
        j = rng.choice([r for r in W if r not in I])
        s0 = table_point(n, W, I)
        rec = residue_case(n, W, I, i, j, s0)
        cases.append(rec)
        ok &= rec['pass']
        n10 += 1
    print('n = 10: %d cases, all pass: %s   (%.1f s)' % (n10, all(c['pass'] for c in cases[-n10:]), time.time() - t_start))


# ---- vector points in a diagonal metric -------------------------------------------------------
def solve(M, rhs):
    """solve the square system M y = rhs over the rationals; None if singular"""
    m = len(M)
    A = [row[:] + [r] for row, r in zip(M, rhs)]
    for c in range(m):
        piv = next((r for r in range(c, m) if A[r][c] != 0), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        A[c] = [v / A[c][c] for v in A[c]]
        for r in range(m):
            if r != c and A[r][c] != 0:
                A[r] = [v - A[r][c] * w for v, w in zip(A[r], A[c])]
    return [A[r][m] for r in range(m)]


def vector_point(n, a, b, planes):
    """null conserved vectors with s_I = 0 for I = labels a+1..b, in coordinates (x, y), norm = sum x y"""
    while True:
        xs, ys = {}, {}

        def tot(labels):
            return ([sum(xs[r][c] for r in labels) for c in range(planes)],
                    [sum(ys[r][c] for r in labels) for c in range(planes)])
        fail = False
        for r in range(1, n):
            x = [F(rng.choice([v for v in range(-5, 6) if v != 0])) for _ in range(planes)]
            rows, rhs = [x[:]], [F(0)]
            for lab in ([list(range(a + 1, r))] if r == b and r > a + 1 else []) + \
                       ([list(range(1, r))] if r == n - 1 else []):
                X, Y = tot(lab)
                rows.append(X)
                rhs.append(-sum(u * v for u, v in zip(X, Y)) - sum(u * v for u, v in zip(x, Y)))
            m = len(rows)
            free = [F(rng.randint(-5, 5)) for _ in range(planes - m)]
            M = [row[:m] for row in rows]
            rr = [rh - sum(row[m + c] * free[c] for c in range(planes - m)) for row, rh in zip(rows, rhs)]
            sol = solve(M, rr)
            if sol is None:
                fail = True
                break
            xs[r], ys[r] = x, sol + free
        if fail:
            continue
        X, Y = tot(range(1, n))
        xs[n], ys[n] = [-v for v in X], [-v for v in Y]
        diag = []
        for _ in range(planes):
            diag += [F(1), F(-1)]
        k = {}
        for r in range(1, n + 1):
            vec = {}
            for c in range(planes):
                vec[2 * c] = (xs[r][c] + ys[r][c]) / 2
                vec[2 * c + 1] = (ys[r][c] - xs[r][c]) / 2
            k[r] = vec
        g = lambda p, q, diag=diag: (diag[p] if p == q else None)   # noqa: E731
        s0 = {(p, q): 2 * dot(g, k[p], k[q]) for p in range(1, n) for q in range(p + 1, n)}
        I = list(range(a + 1, b + 1))
        W = list(range(1, n + 1))
        nullok = all(dot(g, k[r], k[r]) == 0 for r in range(1, n + 1))
        A = block_pairs(n, I)
        if nullok and all(v != 0 for pq, v in s0.items() if A != [pq]) and Cayley(g, k).prop(I) == 0 \
                and other_channels_ok(n, s0, W, I):
            return g, k, s0


vec_cases = []
for (n, a, b, planes) in ((6, 0, 3, 3), (6, 1, 4, 3), (6, 2, 5, 3), (6, 1, 3, 3), (6, 0, 4, 4), (8, 2, 5, 4)):
    g, k, s0 = vector_point(n, a, b, planes)
    W = list(range(1, n + 1))
    I = list(range(a + 1, b + 1))
    i = rng.choice(I)
    j = rng.choice([r for r in W if r not in I])
    rec = residue_case(n, W, I, i, j, s0, gpoint=g, kpoint=k, tag='vectors, diagonal metric, dim %d' % (2 * planes))
    # the hypotheses of (a) at the two lower points: every cyclic channel is nonzero
    kL, kR = lower_momenta(k, I)
    pos = W.index(I[0])
    regs = []
    for word, kk in ((I + [0], kL), (W[:pos] + [0] + W[pos + len(I):], kR)):
        cay = Cayley(g, kk)
        m = len(word)
        regs.append(all(cay.prop([word[(r + c) % m] for c in range(L)]) != 0
                        for r in range(m) for L in range(2, m - 1)))
    rec['lower_common_regular'] = regs
    vec_cases.append(rec)
    ok &= rec['pass'] and all(regs)
print('vector points: %d cases, all pass: %s   (%.1f s)'
      % (len(vec_cases), all(c['pass'] for c in vec_cases), time.time() - t_start))

# ---- controls ----------------------------------------------------------------------------------
ctl = {}
n, W, I = 6, [1, 2, 3, 4, 5, 6], [2, 3, 4]
s0 = table_point(n, W, I)
# (1) both anchors on the same side: the product formula gives 0, the regular value does not
rec = residue_case(n, W, I, 2, 4, s0)
ctl['same_side'] = {'value': rec['ym_value'], 'product_formula': rec['ym_product'], 'regular': rec['regular']}
ok &= (rec['ym_value'] != rec['ym_product'] and rec['ym_product'] == '0')
# (2) the wrong relative sign does not cancel
rec = residue_case(n, W, I, 3, 6, s0)
_, _, zY, zN = rec['_series']
ctl['wrong_sign'] = {'Y_minus_fA': str(zY.coeff(0) - fsign(n) * zN.coeff(0)),
                     'Y_plus_fA': str(zY.coeff(0) + fsign(n) * zN.coeff(0))}
ok &= (zY.coeff(0) - fsign(n) * zN.coeff(0) == 0 and zY.coeff(0) + fsign(n) * zN.coeff(0) != 0)
# (3) a point off the divisor: s_I * rawYM is not the product of the two trees
km = table_momenta(n)
while True:
    sg = random_table(n, rng)
    cay = Cayley(gram_fn(sg), km)
    if cay.prop(I) != 0 and other_channels_ok(n, sg, W, I):
        break
val = cay.prop(I) * projected_tree(gram_fn(sg), km, 3, 6, W)[0]
kL, kR = lower_momenta(km, I)
prod = projected_tree(gram_fn(sg), kL, 3, 0, I + [0])[0] * projected_tree(gram_fn(sg), kR, 0, 6, [1, 0, 5, 6])[0]
ctl['off_divisor'] = {'s_I': str(cay.prop(I)), 's_I_times_Y': str(val), 'product': str(prod)}
ok &= (cay.prop(I) != 0 and val != prod)
# (4) a second channel vanishing at the same point: the product keeps a pole
n, W, I = 8, list(range(1, 9)), [1, 2, 3]
P = pairs_of(n)
while True:
    s = {pq: F(rng.randint(-9, 9)) for pq in P}
    s[(1, 2)] -= s[(1, 2)] + s[(1, 3)] + s[(2, 3)]
    s[(5, 6)] -= s[(5, 6)] + s[(5, 7)] + s[(6, 7)]
    s[(3, 4)] -= sum(s.values())
    if all(v != 0 for v in s.values()):
        break
s1 = direction(n)
ser = line(s, s1, TSER)
cs = Cayley(gram_fn(ser), table_momenta(n))
z = cs.prop(I) * cs.amplitude(W)
ctl['second_channel'] = {'s_123': str(Cayley(gram_fn(s), table_momenta(n)).prop([1, 2, 3])),
                         's_567': str(Cayley(gram_fn(s), table_momenta(n)).prop([5, 6, 7])),
                         'valuation_of_product': z.val()}
ok &= (z.val() is not None and z.val() < 0)
out['controls'] = ctl
print('controls:', json.dumps(ctl)[:400])

for c in cases + vec_cases:
    c.pop('_series', None)
out['table_cases'] = cases
out['vector_cases'] = vec_cases
out['counts'] = {'table_cases': len(cases), 'vector_cases': len(vec_cases),
                 'odd_blocks': sum(1 for c in cases + vec_cases if len(c['I']) % 2 == 1),
                 'nonzero_residues': sum(1 for c in cases + vec_cases if c['ym_value'] != '0')}
name = 'check_12_residues_full.json' if FULL else 'check_12_residues.json'
json.dump({'pass': bool(ok), **out}, open(name, 'w'), indent=1)
print('counts:', out['counts'])
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
