"""Explicit witnesses quoted in FROZEN-BATCH3S.md (no random numbers).

  W3  n = 4, s_12 = 3, s_23 = 2: the projected tree for all 12 ordered pairs, the Cayley tree, and
      the scaling by c = 3 (TracePairIndependent, ScalingContract).
  W4  n = 6, soft leg 3: an explicit soft path s0 + eps d; orders and first coefficients of the
      projected tree (pair 1, 5) and of the Cayley tree (CopySoftContract, SoftPathExistsContract).
  W5  n = 4, punctures z = (0, 1, 3, 7): the rational solution of the scattering equations and the
      reduced Pfaffian for the 6 deleted pairs (ReducedPfaffianContract).
  W6  N = 6 and N = 7 curve configurations with explicit weights: null, conserved, generic
      (GenericLocusContract, GenericNotInShellContract).
"""
import itertools
import json
import sys
from fractions import Fraction as F

import sympy as sp

sys.path.insert(0, '.')
from b3s_lib import cayley, channel, cyclic_blocks, line, order, pair, pf, row_sums_zero, ym   # noqa: E402

ok = True
out = {'sympy': sp.__version__}

# --- W3 -------------------------------------------------------------------------------------------
s = {(1, 2): F(3), (2, 3): F(2), (1, 3): F(-5), (3, 4): F(3), (1, 4): F(2), (2, 4): F(-5)}
ok &= row_sums_zero(s, 4)
W = [1, 2, 3, 4]
vals = {(i, j): ym(s, 4, i, j, W) for i, j in itertools.permutations(W, 2)}
a4 = cayley(s, 4, W)
s3 = {key: 3 * v for key, v in s.items()}
out['W3'] = {'values': sorted({str(v) for v in vals.values()}), 'pairs': len(vals), 'cayley': str(a4),
             'scaled_by_3': str(ym(s3, 4, 1, 3, W)), 'cayley_scaled_by_3': str(cayley(s3, 4, W))}
ok &= set(vals.values()) == {F(5)} and a4 == 5 and ym(s3, 4, 1, 3, W) == 15 and cayley(s3, 4, W) == 15

# --- W4 -------------------------------------------------------------------------------------------
n, l = 6, 3
hard = [1, 2, 4, 5, 6]
x = [F(1), F(2), F(3), F(5), F(7)]                    # adjacent invariants of the cyclic hard word
s0 = {pair(a, b): F(0) for a in range(1, n + 1) for b in range(a + 1, n + 1)}
for t in range(5):
    s0[pair(hard[t], hard[(t + 1) % 5])] = x[t]
    s0[pair(hard[t], hard[(t + 2) % 5])] = x[(t + 3) % 5] - x[t] - x[(t + 1) % 5]
d = {(1, 2): 1, (1, 3): 2, (1, 4): -1, (1, 5): 1, (2, 3): 1, (2, 4): 2, (2, 5): -2, (3, 4): 3, (3, 5): 1,
     (4, 5): -8, (1, 6): -3, (2, 6): -2, (3, 6): -7, (4, 6): 4, (5, 6): 8}
d = {key: F(v) for key, v in d.items()}
ok &= row_sums_zero(s0, n) and row_sums_zero(d, n) and all(s0[pair(l, a)] == 0 for a in hard)
hard_channels = {''.join(map(str, X)): str(channel(s0, X)) for X in cyclic_blocks(hard)}
ok &= all(channel(s0, X) != 0 for X in cyclic_blocks(hard))
W = list(range(1, n + 1))
tab = line(s0, d)
Y, A = ym(tab, n, 1, 5, W), cayley(tab, n, W)
oy, oa = order(Y), order(A)
out['W4'] = {'s0': {'%d%d' % k: str(v) for k, v in sorted(s0.items()) if v != 0},
             'd': {'%d%d' % k: str(v) for k, v in sorted(d.items())},
             'hard_channels': hard_channels, 'order_Y': oy, 'order_A': oa,
             'Y1': str(Y.c.get(1)), 'A1': str(A.c.get(1)),
             'Y_plus_A_zero': not (Y + A).c}
ok &= oy == 1 and oa == 1 and not (Y + A).c            # f_6 = -1

# --- W5 -------------------------------------------------------------------------------------------
z = [F(0), F(1), F(3), F(7)]
pairs = list(itertools.combinations(range(4), 2))
rows = []
for a in range(4):
    rows.append([1 if a in pq else 0 for pq in pairs])
    rows.append([sp.Rational(1, int(z[a] - z[b])) if a in pq else 0
                 for pq in pairs for b in [pq[0] if pq[1] == a else pq[1]]])
null = sp.Matrix(rows).nullspace()
ok &= len(null) == 1
v = null[0]
v = v * sp.ilcm(*[sp.Rational(e).q for e in v])
kk = [[F(0)] * 4 for _ in range(4)]
for t, (a, b) in enumerate(pairs):
    kk[a][b] = kk[b][a] = F(int(v[t]))
Amat = lambda a, b: F(0) if a == b else kk[a - 1][b - 1] / (z[a - 1] - z[b - 1])
red = {}
for (i, j) in itertools.combinations(range(1, 5), 2):
    rest = [a for a in range(1, 5) if a not in (i, j)]
    red['%d%d' % (i, j)] = (-1) ** (i + j) / (z[i - 1] - z[j - 1]) * pf(Amat, rest)
out['W5'] = {'z': [str(t) for t in z], 'kk': {'%d%d' % (a + 1, b + 1): str(kk[a][b]) for a, b in pairs},
             'reduced_pfaffian': {k: str(val) for k, val in red.items()}}
ok &= len(set(red.values())) == 1 and next(iter(red.values())) != 0
ok &= all(sum(kk[a][b] for b in range(4) if b != a) == 0 for a in range(4))
ok &= all(sum(kk[a][b] / (z[a] - z[b]) for b in range(4) if b != a) == 0 for a in range(4))


# --- W6 -------------------------------------------------------------------------------------------
def B(u, w):
    return u[0] * w[3] + u[3] * w[0] - u[1] * w[2] - u[2] * w[1]


def configuration(ts, cs):
    return [[F(c) * F(t) ** a for a in range(4)] for t, c in zip(ts, cs)]


def report(p):
    N = len(p)
    null_ = all(B(u, u) == 0 for u in p)
    cons = all(sum(u[a] for u in p) == 0 for a in range(4))
    dets = [sp.Matrix([[sp.Rational(u[a].numerator, u[a].denominator) for a in range(4)]
                       for u in (p[t] for t in q)]).det()
            for q in itertools.combinations(range(N), 4)]
    prods = [B(p[a], p[b]) for a, b in itertools.combinations(range(N), 2)]
    return {'N': N, 'null': null_, 'conserved': cons, 'quadruples': len(dets),
            'dets_nonzero': all(e != 0 for e in dets), 'pairs': len(prods),
            'products_nonzero': all(e != 0 for e in prods)}


w7 = report(configuration(range(1, 8), [1, -3, 3, -2, 3, -3, 1]))           # W2 of batch 3
w6 = report(configuration(range(1, 7), [1, -3, 2, 2, -3, 1]))
out['W6'] = [w6, w7]
for r in (w6, w7):
    ok &= r['null'] and r['conserved'] and r['dets_nonzero'] and r['products_nonzero']
ok &= w6['quadruples'] == 15 and w7['quadruples'] == 35

out['pass'] = bool(ok)
json.dump(out, open('check_26_witnesses.json', 'w'), indent=1, sort_keys=True)
print('check_26_witnesses:', 'PASS' if ok else 'FAIL', out)
sys.exit(0 if ok else 1)
