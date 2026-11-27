"""Appendix A.1, line 1993: "linear in the Mandelstam invariants by power counting".

Contracts: ScalingContract, LinearFormContract.

ScalingContract.  For c != 0, a word without repeated labels and two different anchor labels of
the word,
    projectedTree (c G) k i j W = c * projectedTree G k i j W,
    amplitude (c B) (W.map k)   = c * amplitude B (W.map k).
Nothing is assumed about the momenta: the identities hold off shell and on singular points, where
Lean's inverse of zero is zero.

Checked here with exact rational arithmetic:
  1. random symmetric metrics and random vectors (not null, not conserved), words of length 2..7;
  2. table kinematics at n = 4, 6, 8, including a table on which one channel vanishes;
  3. negative controls: one anchor outside the word or two equal anchors (the tree then scales
     with c^2 or vanishes), and a rescaling of the momenta instead of the metric (c^2);
  4. LinearFormContract: on the lines t -> t x through the origin of table space both trees are
     exactly linear in t (n = 4, 6), which is the statement that their difference, when a
     polynomial, is a linear form.
"""
import json
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, '.')
from b3_lib import Cayley, projected_tree                   # noqa: E402
from b3s_lib import cayley, conserved_table, ym              # noqa: E402

rng = random.Random(2026112720)
ok = True
out = {}


def rand_metric(d):
    m = [[F(rng.randint(-4, 4)) for _ in range(d)] for _ in range(d)]
    return [[m[a][b] + m[b][a] for b in range(d)] for a in range(d)]


def gfun(m, c=F(1)):
    return lambda a, b: c * m[a][b]


# --- 1: generic vectors -----------------------------------------------------------------------
cases = 0
for length in range(2, 8):
    for _ in range(6):
        d = rng.randint(2, 4)
        m = rand_metric(d)
        labels = rng.sample(range(1, 12), length)
        k = {r: {a: F(rng.randint(-5, 5)) for a in range(d)} for r in labels}
        i, j = rng.sample(labels, 2)
        c = F(rng.choice([-3, -2, 2, 3, 5]), rng.choice([1, 2, 7]))
        y1, _ = projected_tree(gfun(m), k, i, j, labels)
        yc, _ = projected_tree(gfun(m, c), k, i, j, labels)
        a1 = Cayley(gfun(m), k).amplitude(labels)
        ac = Cayley(gfun(m, c), k).amplitude(labels)
        ok &= (yc == c * y1) and (ac == c * a1)
        cases += 1
out['vector_cases'] = cases

# --- 2: table kinematics ------------------------------------------------------------------------
tcases = 0
nonzero_values = 0
for n in (4, 6, 8):
    for _ in range(3):
        s = conserved_table(range(1, n + 1), rng)
        W = list(range(1, n + 1))
        i, j = rng.sample(W, 2)
        c = F(rng.choice([-2, 3, 7]), rng.choice([1, 3]))
        sc = {key: c * v for key, v in s.items()}
        ok &= ym(sc, n, i, j, W) == c * ym(s, n, i, j, W)
        ok &= cayley(sc, n, W) == c * cayley(s, n, W)
        nonzero_values += ym(s, n, i, j, W) != 0
        tcases += 1
# a singular table: the channel {1,2} vanishes (s12 = 0); the inverse of zero is zero
s = conserved_table(range(1, 7), rng)
delta = s[(1, 2)]
s[(1, 2)] -= delta
s[(2, 3)] += delta
s[(3, 4)] -= delta
s[(1, 4)] += delta
assert s[(1, 2)] == 0
sc = {key: F(5, 2) * v for key, v in s.items()}
ok &= ym(sc, 6, 1, 4, [1, 2, 3, 4, 5, 6]) == F(5, 2) * ym(s, 6, 1, 4, [1, 2, 3, 4, 5, 6])
out['table_cases'] = tcases + 1
out['table_values_nonzero'] = nonzero_values
ok &= nonzero_values > 0

# --- 3: negative controls -----------------------------------------------------------------------
d = 3
m = rand_metric(d)
labels = [1, 2, 3, 4]
k = {r: {a: F(rng.randint(-5, 5)) for a in range(d)} for r in labels}
c = F(3)
neg = {}
# no anchor in the word: the four-point tree scales with c^2
y1, _ = projected_tree(gfun(m), k, 8, 9, labels)
yc, _ = projected_tree(gfun(m, c), k, 8, 9, labels)
neg['no_anchor'] = {'value_nonzero': y1 != 0, 'ratio': str(yc / y1) if y1 != 0 else None}
ok &= y1 != 0 and yc == c * c * y1 and yc != c * y1
# one anchor only (i = j, or j outside the word): the tree vanishes
y_one, _ = projected_tree(gfun(m), k, 1, 1, labels)
y_out, _ = projected_tree(gfun(m), k, 1, 9, labels)
neg['single_anchor_values'] = [str(y_one), str(y_out)]
ok &= y_one == 0 and y_out == 0
# rescaling the momenta instead of the metric gives c^2
y1, _ = projected_tree(gfun(m), k, 1, 3, labels)
k2 = {r: {a: c * v for a, v in k[r].items()} for r in labels}
y2, _ = projected_tree(gfun(m), k2, 1, 3, labels)
neg['momentum_rescaling_ratio'] = str(y2 / y1) if y1 != 0 else None
ok &= y1 != 0 and y2 == c * c * y1
out['negative'] = neg

# --- 4: linearity on rays of table space -------------------------------------------------------
rays = 0
for n in (4, 6):
    for _ in range(3):
        s = conserved_table(range(1, n + 1), rng)
        W = list(range(1, n + 1))
        i, j = rng.sample(W, 2)
        vals = []
        for t in (F(1), F(2), F(-3), F(5, 7)):
            st = {key: t * v for key, v in s.items()}
            vals.append((t, ym(st, n, i, j, W), cayley(st, n, W)))
        y0, a0 = vals[0][1], vals[0][2]
        ok &= all(y == t * y0 and a == t * a0 for (t, y, a) in vals)
        rays += 1
out['rays'] = rays

out['pass'] = bool(ok)
json.dump(out, open('check_20_scaling.json', 'w'), indent=1, sort_keys=True)
print('check_20_scaling:', 'PASS' if ok else 'FAIL', out)
sys.exit(0 if ok else 1)
