"""Appendix A.1, lines 1992-1993: simple poles on the planar channels, and no others.

Contracts: SimplePolesContract, ResidueDivisibilityContract.

For the word 1..n the blocks are [a+1..a+l] with 2 <= l <= n-2 and a+l <= n-1 (the consecutive
blocks that avoid the last label); c_X = sum_{r<s in X} s_rs is the channel polynomial.

SimplePolesContract:  (prod_X c_X) * Y_n  and  (prod_X c_X) * A_n  are polynomials in the table.
Checked on random lines s(t) = x + t d of table space, exactly:
  1. polynomiality by interpolation: the product has degree <= (#blocks + 1) in t; it is evaluated
     at (#blocks + 2) + 4 rational t, the interpolating polynomial through the first #blocks + 2
     values is compared with the 4 remaining values;
  2. the order of each tree at t = 0 on lines that start on one channel hyperplane c_I = 0 with every
     other channel nonzero: >= -1 always, >= 0 when |I| is even (odd lower multiplicities), and
     the Cayley tree has order >= 0 on every even block;
  3. negative controls: with one odd block removed from the product the interpolation test fails
     (the lines are chosen so that every channel varies along them); a non-planar invariant
     (s_13) is not a pole: the tree is regular and nonzero at a table with s_13 = 0.

ResidueDivisibilityContract uses, in addition, that a polynomial vanishing on the rational points
of the hyperplane c_I = 0 off the other channels is divisible by c_I; this is a theorem of the
library (LinearDivisorCriterion255) and is not recomputed here.  What is checked is its input:
at such points the polynomial (prod_X c_X) * (Y_n - f_n A_n) vanishes (item 4).
"""
import json
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, '.')
from b3_lib import Ser                                             # noqa: E402
from b3s_lib import cayley, channel, conserved_table, line, order, pair, ym   # noqa: E402

rng = random.Random(2026112722)
ok = True
out = {}


def blocks(n):
    return [list(range(a + 1, a + l + 1)) for a in range(n - 1) for l in range(2, n - 1) if a + l <= n - 1]


def at(x, d, t):
    return {key: x[key] + t * d[key] for key in x}


def lagrange_eval(pts, t):
    """value at t of the interpolating polynomial through pts = [(t_m, v_m)]"""
    acc = F(0)
    for a, (ta, va) in enumerate(pts):
        term = va
        for b, (tb, _) in enumerate(pts):
            if a != b:
                term *= (t - tb) / (ta - tb)
        acc += term
    return acc


def poly_test(n, f, drop=None):
    """interpolation test of (prod of channels, optionally without one) * f on a random line"""
    B = [X for X in blocks(n) if X != drop]
    x = conserved_table(range(1, n + 1), rng)
    while True:
        # every channel varies along the line, so each of them vanishes at exactly one t
        d = conserved_table(range(1, n + 1), rng)
        if all(channel(d, X) != 0 for X in blocks(n)):
            break
    deg = len(blocks(n)) + 1
    ts = []
    cand = 2
    while len(ts) < deg + 5:
        tt = F(cand, 3)
        cand += 1
        tab = at(x, d, tt)
        if all(channel(tab, X) != 0 for X in blocks(n)):
            ts.append(tt)
    vals = []
    for tt in ts:
        tab = at(x, d, tt)
        prod = F(1)
        for X in B:
            prod *= channel(tab, X)
        vals.append((tt, prod * f(tab)))
    base, extra = vals[:deg + 1], vals[deg + 1:]
    return all(lagrange_eval(base, tt) == v for (tt, v) in extra), any(v != 0 for (_, v) in vals)


# --- 1: polynomiality ---------------------------------------------------------------------------
poly = {}
for n in (4, 6, 8):
    W = list(range(1, n + 1))
    reps = 3 if n < 8 else 1
    res = []
    for _ in range(reps):
        i, j = rng.sample(W, 2)
        py, nzy = poly_test(n, lambda tab: ym(tab, n, i, j, W))
        pa, nza = poly_test(n, lambda tab: cayley(tab, n, W))
        res.append([py, pa, nzy, nza])
        ok &= py and pa and nzy and nza
    poly[n] = {'blocks': len(blocks(n)), 'results': res}
out['polynomiality'] = poly
ok &= [len(blocks(n)) for n in (4, 6, 8)] == [2, 9, 20]

# --- 2: pole orders on each channel hyperplane ---------------------------------------------------
orders = {}
for n in (4, 6, 8):
    W = list(range(1, n + 1))
    rec = []
    for I in blocks(n):
        # a table on c_I = 0 with every other channel nonzero, and a transverse direction
        while True:
            x = conserved_table(range(1, n + 1), rng)
            y = conserved_table(range(1, n + 1), rng)
            cx, cy = channel(x, I), channel(y, I)
            if cy == 0:
                continue
            x0 = {key: x[key] - cx / cy * y[key] for key in x}
            d = conserved_table(range(1, n + 1), rng)
            if channel(x0, I) == 0 and channel(d, I) != 0 and \
                    all(channel(x0, X) != 0 for X in blocks(n) if X != I):
                break
        i, j = I[0], n          # one anchor on each side
        tab = line(x0, d)
        oy, oa = order(ym(tab, n, i, j, W)), order(cayley(tab, n, W))
        even = len(I) % 2 == 0
        good = (oy is None or oy >= (0 if even else -1)) and (oa is None or oa >= (0 if even else -1))
        ok &= good
        rec.append({'I': I, 'order_Y': oy, 'order_A': oa})
    orders[n] = rec
out['orders'] = orders
# on odd blocks the pole is present in the samples (the residue is a product of two nonzero trees)
ok &= all(r['order_Y'] == -1 and r['order_A'] == -1 for n in (6, 8) for r in orders[n] if len(r['I']) % 2 == 1)

# --- 3: negative controls ----------------------------------------------------------------------
n, W = 6, [1, 2, 3, 4, 5, 6]
py_drop, _ = poly_test(n, lambda tab: ym(tab, n, 1, 4, W), drop=[1, 2, 3])
pa_drop, _ = poly_test(n, lambda tab: cayley(tab, n, W), drop=[2, 3, 4])
out['negative'] = {'interpolation_without_block_123': py_drop, 'interpolation_without_block_234': pa_drop}
ok &= (not py_drop) and (not pa_drop)
# s_13 is not a pole: a line through a table with s_13 = 0
while True:
    x = conserved_table(range(1, 7), rng)
    delta = x[(1, 3)]
    x[(1, 3)] -= delta
    x[(3, 5)] += delta
    x[(5, 6)] -= delta
    x[(1, 6)] += delta
    if x[(1, 3)] == 0 and all(channel(x, X) != 0 for X in blocks(6)) and ym(x, 6, 1, 4, W) != 0:
        break
d = conserved_table(range(1, 7), rng)
o13 = order(ym(line(x, d), 6, 1, 4, W))
out['negative']['order_at_s13'] = o13
ok &= o13 == 0

# --- 4: the numerator of the difference vanishes on the channel hyperplanes ------------------------
vanish = 0
for n in (4, 6):
    W = list(range(1, n + 1))
    f = (-1) ** (n // 2)
    for I in blocks(n):
        rec = [r for r in orders[n] if r['I'] == I][0]
        x = conserved_table(range(1, n + 1), rng)
        y = conserved_table(range(1, n + 1), rng)
        cx, cy = channel(x, I), channel(y, I)
        if cy == 0:
            continue
        x0 = {key: x[key] - cx / cy * y[key] for key in x}
        d = conserved_table(range(1, n + 1), rng)
        tab = line(x0, d)
        diff = ym(tab, n, I[0], n, W) - f * cayley(tab, n, W)
        prod = Ser({0: F(1)})
        for X in blocks(n):
            prod = prod * channel(tab, X)
        num = prod * diff
        ok &= (not num.c)
        vanish += 1
out['difference_numerator_zero_on_hyperplanes'] = vanish

out['pass'] = bool(ok)
json.dump(out, open('check_22_simple_poles.json', 'w'), indent=1, sort_keys=True)
print('check_22_simple_poles:', 'PASS' if ok else 'FAIL',
      {k: v for k, v in out.items() if k not in ('orders',)})
sys.exit(0 if ok else 1)
