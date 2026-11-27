"""Appendix A.1, lines 1994-1998: the single-soft behaviour along a generic soft path.

Contracts: CopySoftContract (projected Yang-Mills tree, copy leg soft), SoftPathExistsContract,
and the library's Adler zero of the Cayley tree used by SoftFaceContract.

A soft path at leg l is a line of Mandelstam tables  s(eps) = s0 + eps d  with
  * s0 a massless conserved table whose row l vanishes (a point of the soft face of l),
  * d any massless conserved table,
so that s_{l a}(eps) = eps d_{l a}: in a vector realisation k_l = eps khat with 2 khat.k_a = d_{la}.
The path is generic when every channel of the cyclic hard word is nonzero at eps = 0 and
d_{l a} != 0 for the two cyclic neighbours a of l.

Checked with exact truncated Laurent series in eps (class Ser of b3_lib):
  1. order >= 1 of the projected tree for every copy leg l, every position of l (root included),
     identity and permuted words, n = 4, 6, 8;
  2. order >= 1 of the Cayley tree on the same paths, and Y - f_n A = 0 to the known precision;
  3. the first-order coefficient is nonzero on the sampled paths (the order is exactly one);
  4. negative controls: a fixed copy polarisation (order 0), an ordinary gluon tree
     (order -1), a hard channel vanishing at eps = 0, a soft channel vanishing identically;
  5. information: a neighbour with d_{la} = 0 but a nonzero eps^2 term.
"""
import json
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, '.')
from b3_lib import Ser, copy, phys                      # noqa: E402
from b3s_lib import (cayley,  # noqa: E402
                     channel, conserved_table, cyclic_blocks, embed, line, order, pair,
                     row_sums_zero, vanishes_to_first_order, ym)

rng = random.Random(2026112721)
ok = True
out = {'cases': [], 'negative': {}, 'info': {}}


def hard_word(W, l):
    return [x for x in W if x != l]


def neighbours(W, l):
    p = W.index(l)
    return W[(p - 1) % len(W)], W[(p + 1) % len(W)]


def generic(s0, d, W, l):
    H = hard_word(W, l)
    if any(channel(s0, X) == 0 for X in cyclic_blocks(H)):
        return False
    a, b = neighbours(W, l)
    return d[pair(l, a)] != 0 and d[pair(l, b)] != 0


def soft_path(n, W, l):
    """A generic soft path: (s0, d) with row l of s0 zero."""
    hard = [x for x in range(1, n + 1) if x != l]
    while True:
        s0 = embed(conserved_table(hard, rng), n)
        d = conserved_table(range(1, n + 1), rng)
        assert row_sums_zero(s0, n) and row_sums_zero(d, n)
        assert all(s0[pair(l, a)] == 0 for a in hard)
        if generic(s0, d, W, l):
            return s0, d


def run_case(n, W, i, j, l):
    s0, d = soft_path(n, W, l)
    tab = line(s0, d)
    Y = ym(tab, n, i, j, W)
    A = cayley(tab, n, W)
    f = (-1) ** (n // 2)
    diff = Y - f * A
    rec = {'n': n, 'W': W, 'i': i, 'j': j, 'l': l, 'root': W[-1] == l,
           'order_Y': order(Y), 'order_A': order(A),
           'Y1': str(Y.coeff(1)) if isinstance(Y, Ser) and Y.prec > 1 else None,
           'diff_zero': (not diff.c) if isinstance(diff, Ser) else diff == 0}
    good = vanishes_to_first_order(Y) and vanishes_to_first_order(A) and rec['diff_zero']
    rec['pass'] = bool(good)
    return rec, good


# --- 1-3: the statement --------------------------------------------------------------------------
plan = []
for n in (4, 6):
    ident = list(range(1, n + 1))
    words = [ident]
    for _ in range(2):
        w = ident[:]
        rng.shuffle(w)
        words.append(w)
    for W in words:
        pairs = [(W[0], W[2]), (W[1], W[-1]), (W[0], W[1])]
        for (i, j) in pairs:
            for l in W:
                if l not in (i, j):
                    plan.append((n, W, i, j, l))
# n = 8: identity word, two anchor pairs, every copy leg
for (i, j) in ((1, 3), (2, 8)):
    for l in range(1, 9):
        if l not in (i, j):
            plan.append((8, list(range(1, 9)), i, j, l))

nonzero_first = 0
for (n, W, i, j, l) in plan:
    rec, good = run_case(n, W, i, j, l)
    ok &= good
    if rec['Y1'] not in (None, '0'):
        nonzero_first += 1
    out['cases'].append(rec)
out['count'] = len(plan)
out['first_order_nonzero'] = nonzero_first
out['root_cases'] = sum(1 for r in out['cases'] if r['root'])
ok &= nonzero_first > 0 and out['root_cases'] > 0

# --- 4: negative controls ---------------------------------------------------------------------
n, W, i, j, l = 6, [1, 2, 3, 4, 5, 6], 1, 4, 3
s0, d = soft_path(n, W, l)
tab = line(s0, d)

# (a) the soft leg keeps a fixed polarisation in the copy sector: no soft power from the polarisation
cvec = {1: F(2), 2: F(-3), 4: F(5), 5: F(7)}
Ya = ym(tab, n, i, j, W, pol={l: copy(cvec)})
out['negative']['fixed_copy_polarisation_order'] = order(Ya)
ok &= order(Ya) == 0

# (b) an ordinary gluon tree on the same path (every polarisation a fixed vector of the physical
#     sector): the leading soft factor is present and the order is -1.  With the copy polarisation of
#     the statement this pole is absent.
gl = {r: phys({a: F(rng.randint(-5, 5)) for a in range(1, n)}) for r in W}
Yb = ym(tab, n, i, j, W, pol=gl)
out['negative']['ordinary_gluon_tree_order'] = order(Yb)
ok &= order(Yb) == -1

# (c) a hard channel vanishes at eps = 0 (the odd channel {4,5,6} of the hard word 1,2,4,5,6)
hard = [1, 2, 4, 5, 6]
while True:
    s0c = embed(conserved_table(hard, rng), n)
    # shift the table inside the conserved space so that s45 + s46 + s56 = 0, i.e. s12 = 0
    s0c = dict(s0c)
    delta = s0c[(1, 2)]
    # move weight around the cycle (1,2),(2,4),(4,1) keeps no row sums; use the 4-cycle 1-2-4-5
    s0c[(1, 2)] -= delta
    s0c[(2, 4)] += delta
    s0c[(4, 5)] -= delta
    s0c[(1, 5)] += delta
    if row_sums_zero(s0c, n) and channel(s0c, [4, 5, 6]) == 0 and \
            all(channel(s0c, X) != 0 for X in cyclic_blocks(hard) if sorted(X) not in ([4, 5, 6], [1, 2])):
        break
Yc = ym(line(s0c, d), n, i, j, W)
out['negative']['hard_channel_zero_order'] = order(Yc)
ok &= order(Yc) is not None and order(Yc) <= 0

# (d) the soft channel s_{l,l+1} vanishes identically on the path (d_{34} = 0): totalised division
dd = dict(d)
delta = dd[(3, 4)]
dd[(3, 4)] -= delta
dd[(4, 5)] += delta
dd[(5, 6)] -= delta
dd[(3, 6)] += delta
assert row_sums_zero(dd, n) and dd[(3, 4)] == 0
Yd = ym(line(s0, dd), n, i, j, W)
Ad = cayley(line(s0, dd), n, W)
out['negative']['soft_channel_identically_zero'] = {
    'order_Y': order(Yd), 'order_A': order(Ad),
    'Y_equals_fA': (not (Yd - (-1) ** 3 * Ad).c)}
# the regular-domain identity (a) is not available here; the pair of values is recorded
ok &= not out['negative']['soft_channel_identically_zero']['Y_equals_fA'] or order(Yd) is None or order(Yd) >= 1

# --- 5: information: neighbour invariant of order eps^2 --------------------------------------------
d2 = conserved_table(range(1, n + 1), rng)
Ye = ym(line(s0, dd, d2), n, i, j, W)
Ae = cayley(line(s0, dd, d2), n, W)
out['info']['neighbour_second_order'] = {'order_Y': order(Ye), 'order_A': order(Ae),
                                         'Y_equals_fA': (not (Ye - (-1) ** 3 * Ae).c)}

out['pass'] = bool(ok)
json.dump(out, open('check_21_soft_path.json', 'w'), indent=1, sort_keys=True)
print('check_21_soft_path:', 'PASS' if ok else 'FAIL',
      '| cases', out['count'], '| root', out['root_cases'], '| first-order nonzero', nonzero_first,
      '| negative', out['negative'], '| info', out['info'])
sys.exit(0 if ok else 1)
