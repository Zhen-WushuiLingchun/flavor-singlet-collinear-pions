"""Helpers for the batch-3 supplement checks (2026-11-27).

Builds on b3_lib.py (copied unchanged from the batch-3 directory), which mirrors the Lean
definitions of TensorGenerators275, DRFrame, CayleyTrees and PionProjection.projectedTree and
provides the truncated Laurent series class `Ser` in one variable.

Kinematics are Mandelstam tables: a symmetric table s on the labels 1..n with zero diagonal and
zero row sums.  A table is realised, as in PionProjection.gram / q, by the basis vectors e_1..e_{n-1}
for the legs 1..n-1, k_n = -(e_1 + ... + e_{n-1}), and the Gram matrix s/2 on the basis.
"""
from fractions import Fraction as F

from b3_lib import Ser, Cayley, gram_fn, projected_tree, table_momenta


def pair(a, b):
    return (a, b) if a < b else (b, a)


def conserved_table(labels, rng, lo=-9, hi=9, nonzero=True):
    """Random symmetric table on `labels` with zero diagonal and zero row sums (Fractions)."""
    L = sorted(labels)
    m = len(L)
    assert m >= 3
    if m == 3:
        return {pair(a, b): F(0) for a in L for b in L if a < b}
    last = L[-1]
    inner = [(a, b) for a in L[:-1] for b in L[:-1] if a < b]
    for _ in range(10000):
        s = {pq: F(rng.randint(lo, hi)) for pq in inner}
        s[inner[-1]] -= sum(s.values())
        for a in L[:-1]:
            s[pair(a, last)] = -sum(s[pair(a, b)] for b in L[:-1] if b != a)
        if not nonzero or all(v != 0 for v in s.values()):
            return s
    raise RuntimeError('no table found')


def embed(table, n):
    """Extend a table on a subset of 1..n by zero to all pairs of 1..n."""
    return {(a, b): table.get((a, b), F(0)) for a in range(1, n + 1) for b in range(a + 1, n + 1)}


def row_sums_zero(table, n):
    return all(sum(table[pair(a, b)] for b in range(1, n + 1) if b != a) == 0 for a in range(1, n + 1))


def channel(table, X):
    """P_X^2 = sum_{a<b in X} s_ab."""
    X = list(X)
    return sum(table[pair(a, b)] for i, a in enumerate(X) for b in X[i + 1:])


def cyclic_blocks(word, lo=2):
    """All cyclically consecutive blocks X of `word` with lo <= |X| <= len(word) - 2."""
    m = len(word)
    out = []
    for start in range(m):
        for length in range(lo, m - 1):
            out.append([word[(start + t) % m] for t in range(length)])
    return out


def gram_of(table, n):
    """The Gram function of the realisation: pairs of the labels 1..n-1."""
    return gram_fn({(a, b): table[(a, b)] for a in range(1, n) for b in range(a + 1, n)})


def ym(table, n, i, j, W, pol=None):
    val, _ = projected_tree(gram_of(table, n), table_momenta(n), i, j, list(W), pol=pol)
    return val


def cayley(table, n, W):
    return Cayley(gram_of(table, n), table_momenta(n)).amplitude(list(W))


def line(table0, table1, table2=None):
    """The path s(eps) = table0 + eps table1 (+ eps^2 table2) as a table of series."""
    out = {}
    for key in table0:
        c = {0: table0[key], 1: table1[key]}
        if table2 is not None:
            c[2] = table2[key]
        out[key] = Ser(c)
    return out


def order(x):
    """Valuation at eps = 0 of a series; None for an exact zero."""
    if isinstance(x, Ser):
        return x.val()
    return None if x == 0 else 0


def vanishes_to_first_order(x):
    """True if the coefficients of eps^-k (k > 0) and eps^0 are known and zero."""
    if not isinstance(x, Ser):
        return x == 0
    if x.is_zero_exact():
        return True
    return x.prec >= 1 and (x.val() is None or x.val() >= 1)


# ---------------------------------------------------------------------------------------------
# Pfaffian of PfaffianPhase.pfFuel / pf (batch 2): expansion along the first row of the index list

def pf(M, L):
    L = list(L)
    if not L:
        return F(1)
    a, rest = L[0], L[1:]
    acc = F(0)
    for jx, b in enumerate(rest):
        acc += (-1) ** jx * M(a, b) * pf(M, rest[:jx] + rest[jx + 1:])
    return acc
