"""Exact kinematics, ordered Cayley trees, and the singlet vertex."""
from functools import lru_cache
from itertools import combinations, product

import sympy as sp


def mandelstam_ring(n=6):
    """Generic massless/conserved Mandelstam ring, without a 4D Gram constraint."""
    pairs = list(combinations(range(n - 1), 2))
    dependent = pairs[-1]
    symbols = {pair: sp.Symbol(f"s{pair[0]+1}{pair[1]+1}") for pair in pairs[:-1]}
    entries = dict(symbols)
    entries[dependent] = -sum(symbols.values())
    g = sp.zeros(n)
    for (i, j), value in entries.items():
        g[i, j] = g[j, i] = value
    for i in range(n - 1):
        g[i, n-1] = g[n-1, i] = -sum(g[i, j] for j in range(n - 1))
    return sp.ImmutableMatrix(g), symbols


def shuffles(a, b):
    if not a:
        yield b
    elif not b:
        yield a
    else:
        for w in shuffles(a[1:], b):
            yield a[:1] + w
        for w in shuffles(a, b[1:]):
            yield b[:1] + w

def split_gram(h):
    m = h.rows - 1
    g = sp.zeros(m + 2)
    g[:m, :m] = h[:m, :m]
    for i in range(m):
        g[i, m] = g[m, i] = g[i, m+1] = g[m+1, i] = h[i, m]/2
    return g

def kernel_terms(g, hard_order):
    """Return global ordering, sign, sine argument and exponential argument."""
    n = g.rows
    assert len(hard_order) == n-2
    leg = lambda p: hard_order[p-1]
    s = lambda i, j: g[leg(i), leg(j)]
    q = lambda i: g[leg(i), n-2]
    for ell in range(2, n-1):
        for w in shuffles(tuple(range(2, ell)), tuple(range(n-2, ell, -1))):
            rho = w + (ell,)
            pos = {a: i for i, a in enumerate(rho)}
            phase = -g[leg(1), n-1] - q(2) + (-1)**ell*q(ell)
            for i in range(3, n-2, 2):
                phase += (1 if pos[i] > pos[i+1] else -1)*(q(i)+q(i+1))
            if (n-2) % 2 == 1:
                phase += q(n-2)
            phase += sum(s(i,j) for i in range(2,n-1) for j in range(i+1,n-1) if pos[i]>pos[j])
            order = (leg(1),) + tuple(leg(i) for i in rho) + (n-2,n-1)
            yield order, (-1)**(n+ell), q(ell), sp.expand(phase)


def odd_compositions(total, count):
    """Ordered positive odd parts, corresponding to planar current partitions."""
    if count == 1:
        if total > 0 and total % 2:
            yield (total,)
        return
    for first in range(1, total-count+2, 2):
        for rest in odd_compositions(total-first, count-1):
            yield (first,) + rest


class CayleyDiagrams:
    def __init__(self,g):self.g=g
    @lru_cache(None)
    def inv(self,w):return sp.expand(sum(self.g[i,j] for i,j in combinations(w,2)))
    @lru_cache(None)
    def num(self,w):
        out=[]
        for count in range(3,len(w)+1,2):
            for lengths in odd_compositions(len(w),count):
                parts=[];start=0
                for size in lengths:parts.append(w[start:start+size]);start+=size
                vertex=(-1)**((count-1)//2)*self.inv(tuple(i for block in parts[::2] for i in block))
                for terms in product(*(self.current(p) for p in parts)):
                    out.append((vertex*sp.prod(t[0] for t in terms),sum((t[1] for t in terms),())))
        return tuple(out)
    @lru_cache(None)
    def current(self,w):
        if len(w)==1:return ((sp.S.One,()),)
        return tuple((-a,b+(self.inv(w),)) for a,b in self.num(w))
    def amplitude(self,o):return self.num(tuple(o[:-1]))


def compositions(total, count):
    if count == 1:
        if total > 0:
            yield (total,)
        return
    for first in range(1, total-count+2):
        for tail in compositions(total-first, count-1):
            yield (first,) + tail

@lru_cache(maxsize=None)
def source_vertex(t):
    n = len(t)
    if n < 4 or n % 2:
        return sp.S.Zero
    out = sp.S.Zero
    for rotation in range(n):
        word = t[rotation:] + t[:rotation]
        for sizes in compositions(n, 4):
            start, term = 0, sp.S.One
            for size in sizes:
                term *= sum((-1)**j*word[start+j] for j in range(size))
                start += size
            out += term
    return sp.expand(sp.Rational((-1)**((n-4)//2), 48)*out)
