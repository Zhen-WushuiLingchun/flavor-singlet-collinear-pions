"""Exact reference implementations for the batch-3 checks.

Every function mirrors a definition of the Lean library
(publication/flavor-singlet-collinear-pions/lean/YMEYM):

  TensorGenerators275:  dot, mom, bin, tri, splits2, splits3, numerWith, current, numer, ymAmp
  DRFrame:              drMetric, phys, copy, anchor   (index set  phys + copy + anchor)
  CayleyTrees:          splits, oddSplits, alt, vertex, prop, curr, numer, amplitude
  PionProjection:       projectedTree

Numbers are Fractions or truncated Laurent series `Ser` in one variable t.  Division is the
totalised field division of Lean: inv(0) = 0.
"""
from fractions import Fraction as F

CAP = 6          # series are kept modulo t^CAP
INF = 10 ** 6    # precision of an exact (polynomial) series


class Ser:
    """Laurent series in t with Fraction coefficients, known for powers < prec."""
    __slots__ = ('c', 'prec')

    def __init__(self, c=None, prec=INF):
        self.c = {k: v for k, v in (c or {}).items() if v != 0 and k < min(prec, CAP)}
        self.prec = min(prec, CAP) if (prec < INF or any(k >= CAP for k in (c or {}))) else INF

    @staticmethod
    def lift(x):
        return x if isinstance(x, Ser) else Ser({0: F(x)})

    def val(self):
        return min(self.c) if self.c else None

    def __add__(self, o):
        o = Ser.lift(o)
        c = dict(self.c)
        for k, v in o.c.items():
            c[k] = c.get(k, 0) + v
        return Ser(c, min(self.prec, o.prec))
    __radd__ = __add__

    def __neg__(self):
        return Ser({k: -v for k, v in self.c.items()}, self.prec)

    def __sub__(self, o):
        return self + (-Ser.lift(o))

    def __rsub__(self, o):
        return Ser.lift(o) + (-self)

    def __mul__(self, o):
        o = Ser.lift(o)
        if not self.c or not o.c:
            # a product with an exact zero is an exact zero
            if (not self.c and self.prec == INF) or (not o.c and o.prec == INF):
                return Ser({})
        c = {}
        for k1, v1 in self.c.items():
            for k2, v2 in o.c.items():
                if k1 + k2 < CAP:
                    c[k1 + k2] = c.get(k1 + k2, 0) + v1 * v2
        va = self.val() if self.c else (self.prec if self.prec < INF else 0)
        vb = o.val() if o.c else (o.prec if o.prec < INF else 0)
        pa = INF if self.prec == INF else self.prec + vb
        pb = INF if o.prec == INF else o.prec + va
        prec = min(pa, pb)
        if prec == INF and any(k1 + k2 >= CAP for k1 in self.c for k2 in o.c):
            prec = CAP
        return Ser(c, prec)
    __rmul__ = __mul__

    def inv(self):
        if not self.c:
            assert self.prec == INF, 'inverse of a series that vanishes to the known order'
            return Ser({})
        v = self.val()
        c0 = self.c[v]
        # x = c0 t^v (1 + u), u of positive valuation
        u = Ser({k - v: w / c0 for k, w in self.c.items() if k != v},
                INF if self.prec == INF else self.prec - v)
        terms = CAP + 2 * abs(v) + 2
        acc = Ser({0: F(1)})
        pw = Ser({0: F(1)})
        for _ in range(terms):
            pw = pw * (-u)
            if not pw.c:
                break
            acc = acc + pw
        out = {k - v: w / c0 for k, w in acc.c.items()}
        rel = CAP if self.prec == INF else min(CAP, self.prec - v)
        return Ser(out, -v + rel)

    def coeff(self, k):
        assert k < self.prec, ('coefficient beyond the known precision', k, self.prec)
        return self.c.get(k, F(0))

    def is_zero_exact(self):
        return not self.c and self.prec == INF

    def __repr__(self):
        return 'Ser(%s, prec=%s)' % (dict(sorted(self.c.items())), self.prec)


def inv(x):
    if isinstance(x, Ser):
        return x.inv()
    return F(0) if x == 0 else 1 / F(x)


def iszero(x):
    if isinstance(x, Ser):
        return not x.c
    return x == 0


# ---------------------------------------------------------------------------------------------
# sparse vectors: dict index -> number

def vadd(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out[k] + v if k in out else v
    return out


def vscale(s, a):
    return {k: s * v for k, v in a.items()}


def vsum(vs):
    out = {}
    for v in vs:
        out = vadd(out, v)
    return out


def dot(G, a, b):
    """TensorGenerators275.dot: a . (G b); G is a function (i, j) -> number or None."""
    acc = 0
    for i, x in a.items():
        for j, y in b.items():
            g = G(i, j)
            if g is not None:
                acc = acc + x * g * y
    return acc


# ---------------------------------------------------------------------------------------------
# TensorGenerators275

def splits2(w):
    return [(w[:j + 1], w[j + 1:]) for j in range(len(w) - 1)]


def splits3(w):
    return [(x, y, z) for (x, r) in splits2(w) for (y, z) in splits2(r)]


class YM:
    """Berends-Giele recursion of TensorGenerators275 for metric G, momenta p, polarisations e."""

    def __init__(self, G, p, e):
        self.G, self.p, self.e = G, p, e
        self._cur = {}

    def mom(self, w):
        return vsum(self.p[r] for r in w)

    def bin(self, a, b, pa, pb):
        G = self.G
        out = vscale(dot(G, a, b), vadd(pa, vscale(-1, pb)))
        out = vadd(out, vscale(2 * dot(G, a, pb), b))
        return vadd(out, vscale(-2 * dot(G, b, pa), a))

    def tri(self, a, b, c):
        G = self.G
        out = vscale(2 * dot(G, a, c), b)
        out = vadd(out, vscale(-1 * dot(G, a, b), c))
        return vadd(out, vscale(-1 * dot(G, b, c), a))

    def numer(self, w):
        w = tuple(w)
        terms = [self.bin(self.current(x), self.current(y), self.mom(x), self.mom(y)) for (x, y) in splits2(w)]
        terms += [self.tri(self.current(x), self.current(y), self.current(z)) for (x, y, z) in splits3(w)]
        return vsum(terms)

    def current(self, w):
        w = tuple(w)
        if w not in self._cur:
            if len(w) == 1:
                self._cur[w] = dict(self.e[w[0]])
            else:
                m = self.mom(w)
                self._cur[w] = vscale(inv(dot(self.G, m, m)), self.numer(w))
        return self._cur[w]

    def amp(self, order):
        return dot(self.G, self.numer(order[:-1]), self.e[order[-1]])


# ---------------------------------------------------------------------------------------------
# DRFrame on sigma = range(d): indices ('p', a), ('c', a), ('v',)

def dr_metric(g):
    """g: function (a, b) -> number.  phys block g, copy block -g, anchor 1."""
    def G(i, j):
        if i[0] != j[0]:
            return None
        if i[0] == 'v':
            return 1
        x = g(i[1], j[1])
        if x is None:
            return None
        return x if i[0] == 'p' else -1 * x
    return G


def phys(v):
    return {('p', a): x for a, x in v.items()}


def copy(v):
    return {('c', a): x for a, x in v.items()}


ANCHOR = {('v',): F(1)}


def projected_tree(g, k, i, j, W, pol=None):
    """PionProjection.projectedTree: g function on sigma, k dict label -> sigma-vector (sparse)."""
    p = {r: phys(k[r]) for r in set(W)}
    e = {r: (dict(ANCHOR) if r in (i, j) else copy(k[r])) for r in set(W)}
    if pol:
        e.update(pol)
    ym = YM(dr_metric(g), p, e)
    return ym.amp(list(W)), ym


# ---------------------------------------------------------------------------------------------
# CayleyTrees

def splits(w):
    w = list(w)
    if not w:
        return [[]]
    out = []
    for p in splits(w[1:]):
        if not p:
            out.append([[w[0]]])
        else:
            out.append([[w[0]]] + p)
            out.append([[w[0]] + p[0]] + p[1:])
    return out


def odd_splits(w):
    return [p for p in splits(w) if len(p) % 2 == 1 and len(p) >= 3 and all(len(b) % 2 == 1 for b in p)]


def alt(l):
    return l[0::2]


class Cayley:
    """CayleyTrees for a symmetric pairing given by g on sigma and momenta k (label -> vector)."""

    def __init__(self, g, k):
        self.g, self.k = g, k
        self._cur = {}

    def B(self, a, b):
        return dot(self.g, a, b)

    def total(self, w):
        return vsum(self.k[r] for r in w)

    def prop(self, w):
        m = self.total(w)
        return self.B(m, m)

    def vertex(self, p):
        o = vsum(self.total(b) for b in alt(p))
        return (-1) ** ((len(p) - 1) // 2) * self.B(o, o)

    def numer(self, w):
        acc = 0
        for p in odd_splits(w):
            term = self.vertex(p)
            for b in p:
                term = term * self.curr(b)
            acc = acc + term
        return acc

    def curr(self, w):
        w = tuple(w)
        if w not in self._cur:
            self._cur[w] = F(1) if len(w) == 1 else -1 * self.numer(w) * inv(self.prop(w))
        return self._cur[w]

    def amplitude(self, W):
        return self.numer(list(W)[:-1])


# ---------------------------------------------------------------------------------------------
# table kinematics of PionProjection: sigma = 1..n-1 basis, k_n = -sum, Gram matrix s/2

def table_momenta(n):
    k = {r: {r: F(1)} for r in range(1, n)}
    k[n] = {r: F(-1) for r in range(1, n)}
    return k


def gram_fn(s):
    """s: dict (r, s) with r < s -> number (labels 1..n-1); diagonal zero."""
    def g(a, b):
        if a == b:
            return None
        return s[(min(a, b), max(a, b))] * F(1, 2)
    return g


def random_table(n, rng, lo=-9, hi=9):
    """Symmetric table on labels 1..n-1 with sum_{r<s} s_rs = 0 (so that k_n is null)."""
    pairs = [(a, b) for a in range(1, n) for b in range(a + 1, n)]
    while True:
        s = {pq: F(rng.randint(lo, hi)) for pq in pairs}
        s[pairs[-1]] -= sum(s.values())
        if all(v != 0 for v in s.values()):
            return s
