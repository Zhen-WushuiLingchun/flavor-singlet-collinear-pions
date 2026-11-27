"""check_30_conversion.py -- single-soft conversion identity, paper Eq. (3.52)
(label eq:scalar-pion-soft-conversion, final TeX 3fb28e72...).

Statement checked (f_{k,MN} = k_M e_N - k_N e_M, q = -(P + k)):

    Q^M Q^N f_{k,M rho} f_{q,N}^rho / (P + k)^2  =  -(Q.e)(Q.f)/2

under  P.P = 0, k.k = 0, Q.P = 0, Q.k = 0, k.P != 0.
Here e is the polarization of the gluon with momentum k, f the one of the
internal gluon with momentum q.  The script does not import any project code.

Part A: symbolic check over the free commutative algebra of the pairwise
        products (no coordinates, any dimension).
Part B: exact rational check in the paper's 4+4+1 embedding
        k = (k,0,0), e = (0,i k,0), Q = (0,i P,0), written with real vectors
        and the block metric diag(eta, -eta, 1).
Part C: the substitution Q.e_l = -eps P.khat and the resulting power of eps.
Part D: negative controls (each hypothesis dropped in turn).
Run:  python -I -X utf8 check_30_conversion.py
"""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
out = {"script": "check_30_conversion.py", "python": sys.version.split()[0],
       "sympy": sp.__version__, "parts": {}}

# ---------------------------------------------------------------- Part A
names = ["Q", "P", "k", "e", "f"]
dot = {}
for a, b in itertools.combinations_with_replacement(names, 2):
    s = sp.Symbol(a + b)
    dot[(a, b)] = s
    dot[(b, a)] = s


def bil(u, v):
    """Bilinear form on formal linear combinations {name: coeff}."""
    return sp.expand(sum(cu * cv * dot[(a, b)] for a, cu in u.items() for b, cv in v.items()))


def unit(n):
    return {n: sp.Integer(1)}


def add(u, v, cu=1, cv=1):
    r = {}
    for n in names:
        x = sp.expand(cu * u.get(n, 0) + cv * v.get(n, 0))
        if x != 0:
            r[n] = x
    return r


Q, P, k, e, f = (unit(n) for n in names)
q = add(P, k, -1, -1)                       # q = -(P + k)


def contracted(Qv, kv, ev):
    """Q^M f_{k,M rho} = (Q.k) e_rho - (Q.e) k_rho."""
    return add(ev, kv, bil(Qv, kv), -bil(Qv, ev))


vertex = bil(contracted(Q, k, e), contracted(Q, q, f))
four_term = sp.expand(bil(Q, k) * bil(Q, q) * bil(e, f) - bil(Q, k) * bil(Q, f) * bil(e, q)
                      - bil(Q, e) * bil(Q, q) * bil(k, f) + bil(Q, e) * bil(Q, f) * bil(k, q))
shell = {dot[("P", "P")]: 0, dot[("k", "k")]: 0, dot[("Q", "P")]: 0, dot[("Q", "k")]: 0}
PK = add(P, k)
num = sp.expand(vertex.subs(shell))
den = sp.expand(bil(PK, PK).subs(shell))
rhs = -dot[("Q", "e")] * dot[("Q", "f")] / 2
A = {
    "vertex_equals_four_term_expansion": sp.expand(vertex - four_term) == 0,
    "numerator_on_shell": str(num),
    "denominator_on_shell": str(den),
    "cross_multiplied_residual": str(sp.expand(num - rhs * den)),
}
A["ok"] = bool(A["vertex_equals_four_term_expansion"] and sp.expand(num - rhs * den) == 0
               and sp.expand(den - 2 * dot[("k", "P")]) == 0)
out["parts"]["A_symbolic"] = A

# ---------------------------------------------------------------- Part B
eta = [1, -1, -1, -1]


def mink(u, v):
    return sum(g * a * b for g, a, b in zip(eta, u, v))


def g9(u, v):                                 # block metric diag(eta, -eta, 1)
    return mink(u[:4], v[:4]) - mink(u[4:8], v[4:8]) + u[8] * v[8]


def null4(x, y, z):                           # null vector with rational entries
    x, y, z = Fr(x), Fr(y), Fr(z)
    return [x * x + y * y + z * z, x * x + y * y - z * z, 2 * x * z, 2 * y * z]


def emb(k4):
    return list(k4) + [Fr(0)] * 5


def copy(k4):                                 # real stand-in for (0, i k, 0)
    return [Fr(0)] * 4 + list(k4) + [Fr(0)]


def lin(*terms):
    r = [Fr(0)] * 9
    for c, v in terms:
        r = [a + Fr(c) * b for a, b in zip(r, v)]
    return r


def ratio(Qv, Pv, kv, ev, fv):
    qv = lin((-1, Pv), (-1, kv))
    cf1 = lin((g9(Qv, kv), ev), (-g9(Qv, ev), kv))
    cf2 = lin((g9(Qv, qv), fv), (-g9(Qv, fv), qv))
    pk = lin((1, Pv), (1, kv))
    return g9(cf1, cf2), g9(pk, pk)


samples = [((1, 2, 3), (2, -1, 5)), ((3, 1, -2), (1, 4, 1)), ((2, 5, 1), (-3, 2, 4)),
           ((1, -1, 4), (5, 2, -1)), ((4, 3, 2), (1, 1, -6)), ((2, -3, 1), (3, 5, 2))]
generic_f = [Fr(x) for x in (3, -2, 5, 1, 7, -4, 2, 9, -5)]
generic_e = [Fr(x) for x in (1, 4, -3, 2, 6, -1, 8, 3, 2)]
rowsB = []
okB = True
for (pp, kk) in samples:
    P4, k4 = null4(*pp), null4(*kk)
    Pv, kv, Qv = emb(P4), emb(k4), copy(P4)
    assert g9(Pv, Pv) == 0 and g9(kv, kv) == 0 and g9(Qv, Pv) == 0 and g9(Qv, kv) == 0
    kP = g9(kv, Pv)
    for label, ev in (("generic e", generic_e), ("momentum-copy e", copy(k4))):
        n_, d_ = ratio(Qv, Pv, kv, ev, generic_f)
        r = -g9(Qv, ev) * g9(Qv, generic_f) / 2
        good = (kP != 0) and (d_ == 2 * kP) and (n_ / d_ == r)
        okB = okB and good
        rowsB.append({"P": list(pp), "k": list(kk), "e": label, "k.P": str(kP),
                      "lhs": str(n_ / d_), "rhs": str(r)})
out["parts"]["B_embedding"] = {"points": len(samples), "rows": rowsB, "ok": bool(okB),
                               "note": "e is not required to be transverse to k"}

# ---------------------------------------------------------------- Part C
eps = sp.Symbol("epsilon")


def rat(x):
    return sp.Rational(x.numerator, x.denominator)


rowsC, okC = [], True
for (pp, kk) in samples[:4]:
    P4, kh4 = null4(*pp), null4(*kk)
    Pv, Qv = emb(P4), copy(P4)
    Pk = mink(P4, kh4)                         # P . khat
    # k_l = eps*khat, e_l = eps*(0, i khat, 0):  Q.e_l = -eps P.khat
    assert g9(Qv, copy(kh4)) == -Pk
    Qf = g9(Qv, generic_f)
    val = sp.expand(-(-eps * rat(Pk)) * rat(Qf) / 2)
    expected = eps * rat(Pk) * rat(Qf) / 2
    good = sp.expand(val - expected) == 0 and val.subs(eps, 0) == 0 and sp.diff(val, eps) != 0
    for ev_ in (Fr(1, 3), Fr(-2, 7)):          # the unreduced ratio at numerical eps
        kv = emb([ev_ * x for x in kh4])
        el = copy([ev_ * x for x in kh4])
        n_, d_ = ratio(Qv, Pv, kv, el, generic_f)
        good = good and (n_ / d_ == ev_ * Pk * Qf / 2)
    okC = okC and bool(good)
    rowsC.append({"P": list(pp), "khat": list(kk), "P.khat": str(Pk), "Q.f": str(Qf),
                  "value": str(val)})
out["parts"]["C_soft_power"] = {
    "rows": rowsC, "ok": bool(okC),
    "statement": "ratio = +eps (P.khat)(Q.f)/2 : first order in eps, nonzero coefficient at generic points"}

# ---------------------------------------------------------------- Part D
D = {}


def residual_without(key):
    sh = dict(shell)
    del sh[dot[key]]
    n_ = sp.expand(vertex.subs(sh))
    d_ = sp.expand(bil(PK, PK).subs(sh))
    return sp.factor(sp.expand(n_ - rhs * d_))


for key, tag in ((("P", "P"), "drop_P_null"), (("Q", "k"), "drop_Q_dot_k"),
                 (("Q", "P"), "drop_Q_dot_P"), (("k", "k"), "drop_k_null")):
    D[tag + "_residual"] = str(residual_without(key))
# k collinear with P: numerator and denominator both vanish, the right side does not
P4 = null4(1, 2, 3)
Pv, Qv = emb(P4), copy(P4)
kv = emb([Fr(2) * x for x in P4])
n5, d5 = ratio(Qv, Pv, kv, generic_e, generic_f)
r5 = -g9(Qv, generic_e) * g9(Qv, generic_f) / 2
D["k_collinear_with_P"] = {"numerator": str(n5), "denominator": str(d5), "rhs": str(r5)}
D["ok"] = bool(all(D[t + "_residual"] != "0" for t in
                   ("drop_P_null", "drop_Q_dot_k", "drop_Q_dot_P", "drop_k_null"))
               and n5 == 0 and d5 == 0 and r5 != 0)
out["parts"]["D_negative_controls"] = D

out["status"] = "PASS" if all(p["ok"] for p in out["parts"].values()) else "FAIL"
with open(os.path.join(HERE, "check_30_conversion.json"), "w", encoding="utf-8") as fh:
    json.dump(out, fh, ensure_ascii=False, indent=1)
print(out["status"])
for name, p in out["parts"].items():
    print(" ", name, "ok" if p["ok"] else "FAIL")
print("  A numerator:", A["numerator_on_shell"], "| denominator:", A["denominator_on_shell"])
for t in ("drop_P_null", "drop_Q_dot_k", "drop_Q_dot_P", "drop_k_null"):
    print("  D", t, ":", D[t + "_residual"])
print("  D collinear:", D["k_collinear_with_P"])
