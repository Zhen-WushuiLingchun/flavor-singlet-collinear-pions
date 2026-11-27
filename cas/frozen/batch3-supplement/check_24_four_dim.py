"""Section 3.5, lines 1391 and 1393, with lines 1236-1239: from generic four-dimensional points to R_N.

Contracts: GenericLocusContract, GenericNotInShellContract, FourDimLiftContract, ShiftRouteContract.

Momenta are vectors of Q^4 with the split form of NullShiftDomain,
    B(v, w) = v0 w3 + v3 w0 - v1 w2 - v2 w1.
The generic polynomial is the product of the determinants of all quadruples of momenta and of all
products B(p_x, p_y), x != y.  The last label plays the part of the eliminated leg `none`.

  1. GenericLocus: on configurations of the curve t -> (1, t, t^2, t^3) with conserved weights
     (N = 6, 7) the polynomial is nonzero and `Generic` holds (rank computation, independent of the
     determinants); on two degenerate conserved null configurations both fail.
  2. GenericNotInShell: the same points are null and conserved, so they lie on the shell locus.
  3. FourDimLift, negative control for the degree bound: a 5x5 Gram minor (Mandelstam degree 5)
     vanishes on every four-dimensional configuration and is nonzero on a conserved table.
  4. ShiftRoute: the shifted value of a polynomial of degree 4 has degree <= 8 in z; at N = 6 the
     monomial s_{phi 1} s_{phi 2} s_{phi 3} s_{45} has every required zero and is nonzero, so the
     bound N >= 7 is needed; at N = 7 with a double zero at the singlet the monomial
     s_{phi 1} s_{phi 2} s_{34} s_{56} does the same, as the paper remarks at line 1392.
"""
import itertools
import json
import random
import sys
from fractions import Fraction as F

import sympy as sp

sys.path.insert(0, '.')
from b3s_lib import conserved_table, pair              # noqa: E402

rng = random.Random(2026112724)
ok = True
out = {'sympy': sp.__version__}


def B(v, w):
    return v[0] * w[3] + v[3] * w[0] - v[1] * w[2] - v[2] * w[1]


def rat(x):
    return sp.Rational(x.numerator, x.denominator)


def det4(vs):
    return sp.Matrix([[rat(v[a]) for a in range(4)] for v in vs]).det()


def rank(vs):
    return sp.Matrix([[rat(v[a]) for a in range(4)] for v in vs]).rank()


def nullspace(vecs):
    m = sp.Matrix([[rat(v[a]) for v in vecs] for a in range(4)])
    return [[F(int(x.p), int(x.q)) for x in col] for col in m.nullspace()]


def curve_configuration(N):
    while True:
        ts = rng.sample(range(1, 4 * N), N)
        pts = [[F(t) ** a for a in range(4)] for t in ts]
        ker = nullspace(pts)
        w = [F(rng.randint(-3, 3)) for _ in ker]
        c = [sum(wk * kv[i] for wk, kv in zip(w, ker)) for i in range(N)]
        if all(x != 0 for x in c):
            return [[c[i] * pts[i][a] for a in range(4)] for i in range(N)]


def generic_poly_value(p):
    """the two factors of genericPoly: (all quadruple determinants nonzero, all pair products nonzero)"""
    dets = all(det4([p[x] for x in q]) != 0 for q in itertools.combinations(range(len(p)), 4))
    prods = all(B(p[x], p[y]) != 0 for x, y in itertools.combinations(range(len(p)), 2))
    return dets and prods


def generic(p):
    """SoftShift.Generic by ranks and pairings"""
    indep = all(rank([p[x] for x in q]) == 4 for q in itertools.combinations(range(len(p)), 4))
    return indep and all(B(p[x], p[y]) != 0 for x in range(len(p)) for y in range(len(p)) if x != y)


def on_shell(p):
    return all(B(v, v) == 0 for v in p) and all(sum(v[a] for v in p) == 0 for a in range(4))


# --- 1, 2 -----------------------------------------------------------------------------------------
loc = []
configs = {}
for N in (6, 7):
    p = curve_configuration(N)
    configs[N] = p
    rec = {'N': N, 'on_shell': on_shell(p), 'poly_nonzero': generic_poly_value(p), 'generic': generic(p)}
    ok &= rec['on_shell'] and rec['poly_nonzero'] and rec['generic']
    loc.append(rec)
# degenerate 1: legs 6 and 7 are n and 2n for one null vector n; the weights of five points of the
# curve are solved for so that the total momentum vanishes
n_vec = [F(1), F(2), F(4), F(8)]
pts = [[F(t) ** a for a in range(4)] for t in (1, 3, 4, 5, 7)]
target = [-(F(3) * n_vec[a]) for a in range(4)]
M = sp.Matrix([[rat(pts[i][a]) for i in range(5)] for a in range(4)])
sol, params = M.gauss_jordan_solve(sp.Matrix([rat(t) for t in target]))
sol = sol.subs({s: 1 for s in params})
w = [F(int(sp.Rational(x).p), int(sp.Rational(x).q)) for x in sol]
deg1 = [[w[i] * pts[i][a] for a in range(4)] for i in range(5)] + [n_vec, [2 * x for x in n_vec]]
rec = {'case': 'two proportional legs', 'on_shell': on_shell(deg1),
       'poly_nonzero': generic_poly_value(deg1), 'generic': generic(deg1)}
ok &= rec['on_shell'] and not rec['poly_nonzero'] and not rec['generic']
loc.append(rec)
# degenerate 2: six legs, p4 = -p1, p5 = -p2, p6 = -p3 (every quadruple with a back-to-back pair is
# dependent, and the pairs themselves are orthogonal)
base = [[F(t) ** a for a in range(4)] for t in (1, 2, 3)]
deg2 = base + [[-x for x in v] for v in base]
rec = {'case': 'three back-to-back pairs', 'on_shell': on_shell(deg2),
       'poly_nonzero': generic_poly_value(deg2), 'generic': generic(deg2)}
ok &= rec['on_shell'] and not rec['poly_nonzero'] and not rec['generic']
loc.append(rec)
out['generic_locus'] = loc


# --- 3: the Gram minor --------------------------------------------------------------------------
def gram_minor(tab, legs):
    return sp.Matrix([[0 if a == b else rat(tab[pair(a, b)]) for b in legs] for a in legs]).det()


gm = []
for N in (6, 7):
    p = configs[N]
    tab = {(a + 1, b + 1): 2 * B(p[a], p[b]) for a in range(N) for b in range(a + 1, N)}
    legs = [1, 2, 3, 4, 5]
    four_d = gram_minor(tab, legs)
    free = conserved_table(range(1, N + 1), rng)
    off = gram_minor(free, legs)
    four_minor = gram_minor(tab, [1, 2, 3, 4])
    gm.append({'N': N, 'minor5_on_four_dim': str(four_d), 'minor5_on_free_table_nonzero': off != 0,
               'minor4_on_four_dim_nonzero': four_minor != 0})
    ok &= four_d == 0 and off != 0 and four_minor != 0
out['gram_minor'] = gm

# --- 4: the shift ---------------------------------------------------------------------------------
z = sp.symbols('z')
shift = {}
for N in (6, 7):
    p = configs[N]
    # a conserved coefficient vector with nonzero, pairwise different entries
    ker = nullspace(p)
    while True:
        cf = [F(rng.randint(-4, 4)) for _ in ker]
        a = [sum(c * kv[i] for c, kv in zip(cf, ker)) for i in range(N)]
        if all(x != 0 for x in a) and len(set(a)) == N:
            break
    ok &= all(sum(a[i] * p[i][c] for i in range(N)) == 0 for c in range(4))
    s = {(x, y): 2 * B(p[x], p[y]) for x in range(N) for y in range(x + 1, N)}
    sz = {key: rat(v) * (1 - rat(a[key[0]]) * z) * (1 - rat(a[key[1]]) * z) for key, v in s.items()}
    keys = sorted(s)
    # a random polynomial of degree 4 in the table variables
    monos = [tuple(rng.choice(keys) for _ in range(rng.randint(1, 4))) for _ in range(8)]
    val = sum(rng.randint(-5, 5) * sp.Mul(*[sz[k] for k in m]) for m in monos)
    deg = sp.Poly(sp.expand(val), z).degree() if sp.expand(val) != 0 else 0
    phi = N - 1
    if N == 6:
        mono = [(0, phi), (1, phi), (2, phi), (3, 4)]
        mult = {x: (3 if x == phi else 1) for x in range(N)}
    else:
        mono = [(0, phi), (1, phi), (2, 3), (4, 5)]
        mult = {x: (2 if x == phi else 1) for x in range(N)}
    mval = sp.Poly(sp.expand(sp.Mul(*[sz[k] for k in mono])), z)
    divisible = all(sp.rem(mval, sp.Poly((1 - rat(a[x]) * z) ** mult[x], z)).is_zero for x in range(N))
    shift[N] = {'degree_of_random_quartic': int(deg), 'monomial': [list(k) for k in mono],
                'multiplicities_sum': sum(mult.values()), 'monomial_degree_in_z': int(mval.degree()),
                'monomial_has_all_zeros': bool(divisible), 'monomial_nonzero': not mval.is_zero}
    ok &= deg <= 8 and divisible and not mval.is_zero and sum(mult.values()) == 8
out['shift'] = shift

out['pass'] = bool(ok)
json.dump(out, open('check_24_four_dim.json', 'w'), indent=1, sort_keys=True)
print('check_24_four_dim:', 'PASS' if ok else 'FAIL', out)
sys.exit(0 if ok else 1)
