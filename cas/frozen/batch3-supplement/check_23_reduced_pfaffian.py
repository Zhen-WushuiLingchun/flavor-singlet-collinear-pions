"""Appendix A.1, line 1981: Pf'A does not depend on the deleted rows and columns.

Contracts: MinorIdentityContract, ReducedPfaffianContract.

The Pfaffian is the first-row expansion pf of PfaffianPhase.pfFuel (batch 2), on index lists.
Labels are 1..n and rest(i, j) is the list 1..n without i and j.

MinorIdentityContract.  M antisymmetric with zero diagonal on 1..n (n even), x and y in its kernel:
    (-1)^(i+j) pf M rest(i,j) (x_p y_q - x_q y_p) = (-1)^(p+q) pf M rest(p,q) (x_i y_j - x_j y_i)
for all i < j and p < q.

ReducedPfaffianContract.  kk symmetric, z pairwise different, and for every a
    sum_{b != a} kk_ab = 0                      (masslessness and conservation)
    sum_{b != a} kk_ab / (z_a - z_b) = 0        (scattering equations).
Then A_ab = kk_ab/(z_a - z_b) has (1,..,1) and (z_a) in its kernel, and
    Pf'A = (-1)^(i+j)/(z_i - z_j) pf A rest(i,j)
is the same for every i < j.

Exact rational arithmetic.  The scattering equations are linear in kk for fixed z, so rational
solutions are obtained from a null space (SymPy).
  1. minor identity: kernels of dimension 2 and 4, dependent kernel vectors, n = 2, 4, 6, 8;
  2. reduced Pfaffian on rational solutions of the scattering equations, n = 4, 6, 8;
  3. negative controls: off the scattering equations, and without conservation, Pf'A depends on
     the pair; with one kernel vector outside the kernel the minor identity fails;
  4. the third identity of PfaffianPhaseContract on the same solutions, so that the projected
     integrand (-1)^(n/2) (Pf'A)^2 is the same for every trace pair;
  5. for the projected Psi of every trace pair (i, j), the reduced Pfaffian
     (-1)^(p+q)/(z_p - z_q) pf Psi[without p, q] is the same for every deleted pair p < q <= n,
     so the CHY formula may be taken with any deleted pair (n = 4, 6).
"""
import itertools
import json
import random
import sys
from fractions import Fraction as F

import sympy as sp

sys.path.insert(0, '.')
from b3s_lib import pf                                  # noqa: E402

rng = random.Random(2026112723)
ok = True
out = {'sympy': sp.__version__}


def rest(n, i, j):
    return [a for a in range(1, n + 1) if a != i and a != j]


def frac(x):
    x = sp.Rational(x)
    return F(int(x.p), int(x.q))


def matmul(A, B):
    return [[sum(A[r][t] * B[t][c] for t in range(len(B))) for c in range(len(B[0]))] for r in range(len(A))]


def random_antisymmetric_with_kernel(n, corank):
    """M = Q^T N Q with N antisymmetric of rank n - corank; returns M and a kernel basis."""
    while True:
        Q = sp.Matrix(n, n, lambda r, c: rng.randint(-3, 3))
        if Q.det() != 0:
            break
    m = n - corank
    N = sp.zeros(n, n)
    for r in range(m):
        for c in range(r + 1, m):
            v = rng.randint(-4, 4)
            N[r, c] = v
            N[c, r] = -v
    M = Q.T * N * Q
    Qi = Q.inv()
    kernel = [[frac(Qi[r, c]) for r in range(n)] for c in range(m, n)]
    Mf = [[frac(M[r, c]) for c in range(n)] for r in range(n)]
    return Mf, kernel


def minor_identity_holds(n, Mf, x, y):
    M = lambda a, b: Mf[a - 1][b - 1]
    pairs = list(itertools.combinations(range(1, n + 1), 2))
    P = {(i, j): (-1) ** (i + j) * pf(M, rest(n, i, j)) for (i, j) in pairs}
    w = {(i, j): x[i - 1] * y[j - 1] - x[j - 1] * y[i - 1] for (i, j) in pairs}
    good = all(P[a] * w[b] == P[b] * w[a] for a in pairs for b in pairs)
    return good, any(v != 0 for v in P.values())


# --- 1: the minor identity ------------------------------------------------------------------------
minor = []
for n in (2, 4, 6, 8):
    for corank in (2, 4):
        if corank > n:
            continue
        Mf, ker = random_antisymmetric_with_kernel(n, corank)
        # kernel property
        for v in ker:
            ok &= all(sum(Mf[r][c] * v[c] for c in range(n)) == 0 for r in range(n))
        x = [sum(F(rng.randint(-2, 2)) * v[t] for v in ker) for t in range(n)]
        y = [sum(F(rng.randint(-2, 2)) * v[t] for v in ker) for t in range(n)]
        if corank == 2:
            x, y = ker[0], ker[1]
        good, nonzero = minor_identity_holds(n, Mf, x, y)
        ok &= good
        # dependent kernel vectors: both sides vanish
        good_dep, _ = minor_identity_holds(n, Mf, x, [3 * t for t in x])
        ok &= good_dep
        minor.append({'n': n, 'corank': corank, 'holds': good, 'some_minor_nonzero': nonzero,
                      'dependent_holds': good_dep})
        if corank == 2:
            ok &= nonzero or n == 2 and True
        if corank == 4:
            ok &= not nonzero
out['minor_identity'] = minor


# --- 2: the reduced Pfaffian on the scattering equations -------------------------------------------
def scattering_solution(n):
    """distinct rational z and a symmetric kk (zero diagonal) with conservation and E_a = 0"""
    while True:
        z = rng.sample(range(-9, 10), n)
        pairs = list(itertools.combinations(range(n), 2))
        rows = []
        for a in range(n):
            rows.append([1 if a in pq else 0 for pq in pairs])
            rows.append([(sp.Rational(1, z[a] - z[b]) if pq == (a, b) else
                          sp.Rational(1, z[a] - z[c]) if pq == (c, a) else 0)
                         for pq in pairs for b in [pq[1]] for c in [pq[0]]])
        null = sp.Matrix(rows).nullspace()
        if not null:
            continue
        coeff = [rng.randint(-3, 3) for _ in null]
        sol = sum((c * v for c, v in zip(coeff, null)), sp.zeros(len(pairs), 1))
        if all(v != 0 for v in sol):
            kk = [[F(0)] * n for _ in range(n)]
            for t, (a, b) in enumerate(pairs):
                kk[a][b] = kk[b][a] = frac(sol[t])
            return [F(v) for v in z], kk, len(null)


def reduced(n, z, kk):
    A = lambda a, b: F(0) if a == b else kk[a - 1][b - 1] / (z[a - 1] - z[b - 1])
    vals = {}
    for (i, j) in itertools.combinations(range(1, n + 1), 2):
        vals[(i, j)] = (-1) ** (i + j) / (z[i - 1] - z[j - 1]) * pf(A, rest(n, i, j))
    return A, vals


red = []
psi_deletions = 0
for n in (4, 6, 8):
    z, kk, dim = scattering_solution(n)
    cons = all(sum(kk[a][b] for b in range(n) if b != a) == 0 for a in range(n))
    scat = all(sum(kk[a][b] / (z[a] - z[b]) for b in range(n) if b != a) == 0 for a in range(n))
    A, vals = reduced(n, z, kk)
    ker_one = all(sum(A(a, b) for b in range(1, n + 1)) == 0 for a in range(1, n + 1))
    ker_z = all(sum(A(a, b) * z[b - 1] for b in range(1, n + 1)) == 0 for a in range(1, n + 1))
    same = len(set(vals.values())) == 1
    value = next(iter(vals.values()))
    red.append({'n': n, 'solution_space_dim': dim, 'conserved': cons, 'scattering': scat,
                'kernel_ones': ker_one, 'kernel_z': ker_z, 'pairs': len(vals), 'independent': same,
                'value_nonzero': value != 0})
    ok &= cons and scat and ker_one and ker_z and same and value != 0

    # --- 4: PfaffianPhaseContract, third identity, and the pair independence of the integrand
    if n <= 6:
        for (i, j) in itertools.combinations(range(1, n + 1), 2):
            def Bm(a, b):
                if a == b:
                    return F(0)
                if (a, b) in ((i, j), (j, i)):
                    return 1 / (z[a - 1] - z[b - 1])
                if a in (i, j) or b in (i, j):
                    return F(0)
                return -A(a, b)

            def Psi(a, b):
                if a <= n and b <= n:
                    return A(a, b)
                if a > n and b > n:
                    return Bm(a - n, b - n)
                return F(0)
            both = [a for a in range(1, 2 * n + 1) if a != i and a != j]
            lhs = (-1) ** (i + j) / (z[i - 1] - z[j - 1]) * pf(Psi, both)
            ok &= lhs == (-1) ** (n // 2) * vals[(i, j)] ** 2
            ok &= lhs == (-1) ** (n // 2) * value ** 2
            # --- 5: another deleted pair in the same Psi
            for (p, q) in itertools.combinations(range(1, n + 1), 2):
                rest_pq = [a for a in range(1, 2 * n + 1) if a != p and a != q]
                ok &= (-1) ** (p + q) / (z[p - 1] - z[q - 1]) * pf(Psi, rest_pq) == lhs
                psi_deletions += 1
out['reduced_pfaffian'] = red
out['psi_deleted_pairs_checked'] = psi_deletions
ok &= psi_deletions == 6 * 6 + 15 * 15

# --- 3: negative controls ----------------------------------------------------------------------
neg = {}
n = 6
z, kk, _ = scattering_solution(n)
# (a) other punctures: the scattering equations fail, conservation still holds
z_bad = [F(v) for v in rng.sample(range(11, 30), n)]
_, vals_bad = reduced(n, z_bad, kk)
neg['off_scattering_equations_distinct_values'] = len(set(vals_bad.values()))
ok &= len(set(vals_bad.values())) > 1
# (b) scattering equations without conservation: solve E_a = 0 only
while True:
    zz = rng.sample(range(-9, 10), n)
    pairs = list(itertools.combinations(range(n), 2))
    rows = [[(sp.Rational(1, zz[a] - zz[pq[1]]) if pq[0] == a else
              sp.Rational(1, zz[a] - zz[pq[0]]) if pq[1] == a else 0) for pq in pairs] for a in range(n)]
    null = sp.Matrix(rows).nullspace()
    sol = sum((rng.randint(-3, 3) * v for v in null), sp.zeros(len(pairs), 1))
    kk2 = [[F(0)] * n for _ in range(n)]
    for t, (a, b) in enumerate(pairs):
        kk2[a][b] = kk2[b][a] = frac(sol[t])
    if any(sum(kk2[a][b] for b in range(n) if b != a) != 0 for a in range(n)):
        break
_, vals2 = reduced(n, [F(v) for v in zz], kk2)
neg['without_conservation_distinct_values'] = len(set(vals2.values()))
ok &= len(set(vals2.values())) > 1
# (c) minor identity with y outside the kernel
Mf, ker = random_antisymmetric_with_kernel(6, 2)
y_bad = [F(rng.randint(1, 5)) for _ in range(6)]
good_bad, _ = minor_identity_holds(6, Mf, ker[0], y_bad)
neg['minor_identity_with_vector_outside_kernel'] = good_bad
ok &= not good_bad
out['negative'] = neg

out['pass'] = bool(ok)
json.dump(out, open('check_23_reduced_pfaffian.json', 'w'), indent=1, sort_keys=True)
print('check_23_reduced_pfaffian:', 'PASS' if ok else 'FAIL', out)
sys.exit(0 if ok else 1)
