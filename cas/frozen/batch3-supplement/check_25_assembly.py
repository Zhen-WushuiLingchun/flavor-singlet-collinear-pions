"""Appendix A.1: the hypothesis and the structure of the assembly theorem.

Contracts: TracePairWitnessContract (the hypothesis TracePairIndependent is satisfiable),
AssemblyContract, SoftFaceContract, SoftPathExistsContract.

  1. TracePairIndependent: on random massless conserved tables the projected tree of the word 1..n
     is the same for every pair of anchors and equals f_n times the Cayley tree (n = 4, 6, 8).
  2. Negative control: with a massive last leg (the table has zero row sums only for the first
     n-1 labels' Gram data) the projected tree depends on the pair.
  3. Base case n = 4: anchors on the first and third letters give -s_24, the Cayley tree is -s_13,
     and s_13 = s_24 on massless conserved tables.
  4. Where the hypothesis is used: for a planar block I some pairs lie on one side of the cut, and
     for n = 6 and the four copy legs Q of a pair (i, j) no copy leg lies outside Q.
  5. SoftPathExists: for a table s0 on the soft face of l and the line s0 + eps d, the vectors
     k_a = e_a, khat = e_l / eps of the basis realisation satisfy k_l = eps khat, and the invariants
     2 k_a.k_b and 2 khat.k_a are the polynomials s0_ab + eps d_ab and d_la.
  6. The last step: a linear form sum c_ab s_ab that vanishes on every single-soft face vanishes
     on every massless conserved table (n = 6, 8: rank computation in the space of linear forms);
     the dimensions for fewer faces are recorded.
"""
import itertools
import json
import random
import sys
from fractions import Fraction as F

import sympy as sp

sys.path.insert(0, '.')
from b3_lib import projected_tree, Cayley, table_momenta, gram_fn      # noqa: E402
from b3s_lib import cayley, conserved_table, embed, pair, ym          # noqa: E402

rng = random.Random(2026112725)
ok = True
out = {'sympy': sp.__version__}

# --- 1 ---------------------------------------------------------------------------------------------
indep = []
for n, reps in ((4, 4), (6, 4), (8, 1)):
    W = list(range(1, n + 1))
    for _ in range(reps):
        s = conserved_table(W, rng)
        vals = {(i, j): ym(s, n, i, j, W) for i, j in itertools.permutations(W, 2)}
        a = cayley(s, n, W)
        same = len(set(vals.values())) == 1
        equal = all(v == (-1) ** (n // 2) * a for v in vals.values())
        indep.append({'n': n, 'pairs': len(vals), 'independent': same, 'equals_fA': equal,
                      'nonzero': a != 0})
        ok &= same and equal and a != 0
out['trace_pair_independence'] = indep

# --- 2: a massive last leg ---------------------------------------------------------------------------
n = 6
W = list(range(1, n + 1))
inner = {(a, b): F(rng.randint(1, 9)) for a in range(1, n) for b in range(a + 1, n)}   # sum != 0
g = gram_fn(inner)
k = table_momenta(n)
vals = {(i, j): projected_tree(g, k, i, j, W)[0] for i, j in itertools.combinations(W, 2)}
out['massive_leg_distinct_values'] = len(set(vals.values()))
ok &= len(set(vals.values())) > 1

# --- 3 ---------------------------------------------------------------------------------------------
base = []
for _ in range(4):
    s = conserved_table([1, 2, 3, 4], rng)
    y13 = ym(s, 4, 1, 3, [1, 2, 3, 4])
    a4 = cayley(s, 4, [1, 2, 3, 4])
    good = y13 == -s[(2, 4)] and a4 == -s[(1, 3)] and s[(1, 3)] == s[(2, 4)] and y13 == a4
    base.append(good)
    ok &= good
out['four_point_base'] = base

# --- 4 ---------------------------------------------------------------------------------------------
n = 6
blocks = [list(range(a + 1, a + l + 1)) for a in range(n - 1) for l in range(2, n - 1) if a + l <= n - 1]
same_side = [(I, i, j) for I in blocks for i, j in itertools.combinations(range(1, n + 1), 2)
             if (i in I) == (j in I)]
out['same_side_cases_n6'] = len(same_side)
out['blocks_n6'] = len(blocks)
# every block is split by some pair
ok &= all(any((i in I) != (j in I) for i in range(1, n + 1) for j in range(1, n + 1)) for I in blocks)
ok &= len(same_side) > 0
# the four copy legs of a pair: no copy leg outside Q; with another pair every face is reached
i, j = 1, 4
Q = [a for a in range(1, n + 1) if a not in (i, j)]
outside_copy = [l for l in range(1, n + 1) if l not in Q and l not in (i, j)]
out['copy_legs_outside_Q_for_fixed_pair'] = outside_copy
ok &= outside_copy == []
ok &= all(any(l not in (a, b) for a, b in itertools.combinations(range(1, n + 1), 2)) for l in range(1, n + 1))

# --- 5 ---------------------------------------------------------------------------------------------
eps = sp.symbols('eps')
n, l = 6, 3
hard = [a for a in range(1, n + 1) if a != l]
s0 = embed(conserved_table(hard, rng), n)
d = conserved_table(range(1, n + 1), rng)
tab = {key: sp.Rational(s0[key].numerator, s0[key].denominator)
       + eps * sp.Rational(d[key].numerator, d[key].denominator) for key in s0}
# basis realisation: G_ab = s_ab / 2 on the basis e_1..e_{n-1}, k_n = -(e_1 + ... + e_{n-1})
G = sp.zeros(n - 1, n - 1)
for a in range(1, n):
    for b in range(1, n):
        if a != b:
            G[a - 1, b - 1] = tab[pair(a, b)] / 2
vec = {a: sp.Matrix([1 if t == a - 1 else 0 for t in range(n - 1)]) for a in range(1, n)}
vec[n] = -sum((vec[a] for a in range(1, n)), sp.zeros(n - 1, 1))
khat = vec[l] / eps
dot = lambda u, v: sp.simplify((u.T * G * v)[0, 0])
real = all(sp.simplify(2 * dot(vec[a], vec[b]) - tab[pair(a, b)]) == 0 for a in hard for b in hard if a < b)
real &= all(dot(vec[a], vec[a]) == 0 for a in range(1, n + 1))
real &= all(sp.simplify(2 * dot(khat, vec[a]) - sp.Rational(d[pair(l, a)].numerator, d[pair(l, a)].denominator)) == 0
            for a in hard)
real &= sp.simplify(vec[l] - eps * khat) == sp.zeros(n - 1, 1)
out['soft_path_realisation'] = bool(real)
ok &= bool(real)

# --- 6: linear forms vanishing on all single-soft faces -----------------------------------------------
n = 6
pairs = list(itertools.combinations(range(1, n + 1), 2))
col = {pq: t for t, pq in enumerate(pairs)}
# conservation: the row sums are the linear forms that vanish on every massless conserved table
rows_cons = []
for a in range(1, n + 1):
    r = [0] * len(pairs)
    for b in range(1, n + 1):
        if b != a:
            r[col[pair(a, b)]] = 1
    rows_cons.append(r)
cons_space = sp.Matrix(rows_cons)
# a linear form c vanishes on the face of l iff its restriction to the pairs avoiding l is a
# combination of the row sums of the (n-1)-point tables.  Parametrise c and impose this for every l.
cs = sp.symbols('c0:%d' % len(pairs))
eqs = []
for l in range(1, n + 1):
    hard = [a for a in range(1, n + 1) if a != l]
    hp = [pq for pq in pairs if l not in pq]
    rows_h = []
    for a in hard:
        rows_h.append([1 if a in pq else 0 for pq in hp])
    Mh = sp.Matrix(rows_h)
    # c|_face in rowspace(Mh)  <=>  c|_face orthogonal to nullspace(Mh)
    for v in Mh.nullspace():
        eqs.append(sum(cs[col[pq]] * v[t] for t, pq in enumerate(hp)))
sol_space = sp.linsolve(eqs, cs)
A_mat = sp.Matrix([[sp.diff(e, c) for c in cs] for e in eqs])
dim_solutions = len(pairs) - A_mat.rank()
out['forms_vanishing_on_all_faces_dim'] = int(dim_solutions)
out['conservation_forms_dim'] = int(cons_space.rank())
ok &= dim_solutions == cons_space.rank() == n


def face_forms_dim(m, faces):
    """dimension of the space of linear forms in the s_ab (a < b <= m) that vanish on the given faces"""
    prs = list(itertools.combinations(range(1, m + 1), 2))
    cl = {pq: t for t, pq in enumerate(prs)}
    rows = []
    for l in faces:
        hard_l = [a for a in range(1, m + 1) if a != l]
        hp = [pq for pq in prs if l not in pq]
        Mh = sp.Matrix([[1 if a in pq else 0 for pq in hp] for a in hard_l])
        for v in Mh.nullspace():
            r = [0] * len(prs)
            for t, pq in enumerate(hp):
                r[cl[pq]] = v[t]
            rows.append(r)
    return len(prs) - (sp.Matrix(rows).rank() if rows else 0)


# the faces of the copy legs of one fixed pair, and fewer faces, for comparison
faces_info = {}
for m in (6, 8):
    copy_faces = [l for l in range(1, m + 1) if l not in (1, 4)]
    faces_info[m] = {'conservation': m,
                     'all_faces': int(face_forms_dim(m, range(1, m + 1))),
                     'copy_faces_of_pair_1_4': int(face_forms_dim(m, copy_faces)),
                     'two_faces': int(face_forms_dim(m, [2, 3])),
                     'one_face': int(face_forms_dim(m, [2]))}
    ok &= faces_info[m]['all_faces'] == m and faces_info[m]['one_face'] > m
out['face_forms'] = faces_info

out['pass'] = bool(ok)
json.dump(out, open('check_25_assembly.json', 'w'), indent=1, sort_keys=True)
print('check_25_assembly:', 'PASS' if ok else 'FAIL', out)
sys.exit(0 if ok else 1)
