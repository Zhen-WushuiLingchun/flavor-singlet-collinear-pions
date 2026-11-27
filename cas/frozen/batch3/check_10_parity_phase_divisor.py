"""Groups 1-3: ProjectedOddContract, CayleyOddContract, CutPhaseContract, HalfDivisorContract.

Exact rational arithmetic; fixed seed.  Each block prints what it checked; the JSON keeps the
witness values and the residuals of the negative controls.
"""
import json
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, '.')
from b3_lib import *  # noqa: E402,F401

rng = random.Random(2026112701)
ok = True
out = {}


def rand_vec(d):
    return {a: F(rng.randint(-7, 7)) for a in range(d)}


def rand_matrix_fn(d, symmetric):
    m = [[F(rng.randint(-5, 5)) for _ in range(d)] for _ in range(d)]
    if symmetric:
        m = [[m[min(a, b)][max(a, b)] for b in range(d)] for a in range(d)]
    return lambda a, b: m[a][b]


# ---- Group 1a: the projected tree of an odd word vanishes, with no hypothesis -------------
g1 = []
for n in (1, 3, 5, 7):
    for trial in range(6):
        d = rng.randint(2, 4)
        g = rand_matrix_fn(d, symmetric=(trial % 2 == 0))
        labels = list(range(1, n + 1))
        k = {r: rand_vec(d) for r in range(0, n + 3)}
        W = [rng.choice(labels) for _ in range(n)] if trial >= 4 else labels[:]   # repeated labels allowed
        i, j = rng.randint(0, n + 2), rng.randint(0, n + 2)                      # any i, j
        val, _ = projected_tree(g, k, i, j, W)
        g1.append({'n': n, 'W': W, 'i': i, 'j': j, 'symmetric': trial % 2 == 0, 'value': str(val)})
        ok &= (val == 0)
# table kinematics (massless, conserved) including points where channels vanish
for n in (5, 7):
    s = random_table(n, rng)
    s[(1, 2)] = F(0)                      # a vanishing two-particle channel: inv(0) = 0 is used
    s[(n - 2, n - 1)] -= sum(s.values())
    val, _ = projected_tree(gram_fn(s), table_momenta(n), 1, 3, list(range(1, n + 1)))
    g1.append({'n': n, 'table': True, 'value': str(val)})
    ok &= (val == 0)
out['projected_odd'] = g1
print('group 1a: %d odd words, all zero: %s' % (len(g1), all(x['value'] == '0' for x in g1)))

# even words are not zero (the parity matters)
ev = []
for n in (4, 6):
    s = random_table(n, rng)
    val, _ = projected_tree(gram_fn(s), table_momenta(n), 1, 3, list(range(1, n + 1)))
    ev.append({'n': n, 'value': str(val)})
    ok &= (val != 0)
out['projected_even_nonzero'] = ev

# negative control: one polarisation with a component along the momenta (n = 3)
d = 3
g = rand_matrix_fn(d, True)
k = {r: rand_vec(d) for r in (1, 2, 3)}
val_ctrl, _ = projected_tree(g, k, 1, 2, [1, 2, 3], pol={3: phys(rand_vec(d))})
val_proj, _ = projected_tree(g, k, 1, 2, [1, 2, 3])
out['control_physical_polarisation'] = {'projected': str(val_proj), 'with_physical_e3': str(val_ctrl)}
ok &= (val_proj == 0 and val_ctrl != 0)
print('control (one physical polarisation, n = 3):', val_ctrl)

# ---- Group 1b: the Cayley amplitude of an odd number of legs vanishes ----------------------
c1 = []
for n in (1, 3, 5, 7, 9):
    d = 4
    g = rand_matrix_fn(d, True)
    k = {r: rand_vec(d) for r in range(1, n + 1)}
    val = Cayley(g, k).amplitude(list(range(1, n + 1)))
    c1.append({'n': n, 'value': str(val)})
    ok &= (val == 0)
for n in (4, 6):
    s = random_table(n, rng)
    val = Cayley(gram_fn(s), table_momenta(n)).amplitude(list(range(1, n + 1)))
    c1.append({'n': n, 'value': str(val)})
    ok &= (val != 0)
out['cayley_parity'] = c1
print('group 1b:', [(x['n'], x['value']) for x in c1])

# ---- Group 2: f_n = - f_{nL} f_{nR},  nL + nR = n + 2 -----------------------------------------
def f(n):
    return (-1) ** (n // 2)


cnt = 0
for nL in range(0, 22, 2):
    for nR in range(0, 22, 2):
        if nL + nR >= 2:
            cnt += 1
            ok &= ((-1) ** ((nL + nR - 2) // 2) == -(f(nL) * f(nR)))
out['cut_phase'] = {'pairs_checked': cnt, 'witness': {'nL': 4, 'nR': 4, 'f6': f(6), 'minus_f4_f4': -(f(4) * f(4))}}
# controls: truncated subtraction at nL = nR = 0; odd nL, nR
lhs0 = (-1) ** (max(0 + 0 - 2, 0) // 2)
out['cut_phase']['control_zero_legs'] = {'lhs': lhs0, 'rhs': -(f(0) * f(0))}
ok &= (lhs0 != -(f(0) * f(0)))
lhs_odd = (-1) ** ((3 + 5 - 2) // 2)
out['cut_phase']['control_odd'] = {'nL': 3, 'nR': 5, 'lhs': lhs_odd, 'rhs': -(f(3) * f(5))}
ok &= (lhs_odd != -(f(3) * f(5)))
# the wrong relation nL + nR = n gives the opposite sign
out['cut_phase']['control_wrong_sum'] = {'f(8)': f(8), 'minus_f4_f4': -(f(4) * f(4))}
ok &= (f(8) != -(f(4) * f(4)))
print('group 2: %d pairs' % cnt)

# ---- Group 3: the half-parent divisor --------------------------------------------------------
def Bform(diag):
    return lambda a, b: (diag[a] if a == b else None)


def vec(xs):
    return {a: F(x) for a, x in enumerate(xs)}


def add(*vs):
    return vsum(vs)


hd = []
for trial in range(8):
    diag = [F(1), F(-1), F(rng.randint(1, 5)), F(-rng.randint(1, 5)), F(rng.randint(-3, 3))]
    g = Bform(diag)
    c2, c3 = diag[2], diag[3]
    # a null P: (x, y, 0, 0, w) with x^2 - y^2 + diag[4] w^2 = 0; take w = 0, y = x
    x = F(rng.randint(1, 6))
    P = vec([x, x if trial % 2 == 0 else -x, 0, 0, 0])
    KI = vec([rng.randint(-6, 6) for _ in range(5)])
    KJ = vscale(-1, add(KI, P))
    half = add(KI, vscale(F(1, 2), P))
    D = dot(g, half, half)
    sI, sJ = dot(g, KI, KI), dot(g, KJ, KJ)
    QI, QJ = dot(g, KI, P), dot(g, KJ, P)
    halfJ = add(KJ, vscale(F(1, 2), P))
    good = (D == (sI + sJ) / 2) and (D == sI + QI) and (QI == -QJ) and (dot(g, halfJ, halfJ) == D)
    ok &= good and dot(g, P, P) == 0
    hd.append({'D': str(D), 's_I': str(sI), 's_J': str(sJ), 'Q_I': str(QI), 'pass': good})
out['half_divisor'] = hd
print('group 3: %d points, D values %s' % (len(hd), [h['D'] for h in hd[:4]]))

# controls: P not null; unequal splitting x != 1/2
diag = [F(1), F(-1), F(2), F(-3), F(1)]
g = Bform(diag)
P = vec([3, 1, 0, 0, 0])                   # P^2 = 8
KI = vec([2, -1, 4, 1, 3])
KJ = vscale(-1, add(KI, P))
half = add(KI, vscale(F(1, 2), P))
res_nonnull = dot(g, half, half) - (dot(g, KI, KI) + dot(g, KJ, KJ)) / 2
out['half_divisor_control_nonnull'] = {'P2': str(dot(g, P, P)), 'residual': str(res_nonnull),
                                       'minus_P2_over_4': str(-dot(g, P, P) / 4)}
ok &= (res_nonnull == -dot(g, P, P) / 4 and res_nonnull != 0)
P = vec([3, 3, 0, 0, 0])
KJ = vscale(-1, add(KI, P))
third = add(KI, vscale(F(1, 3), P))
res_x = dot(g, third, third) - (dot(g, KI, KI) + dot(g, KJ, KJ)) / 2
out['half_divisor_control_unequal_split'] = {'x': '1/3', 'residual': str(res_x)}
ok &= (res_x != 0)
print('controls: P^2 != 0 residual', res_nonnull, '; x = 1/3 residual', res_x)

json.dump({'pass': bool(ok), **out}, open('check_10_parity_phase_divisor.json', 'w'), indent=1)
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
