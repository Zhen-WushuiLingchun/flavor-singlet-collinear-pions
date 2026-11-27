"""Group 4: SameChannelContract, TreeExpansionContract, CrossingContract.

The Cayley current is expanded into terms; a term is a family of blocks (the propagators) and a
coefficient (the product of the vertices).  The script checks, in exact arithmetic,

  * the expansion reproduces CayleyTrees.curr and CayleyTrees.amplitude (n = 4, 6, 8, 10),
    also at a point where a channel vanishes (the identity is one of totalised expressions);
  * the number of terms is 1, 4, 21, 126 (dissections of an n-gon into even polygons);
  * every family consists of infixes of the word and is laminar;
  * two crossing sets are never both cuts of one term, complements being identified;
  * the paper's case: I + {a} and I + {b} with a, b on the two ends of the block I;
  * controls: nested sets and disjoint sets do occur together; without the complement
    identification the statement about J + {b} would be missed; unequal momenta of a and b
    give different invariants.
"""
import itertools
import json
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, '.')
from b3_lib import *  # noqa: E402,F401

rng = random.Random(2026112702)
ok = True
out = {}


def terms(cay, w):
    """PlanarTrees.terms: list of (family, coefficient) for the current of the word w."""
    w = tuple(w)
    if len(w) == 1:
        return [((), F(1))]
    res = []
    for p in odd_splits(w):
        v = cay.vertex(p)
        for combo in itertools.product(*[terms(cay, b) for b in p]):
            fam = (w,) + tuple(X for c in combo for X in c[0])
            co = v
            for c in combo:
                co = co * c[1]
            res.append((fam, co))
    return res


def amp_terms(cay, W):
    """PlanarTrees.ampTerms: the same for the amplitude; the full word W.dropLast is no propagator."""
    w = tuple(W[:-1])
    res = []
    for p in odd_splits(w):
        v = cay.vertex(p)
        for combo in itertools.product(*[terms(cay, b) for b in p]):
            fam = tuple(X for c in combo for X in c[0])
            co = v
            for c in combo:
                co = co * c[1]
            res.append((fam, co))
    return res


def weight(cay, t):
    fam, co = t
    for X in fam:
        co = co * (-1 * inv(cay.prop(X)))
    return co


def is_infix(X, w):
    return any(tuple(w[a:a + len(X)]) == tuple(X) for a in range(len(w) - len(X) + 1))


def laminar(fam):
    sets = [frozenset(X) for X in fam]
    return all(a <= b or b <= a or not (a & b) for a, b in itertools.combinations(sets, 2))


def cuts(W, fam):
    full = frozenset(W)
    c = set()
    for X in fam:
        c.add(frozenset(X))
        c.add(full - frozenset(X))
    return c


def crossing(S, T, full):
    return bool(S & T) and bool(S - T) and bool(T - S) and (S | T) != full


# ---- the expansion ------------------------------------------------------------------------
exp = []
counts = {}
for n in (4, 6, 8, 10):
    W = list(range(1, n + 1))
    s = random_table(n, rng)
    cay = Cayley(gram_fn(s), table_momenta(n))
    at = amp_terms(cay, W)
    counts[n] = len(at)
    total = sum(weight(cay, t) for t in at)
    direct = cay.amplitude(W)
    good = (total == direct)
    # currents of all odd infixes
    for a in range(n - 1):
        for b in range(a + 1, n):
            w = W[a:b]
            good &= (sum(weight(cay, t) for t in terms(cay, w)) == cay.curr(w))
    exp.append({'n': n, 'terms': len(at), 'amplitude': str(direct), 'pass': good})
    ok &= good
    # structure of the families
    full = frozenset(W)
    for fam, _ in at:
        ok &= all(is_infix(X, W[:-1]) and 3 <= len(X) <= n - 3 and len(X) % 2 == 1 for X in fam)
        ok &= laminar(fam)
        cs = cuts(W, fam)
        ok &= not any(crossing(S, T, full) for S, T in itertools.combinations(cs, 2))
out['expansion'] = exp
out['term_counts'] = counts
ok &= ([counts[n] for n in (4, 6, 8, 10)] == [1, 4, 21, 126])
print('terms:', counts, ' expansion equal to curr/amplitude:', all(e['pass'] for e in exp))

# the identity holds for the totalised expressions: a point with a vanishing three-particle channel
n = 8
W = list(range(1, n + 1))
s = random_table(n, rng)
s[(1, 2)] = -(s[(1, 3)] + s[(2, 3)])            # s_123 = 0
s[(6, 7)] -= sum(s.values())
cay = Cayley(gram_fn(s), table_momenta(n))
tot = sum(weight(cay, t) for t in amp_terms(cay, W))
out['totalised_point'] = {'s123': str(cay.prop((1, 2, 3))), 'sum': str(tot), 'amplitude': str(cay.amplitude(W))}
ok &= (cay.prop((1, 2, 3)) == 0 and tot == cay.amplitude(W))

# an exhaustive version of the crossing statement at n = 8: all pairs of subsets
n = 8
W = list(range(1, n + 1))
full = frozenset(W)
subsets = [frozenset(c) for r in range(1, n) for c in itertools.combinations(W, r)]
cross_pairs = [(S, T) for S, T in itertools.combinations(subsets, 2) if crossing(S, T, full)]
cay = Cayley(gram_fn(random_table(n, rng)), table_momenta(n))
viol = 0
both_cut_noncrossing = 0
for fam, _ in amp_terms(cay, W):
    cs = cuts(W, fam)
    viol += sum(1 for S, T in cross_pairs if S in cs and T in cs)
    both_cut_noncrossing += sum(1 for S, T in itertools.combinations(cs, 2))
out['exhaustive_n8'] = {'crossing_pairs': len(cross_pairs), 'violations': viol,
                        'pairs_of_cuts_seen': both_cut_noncrossing}
ok &= (viol == 0 and both_cut_noncrossing > 0)
print('n = 8: %d crossing pairs of subsets, violations %d' % (len(cross_pairs), viol))

# ---- the paper's case -----------------------------------------------------------------------
# word (b, I, a, J): I + {a} and {b} + I are both infixes; they cross as soon as J is not empty.
paper = []
for (lenI, lenJ) in ((2, 4), (4, 2), (2, 6), (4, 4), (6, 2)):
    n = lenI + lenJ + 2
    a_lab, b_lab = n - 1, n                       # labels of a and b
    I = list(range(1, lenI + 1))
    J = list(range(lenI + 1, lenI + lenJ + 1))
    W = [b_lab] + I + [a_lab] + J
    full = frozenset(W)
    Sa, Sb = frozenset(I + [a_lab]), frozenset(I + [b_lab])
    cay = Cayley(gram_fn(random_table(n, rng)), table_momenta(n))
    at = amp_terms(cay, W)
    na = sum(1 for fam, _ in at if Sa in cuts(W, fam))
    nb = sum(1 for fam, _ in at if Sb in cuts(W, fam))
    nab = sum(1 for fam, _ in at if Sa in cuts(W, fam) and Sb in cuts(W, fam))
    # the complements J + {b}, J + {a} are the same two edges
    nca = sum(1 for fam, _ in at if frozenset(J + [b_lab]) in cuts(W, fam))
    ncb = sum(1 for fam, _ in at if frozenset(J + [a_lab]) in cuts(W, fam))
    paper.append({'lenI': lenI, 'lenJ': lenJ, 'terms': len(at), 'with_Ia': na, 'with_Ib': nb,
                  'with_both': nab, 'with_Jb': nca, 'with_Ja': ncb})
    ok &= crossing(Sa, Sb, full) and na > 0 and nb > 0 and nab == 0 and nca == na and ncb == nb
out['paper_case'] = paper
print('paper case:', [(p['lenI'], p['lenJ'], p['with_Ia'], p['with_Ib'], p['with_both']) for p in paper])

# controls
n = 8
W = [8, 1, 2, 7, 3, 4, 5, 6]                      # (b, 1, 2, a, 3, 4, 5, 6)
cay = Cayley(gram_fn(random_table(n, rng)), table_momenta(n))
at = amp_terms(cay, W)
nested = (frozenset([1, 2, 7]), frozenset([8, 1, 2, 7, 3]))
disjoint = (frozenset([1, 2, 7]), frozenset([3, 4, 5]))
n_nested = sum(1 for fam, _ in at if all(S in cuts(W, fam) for S in nested))
n_disj = sum(1 for fam, _ in at if all(S in cuts(W, fam) for S in disjoint))
# J empty: the two sets are complementary up to the pair, their union is everything, no crossing
Wj = [6, 1, 2, 3, 4, 5]                           # (b, I, a) with J empty: a = 5, b = 6
fullj = frozenset(Wj)
Sa, Sb = frozenset([1, 2, 3, 4, 5]), frozenset([1, 2, 3, 4, 6])
out['controls'] = {'nested_both_cuts_terms': n_nested, 'disjoint_both_cuts_terms': n_disj,
                   'J_empty_crossing': crossing(Sa, Sb, fullj)}
ok &= (n_nested > 0 and n_disj > 0 and not crossing(Sa, Sb, fullj))
# without identifying complements: the block {b, 1, 2} of the word above is an edge of some term,
# its complement {7, 3, 4, 5, 6} is never a block (it contains the last letter)
blk_only = sum(1 for fam, _ in at if frozenset([7, 3, 4, 5, 6]) in {frozenset(X) for X in fam})
cut_cnt = sum(1 for fam, _ in at if frozenset([7, 3, 4, 5, 6]) in cuts(W, fam))
out['controls']['complement_as_block'] = blk_only
out['controls']['complement_as_cut'] = cut_cnt
ok &= (blk_only == 0 and cut_cnt > 0)
print('controls: nested %d, disjoint %d, complement as block %d / as cut %d' % (n_nested, n_disj, blk_only, cut_cnt))

# ---- same channel invariant at equal splitting ---------------------------------------------
sc = []
for trial in range(6):
    d = 6
    diag = [F(1), F(-1), F(1), F(-1), F(rng.randint(1, 4)), F(-rng.randint(1, 4))]
    g = lambda a, b, diag=diag: (diag[a] if a == b else None)   # noqa: E731
    KI = {a: F(rng.randint(-6, 6)) for a in range(d)}
    x = F(rng.randint(1, 5))
    q = {0: x, 1: x}                                # null
    KJ = vscale(-1, vsum([KI, q, q]))
    vals = [dot(g, v, v) for v in (vsum([KI, q]), vsum([KJ, q]))]
    good = (vals[0] == vals[1]) and dot(g, q, q) == 0
    sc.append({'s_Ia = s_Ib': str(vals[0]), 's_Jb = s_Ja': str(vals[1]), 'pass': good})
    ok &= good
out['same_channel'] = sc
# control: unequal splitting ka = x P, kb = (1 - x) P with x = 1/3
P = {0: F(6), 1: F(6)}
KI = {0: F(2), 1: F(-1), 2: F(3), 3: F(1), 4: F(2), 5: F(1)}
ka, kb = vscale(F(1, 3), P), vscale(F(2, 3), P)
diag = [F(1), F(-1), F(1), F(-1), F(2), F(-3)]
g = lambda a, b: (diag[a] if a == b else None)      # noqa: E731
va, vb = dot(g, vsum([KI, ka]), vsum([KI, ka])), dot(g, vsum([KI, kb]), vsum([KI, kb]))
out['same_channel_control_unequal'] = {'s_Ia': str(va), 's_Ib': str(vb)}
ok &= (va != vb)
print('same channel: %d points; unequal splitting gives %s and %s' % (len(sc), va, vb))

json.dump({'pass': bool(ok), **out}, open('check_11_planar_trees.json', 'w'), indent=1)
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
