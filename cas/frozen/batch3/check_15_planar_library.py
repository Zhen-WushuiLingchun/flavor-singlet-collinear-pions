"""Group 4 on the library's own planar trees (library commit 68f19f1).

Mirrors, definition by definition,
  PlanarTreeCore20261015:        PlanarTree / PlanarForest, leafWord, forestWord, childWords, Admissible
  PlanarTreeEnumeration20261015: forestChoices, enumerateTrees, completeTrees
  PlanarTreeWeights20261015:     treeWeight, forestWeight, rootWeight, treeSum, rootSum
and the new definition  PlanarTrees.blocks  of the frozen text.

Checks, in exact arithmetic:
  * TreeExpansionContract:  curr = treeSum,  amplitude = rootSum of the word without its last letter
    (n = 4, 6, 8, 10; all infixes; one point with a vanishing channel); tree counts 1, 4, 21, 126;
    fuel independence of the enumeration;
  * CrossingContract on EVERY planar tree, not only the admissible ones: all trees whose nodes have
    at least two children on words of 1..7 letters (counts 1, 1, 3, 11, 45, 197, 903): blocks are
    infixes, pairwise nested or disjoint, and crossing sets are never both cuts;
  * the admissible trees have pairwise different blocks of odd length >= 3;
  * the paper's case I + {a}, I + {b} on all planar trees, for every size of I, including |I| = 1;
  * controls: a unary node repeats a block; the nested set {b} + I + {a} does occur with I + {a}.
"""
import itertools
import json
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, '.')
from b3_lib import *  # noqa: E402,F401

rng = random.Random(2026112705)
ok = True
out = {}

# ---- mirror of the library ------------------------------------------------------------------------
# a tree is ('leaf', a) or ('node', [trees]); a forest is the list of trees of a node


def leaf_word(t):
    return [t[1]] if t[0] == 'leaf' else forest_word(t[1])


def forest_word(f):
    return [a for t in f for a in leaf_word(t)]


def child_words(f):
    return [leaf_word(t) for t in f]


def admissible(t):
    if t[0] == 'leaf':
        return True
    f = t[1]
    return len(f) % 2 == 1 and len(f) >= 3 and all(admissible(c) for c in f)


def forest_choices(buckets):
    if not buckets:
        return [[]]
    return [[t] + rest for t in buckets[0] for rest in forest_choices(buckets[1:])]


def enumerate_trees(fuel, w):
    if fuel == 0:
        return []
    if len(w) == 1:
        return [('leaf', a) for a in w]
    res = []
    for p in odd_splits(w):
        for f in forest_choices([enumerate_trees(fuel - 1, b) for b in p]):
            res.append(('node', f))
    return res


def complete_trees(w):
    return enumerate_trees(len(w), list(w))


def tree_weight(V, P, t):
    if t[0] == 'leaf':
        return F(1)
    f = t[1]
    return P(forest_word(f)) * V(child_words(f)) * forest_weight(V, P, f)


def forest_weight(V, P, f):
    acc = F(1)
    for t in f:
        acc = acc * tree_weight(V, P, t)
    return acc


def root_weight(V, P, t):
    if t[0] == 'leaf':
        return F(0)
    f = t[1]
    return V(child_words(f)) * forest_weight(V, P, f)


def blocks(t):
    """PlanarTrees.blocks: the leaf word of every internal node"""
    if t[0] == 'leaf':
        return []
    return [forest_word(t[1])] + [X for c in t[1] for X in blocks(c)]


def is_infix(X, w):
    return any(list(w[a:a + len(X)]) == list(X) for a in range(len(w) - len(X) + 1))


def laminar_lists(bl):
    sets = [frozenset(X) for X in bl]
    return all(a <= b or b <= a or not (a & b) for a, b in itertools.combinations(sets, 2))


def cut_sets(W, bl):
    full = frozenset(W)
    c = set()
    for X in bl:
        c.add(frozenset(X))
        c.add(full - frozenset(X))
    return c


def crossing(S, T, full):
    return bool(S & T) and bool(S - T) and bool(T - S) and (S | T) != full


# ---- TreeExpansionContract --------------------------------------------------------------------------
exp = []
counts = {}
for n in (4, 6, 8, 10):
    W = list(range(1, n + 1))
    s = random_table(n, rng)
    cay = Cayley(gram_fn(s), table_momenta(n))
    V = lambda p, cay=cay: cay.vertex(p)                       # noqa: E731
    P = lambda X, cay=cay: -1 * inv(cay.prop(X))               # noqa: E731
    trees = complete_trees(W[:-1])
    counts[n] = len(trees)
    good = sum(root_weight(V, P, t) for t in trees) == cay.amplitude(W)
    for a in range(n - 1):
        for b in range(a + 1, n):
            w = W[a:b]
            good &= (sum(tree_weight(V, P, t) for t in complete_trees(w)) == cay.curr(w))
    good &= all(admissible(t) and leaf_word(t) == W[:-1] for t in trees)
    exp.append({'n': n, 'trees': len(trees), 'pass': bool(good)})
    ok &= good
out['expansion'] = exp
ok &= ([counts[n] for n in (4, 6, 8, 10)] == [1, 4, 21, 126])
# words of length 0, 1 and an even word: the two sides agree as well
cay = Cayley(gram_fn(random_table(6, rng)), table_momenta(6))
V = lambda p: cay.vertex(p)                                    # noqa: E731
P = lambda X: -1 * inv(cay.prop(X))                            # noqa: E731
small = {}
for w in ([], [2], [1, 2], [1, 2, 3, 4]):
    lhs = cay.curr(w) if w else F(0)                           # curr of the empty word: fuel 0 gives 0
    rhs = sum(tree_weight(V, P, t) for t in complete_trees(w))
    small[str(w)] = [str(lhs), str(rhs)]
    ok &= (lhs == rhs)
out['small_words'] = small
# fuel independence
w = list(range(1, 8))
ok &= (enumerate_trees(7, w) == enumerate_trees(10, w))
out['fuel_independent'] = enumerate_trees(7, w) == enumerate_trees(10, w)
# a point with s_123 = 0
n = 8
W = list(range(1, n + 1))
s = random_table(n, rng)
s[(1, 2)] = -(s[(1, 3)] + s[(2, 3)])
s[(6, 7)] -= sum(s.values())
cay = Cayley(gram_fn(s), table_momenta(n))
V = lambda p: cay.vertex(p)                                    # noqa: E731
P = lambda X: -1 * inv(cay.prop(X))                            # noqa: E731
tot = sum(root_weight(V, P, t) for t in complete_trees(W[:-1]))
out['totalised_point'] = {'s123': str(cay.prop([1, 2, 3])), 'rootSum': str(tot), 'amplitude': str(cay.amplitude(W))}
ok &= (cay.prop([1, 2, 3]) == 0 and tot == cay.amplitude(W))
print('expansion:', exp, 'counts', counts)

# admissible trees: blocks pairwise different, odd, >= 3
adm = {}
for n in (4, 6, 8, 10):
    W = list(range(1, n + 1))
    trees = complete_trees(W[:-1])
    good = True
    for t in trees:
        bl = blocks(t)
        good &= len({tuple(X) for X in bl}) == len(bl)
        good &= all(len(X) % 2 == 1 and len(X) >= 3 for X in bl)
        good &= bl[0] == W[:-1]
    adm[n] = bool(good)
    ok &= good
out['admissible_blocks'] = adm


# ---- every planar tree ------------------------------------------------------------------------------
def compositions(w, parts):
    """ordered partitions of the word w into `parts` nonempty consecutive blocks"""
    m = len(w)
    for cutpts in itertools.combinations(range(1, m), parts - 1):
        idx = (0,) + cutpts + (m,)
        yield [w[idx[r]:idx[r + 1]] for r in range(parts)]


_memo = {}


def all_trees(w):
    """all planar trees with leaf word w in which every node has at least two children"""
    key = tuple(w)
    if key in _memo:
        return _memo[key]
    if len(w) == 1:
        res = [('leaf', w[0])]
    else:
        res = []
        for parts in range(2, len(w) + 1):
            for p in compositions(list(w), parts):
                for f in forest_choices([all_trees(b) for b in p]):
                    res.append(('node', f))
    _memo[key] = res
    return res


gen = []
for m in range(1, 8):
    W = list(range(1, m + 2))                     # m letters and the root letter m + 1
    full = frozenset(W)
    trees = all_trees(W[:-1])
    good = True
    viol = 0
    for t in trees:
        bl = blocks(t)
        good &= all(is_infix(X, W[:-1]) for X in bl) and laminar_lists(bl)
        cs = list(cut_sets(W, bl))
        viol += sum(1 for S, T in itertools.combinations(cs, 2) if crossing(S, T, full))
    exhaustive = None
    if m <= 5:
        subsets = [frozenset(c) for r in range(1, m + 1) for c in itertools.combinations(W, r)]
        pairs = [(S, T) for S, T in itertools.combinations(subsets, 2) if crossing(S, T, full)]
        bad = 0
        for t in trees:
            cs = cut_sets(W, blocks(t))
            bad += sum(1 for S, T in pairs if S in cs and T in cs)
        exhaustive = {'crossing_pairs': len(pairs), 'violations': bad}
        good &= (bad == 0)
    gen.append({'letters': m, 'trees': len(trees), 'pass': bool(good and viol == 0), 'exhaustive': exhaustive})
    ok &= good and viol == 0
out['all_planar_trees'] = gen
ok &= ([g['trees'] for g in gen] == [1, 1, 3, 11, 45, 197, 903])
print('all planar trees:', [(g['letters'], g['trees'], g['pass']) for g in gen])

# the paper's case on all planar trees: word (b, I, a, J), root appended
paper = []
for (lenI, lenJ) in ((1, 1), (1, 3), (2, 2), (3, 1), (2, 3), (3, 2), (4, 1)):
    a_lab, b_lab, root = 91, 92, 99
    I = list(range(1, lenI + 1))
    J = list(range(lenI + 1, lenI + lenJ + 1))
    W = [b_lab] + I + [a_lab] + J + [root]
    Sa, Sb = frozenset(I + [a_lab]), frozenset(I + [b_lab])
    Sab = frozenset(I + [a_lab, b_lab])
    na = nb = nab = nested = 0
    for t in all_trees(W[:-1]):
        cs = cut_sets(W, blocks(t))
        na += Sa in cs
        nb += Sb in cs
        nab += (Sa in cs and Sb in cs)
        nested += (Sa in cs and Sab in cs)
    paper.append({'lenI': lenI, 'lenJ': lenJ, 'with_Ia': na, 'with_Ib': nb, 'with_both': nab,
                  'with_Ia_and_Iab': nested})
    ok &= (na > 0 and nb > 0 and nab == 0 and nested > 0)
out['paper_case_all_trees'] = paper
print('paper case:', [(p['lenI'], p['lenJ'], p['with_Ia'], p['with_Ib'], p['with_both'], p['with_Ia_and_Iab']) for p in paper])

# controls
unary = ('node', [('node', [('leaf', 1), ('leaf', 2)])])
bl = blocks(unary)
out['controls'] = {'unary_node_blocks': bl, 'unary_node_blocks_distinct': len({tuple(X) for X in bl}) == len(bl),
                   'unary_node_admissible': admissible(unary)}
ok &= (bl == [[1, 2], [1, 2]] and not admissible(unary))
# a binary tree is planar but not admissible; its blocks are still laminar
binary = ('node', [('node', [('leaf', 1), ('leaf', 2)]), ('leaf', 3)])
out['controls']['binary_tree'] = {'admissible': admissible(binary), 'blocks': blocks(binary),
                                  'laminar': laminar_lists(blocks(binary))}
ok &= (not admissible(binary) and laminar_lists(blocks(binary)))

json.dump({'pass': bool(ok), **out}, open('check_15_planar_library.json', 'w'), indent=1)
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
