"""Check the leading kernel and separated gap sum on fresh, high-rank Gram data.

Run with `python -B leading_gap_sympy.py`. Gram matrices are built directly in
the unrestricted invariant chart. The Cayley recursion and the signed row are
constructed by ordered partitions and monotone lists, without project input.
"""

from functools import cache
from itertools import combinations
import json
import platform

import sympy as sp

from phase_soft_sympy import insertion_word, partitions


def high_rank_check(n):
    hard = tuple(range(1,n-1))
    hard_pairs = list(combinations(hard,2))
    # Use separated place values to avoid accidental linear channel zeros.
    s = {pair: 3**index for index,pair in enumerate(hard_pairs)}
    last_pair = hard_pairs[-1]
    s[last_pair] -= sum(s.values())

    def sij(i,j):
        if i == j:
            return 0
        return s.get(tuple(sorted((i,j))), 0)

    charge = {i:-sp.Rational(sum(sij(i,j) for j in hard),2) for i in hard}
    s.update({(i,j):charge[i] for i in hard for j in (n-1,n)})
    for i in range(1,n+1):
        assert sum(sij(i,j) for j in range(1,n+1))==0
    mixed = sp.Matrix([[sij(i,j) if i in hard and j in hard else
                        2*charge.get(i,charge.get(j,0)) for j in range(1,n)] for i in range(1,n)])
    assert mixed.rank() == len(hard)

    @cache
    def square(word):
        return sum(sij(i,j) for i,j in combinations(word,2))

    used_channels = set()

    @cache
    def current(word):
        if len(word)==1:
            return sp.S.One
        prop = square(word)
        assert prop != 0, (n,word)
        used_channels.add(tuple(sorted(word)))
        return -numerator(word)/prop

    @cache
    def numerator(word):
        return sum((-1)**((len(p)-1)//2)*square(sum(p[::2],()))*sp.prod(current(block) for block in p)
                   for p in partitions(word) if len(p)>=3)

    def amplitude(word):
        return numerator(word[:-1])

    leading_terms = []
    for ell in hard[1:]:
        lower = tuple(range(2,ell))
        upper = tuple(range(n-2,ell,-1))
        for slots in combinations(range(len(lower)+len(upper)),len(lower)):
            low_iter, up_iter = iter(lower),iter(upper)
            interlaced = tuple(next(low_iter) if t in slots else next(up_iter)
                               for t in range(len(lower)+len(upper)))
            leading_terms.append((-1)**ell*charge[ell]*amplitude((1,)+interlaced+(ell,n-1,n)))
    leading = 2*sum(leading_terms)
    assert leading==0
    omitted = 2*(sum(leading_terms)-leading_terms[0])
    assert omitted!=0

    gaps = tuple(range(1,len(hard)+1))
    e = {}
    for p,r in combinations(gaps,2):
        q = sum(charge[j] for j in range(p+1,r+1))
        e[p,r] = q*amplitude(insertion_word(hard,p,n-1,r,n))
        e[r,p] = -e[p,r]
    row_residuals = [sum(e.get((p,r),0) for r in gaps) for p in gaps]
    assert all(residual==0 for residual in row_residuals), row_residuals
    total = sum(e[p,r] for p,r in combinations(gaps,2))
    divider_residuals = [total-sum(e[p,r] for p,r in combinations(gaps,2) if r<=d or d<p)
                         for d in gaps[:-1]]
    assert all(residual==0 for residual in divider_residuals)
    return {"n":n,"mixed_gram_rank":mixed.rank(),"nonzero_odd_channels":len(used_channels),
            "leading_terms":len(leading_terms),"H1C_residual":str(leading),
            "gap_leading_residuals":[str(v) for v in row_residuals],
            "divider_leading_residuals":[str(v) for v in divider_residuals],
            "omit_first_H1_term_residual":str(omitted)}


if __name__ == "__main__":
    print(json.dumps({"run_id":"phase-soft-leading-sympy-002", "python":platform.python_version(),
                      "sympy":sp.__version__, "results":[high_rank_check(n) for n in (8,10)]},indent=2))
