
"""part 4: one-singlet source amplitudes. Cyclic word of 2m pions; the unique
source vertex has r even >= 4 legs, each an odd-length consecutive block."""
from gen_part3 import *

def cyclic_block_starts(n):
    """sets of block-start positions (indices 0..n-1) with all cyclic gaps odd, >=4 blocks"""
    for r in range(4, n+1, 2):
        for S in itertools.combinations(range(n), r):
            gaps = [S[i+1]-S[i] for i in range(r-1)] + [S[0]+n-S[-1]]
            if all(g%2==1 for g in gaps): yield S, gaps

def blocks_of(word, S, gaps):
    n=len(word); out=[]
    for s,g in zip(S,gaps):
        out.append(tuple(word[(s+i)%n] for i in range(g)))
    return out

def V_phi(ts):
    """paper eq:odd-gap-vertex evaluated on r leg charges (independently re-derived from the operator)"""
    r=len(ts); tot=Fr(0)
    for c in itertools.combinations(range(r),4):
        gaps=[c[1]-c[0],c[2]-c[1],c[3]-c[2],c[0]+r-c[3]]
        if all(g%2==1 for g in gaps):
            tot += ts[c[0]]*ts[c[1]]*ts[c[2]]*ts[c[3]]
    return (-1)**(r//2-2)*tot/12

def W_phi(ts, sp, ws=(Fr(1,12),Fr(1,12),Fr(1,6))):
    r=len(ts)
    tX=[t for t,s in zip(ts,sp) if s==+1]; tB=[t for t,s in zip(ts,sp) if s==-1]
    if r==4: return ws[0]*ts[0]*ts[1]*ts[2]*ts[3]
    if r==6: return ws[1]*tX[0]*tX[1]*tX[2]*sum(tB)
    if r==8: return ws[2]*tX[0]*tX[1]*tX[2]*tX[3]
    return Fr(0)

def source_amp_cayley(kin, word):
    C = Cayley(kin); tot=Fr(0)
    for S,g in cyclic_block_starts(len(word)):
        bl = blocks_of(word,S,g)
        prod = V_phi([kin.tB(b) for b in bl])
        for b in bl: prod *= C.J(b)
        tot += prod
    return tot

def source_amp_qtds(kin, word, pol, ws=(Fr(1,12),Fr(1,12),Fr(1,6))):
    Q = QTDS(kin,pol); tot=Fr(0)
    for S,g in cyclic_block_starts(len(word)):
        bl = blocks_of(word,S,g)
        prod = W_phi([kin.tB(b) for b in bl], [pol[b[0]] for b in bl], ws)
        if prod == 0: continue
        for b in bl: prod *= Q.J(b)
        tot += prod
    return tot
