
"""Kinematics and ordered Berends-Giele current recursions.
Conventions (project): stripped propagator -1/K^2; Cayley vertex from (1/2)Tr[dPi R dPi R]
with d->ik, i.e. V_r = (-1)^(r/2) sum_{i<j, j-i odd} K_i.K_j = (-1)^(r/2-1) (sum odd legs)^2;
QTDS vertex from Tr[dX B dX B]: V(X1 B2 X3 B4) = -2 K1.K3.  t_i = 2 P.k_i = -sum_j s_ij."""
from fractions import Fraction as Fr
import random, itertools, functools

class Kin:
    def __init__(self, n, seed, P2=Fr(0), lo=-9, hi=9):
        rng = random.Random(seed); self.n = n
        s = {}
        for i in range(1,n+1):
            for j in range(i+1,n+1):
                s[(i,j)] = Fr(rng.randint(lo,hi), rng.randint(1,4))
        tot = sum(s.values())
        s[(n-1,n)] += P2 - tot            # enforce (sum k)^2 = P^2
        self.s = s; self.P2 = P2
        self.t = {i: -sum(self.sij(i,j) for j in range(1,n+1) if j!=i) for i in range(1,n+1)}
    def sij(self,i,j):
        if i==j: return Fr(0)
        return self.s[(i,j)] if i<j else self.s[(j,i)]
    @functools.lru_cache(maxsize=None)
    def dot(self, A, B):     # A,B frozensets of pion labels; k_A . k_B
        return sum(self.sij(i,j) for i in A for j in B)/2
    def sq(self, A):
        return sum(self.sij(i,j) for i in A for j in A if i<j)
    def tB(self, A):
        return sum(self.t[i] for i in A)

def odd_compositions(L, parts):
    """compositions of L into `parts` odd positive integers"""
    if parts == 1:
        if L % 2 == 1 and L > 0: yield (L,)
        return
    for a in range(1, L-parts+2, 2):
        for rest in odd_compositions(L-a, parts-1):
            yield (a,)+rest

def split(w, comp):
    out=[]; p=0
    for c in comp:
        out.append(w[p:p+c]); p+=c
    return out

class Cayley:
    def __init__(self, kin): self.k = kin; self.memo = {}
    def V(self, legs):        # legs: list of (frozenset A, sign) momenta K = sign*k_A
        r = len(legs)
        tot = Fr(0)
        for i in range(r):
            for j in range(i+1,r):
                if (j-i)%2==1:
                    tot += legs[i][1]*legs[j][1]*self.k.dot(legs[i][0],legs[j][0])
        return (-1)**(r//2) * tot
    def Jnum(self, w):
        if w in self.memo: return self.memo[w]
        L = len(w); tot = Fr(0)
        for parts in range(3, L+1, 2):
            for comp in odd_compositions(L, parts):
                blocks = split(w, comp)
                legs = [(frozenset(b), 1) for b in blocks] + [(frozenset(w), -1)]
                prod = self.V(legs)
                for b in blocks: prod *= self.J(b)
                tot += prod
        self.memo[w] = tot; return tot
    def J(self, w):
        if len(w)==1: return Fr(1)
        return -self.Jnum(w)/self.k.sq(frozenset(w))
    def amp(self, word):      # pure-pion ordered amplitude, last label = root
        return self.Jnum(tuple(word[:-1]))

class QTDS:
    def __init__(self, kin, pol): self.k = kin; self.pol = pol; self.memo = {}
    def Jnum(self, w):
        if w in self.memo: return self.memo[w]
        L = len(w); tot = Fr(0); s = self.pol[w[0]]
        for comp in odd_compositions(L, 3):
            w1,w2,w3 = split(w, comp)
            if s == +1: V = -2*self.k.dot(frozenset(w1), frozenset(w3))
            else:       V =  2*self.k.dot(frozenset(w2), frozenset(w))
            tot += V*self.J(w1)*self.J(w2)*self.J(w3)
        self.memo[w] = tot; return tot
    def J(self, w):
        if len(w)==1: return Fr(1)
        return -self.Jnum(w)/self.k.sq(frozenset(w))
    def amp(self, word):
        return self.Jnum(tuple(word[:-1]))
