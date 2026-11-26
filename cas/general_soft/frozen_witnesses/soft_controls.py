"""Exact rational functions at the frozen W, Ws and a zero-pairing recoil."""
import json
import sympy as s

x = s.Symbol("x")
vec = s.ImmutableMatrix
zero = vec([0, 0, 0, 0])
K = list(map(vec, ((1,1,0,0), (-1,1,-1,1), (0,-2,0,-3), (0,0,1,2))))
q0 = vec([3,1,6,2])

def sq(k):
    return k[0]*k[3] - k[1]*k[2]

def dot(k, v):
    return s.expand(sq(k + v) - sq(k) - sq(v))/2

def jets(f, n=2):
    f = s.cancel(f)
    den = s.denom(f)
    assert den.subs(x, 0) != 0
    return [s.diff(f,x,i).subs(x,0)/s.factorial(i) for i in range(n)]

def four(w):
    a, _, b = w
    return -sq(a+b)

def six(w):
    # Five single children contribute the six-vertex. The quartic exchanges
    # have one consecutive three-leaf child in each of the three positions.
    a,b,c,d,e = w
    value = sq(a+c+e)
    for j in range(3):
        block = w[j:j+3]
        momentum = sum(block,zero)
        assert s.expand(sq(momentum)) != 0
        parent = w[:j] + [momentum] + w[j+3:]
        value += four(parent)*(-four(block)/sq(momentum))
    return s.cancel(value)

def rooted(w,c):
    return (w[c+1:]+w[:c+1])[:-1]

def projected(k,p,q):
    return dot(k,p)*q - dot(k,q)*p

def derivative(c,idx,d):
    k = K.copy()
    k[idx] += x*d
    return jets(four(rooted(k,c)))[1]

def witness(p,q,check_neg=False):
    P = p+q
    h = K.copy()
    h[0] -= x*vec([P[0],P[1],0,0])
    h[-1] -= x*vec([0,0,P[2],P[3]])
    assert all(s.expand(sq(k)) == 0 for k in [*h,p,q])
    assert sum(h,zero)+x*P == zero
    assert all(k != h[i] for i,k in ((0,K[0]),(-1,K[-1])))
    l,_,_,r = h
    a,b = x*p,x*q
    ab = dot(a,b)
    dL,dR = dot(r,a+b)+ab,dot(l,a+b)+ab
    u,v = dot(K[-1],P),dot(K[0],P)
    # All nonexceptional planar channels at six points have length three.
    word = [*K,zero,zero]
    for start in (2,5):
        assert sq(sum((word+word)[start:start+3],zero)) != 0
    assert u != 0 and v != 0
    wl,wr = dot(r,b)/dL,dot(l,a)/dR
    lead = ((dot(r,a-b)+ab)/dL + (dot(l,b-a)+ab)/dR)/2
    assert s.cancel(lead - 1 + wl + wr) == 0
    nl,nr,nx = four(h[:-1]),four(h[1:]),four([l+a,*h[1:-1]])
    actual = six([*h,a])
    assert jets(actual-wl*nl-wr*nr+nx) == [0,0]
    dleft,dright = projected(K[-1],p,q), projected(K[0],q,p)
    roots = []
    directions = []
    for c in range(4):
        amp = four(rooted(h,c))
        dl,dr = derivative(c,-1,dleft),derivative(c,0,dright)
        ang = dl/u + dr/v
        directions.append([dl,dr])
        roots.append((amp,ang))
        assert jets(actual+lead*amp+x*ang) == [0,0]
    result = dict(actual=jets(actual,3),pairings=[dot(K[-1],p),dot(K[0],p),u,v],
                  recoil=[list(h[0].diff(x)),list(h[-1].diff(x))],roots=len(roots))
    if projected(p+q,p,q)==zero and dot(p,q)==0 and p+q==q0:
        assert s.cancel(lead)==0 and dleft==dright==zero
    if check_neg:
        two=s.Integer(2)
        assert [jets(f) for f in (wl,wr,lead,nl,nr,nx)] == [
            [5,7],[s.Rational(3,7),-1],[-s.Rational(31,7),-6],[3,-6],[3,-7],[3,-8]]
        assert directions==[[-3,0],[0,11/two]]*2
        assert [jets(n) for n,_ in roots]==[[3,-7],[3,-6]]*2
        result.update(weights=[jets(wl),jets(wr)],leading=jets(lead),three_numerators=[jets(f) for f in (nl,nr,nx)],
                      root_directions=directions,hard_amplitudes=[jets(n) for n,_ in roots])
        amp,ang=roots[-1]
        lead0=(dot(r,a-b)/dot(r,a+b)+dot(l,b-a)/dot(l,a+b))/2
        swapped=((dot(l,a-b)+ab)/dR+(dot(r,b-a)+ab)/dL)/2
        ds=derivative(3,0,projected(K[0],p,q))/v+derivative(3,-1,projected(K[-1],q,p))/u
        negatives=[actual-lead*amp-x*ang, actual+lead*jets(amp)[0]+x*ang,
                   actual+lead*roots[0][0]+x*ang,actual+lead0*amp+x*ang,actual+lead*amp,
                   actual+swapped*amp+x*ds,actual+lead*amp+x*derivative(3,0,p),
                   actual-wl*nl-wr*nr,actual-wl*nl-wr*nr+nl]
        pairs=[jets(f) for f in negatives]
        expected=[["186/7","-14"],["0","-186/7"],["0","31/7"],["0","2178/7"],
                  ["0","11/7"],["186/7","-68"],["0","-3/7"],["-3","8"],["0","2"]]
        assert [[str(k) for k in t] for t in pairs]==expected
        result["negative_residuals"]=pairs
    return result

def main():
    W=witness(vec([-1,2,1,-2]),q0,True)
    assert W["actual"][:2] == [s.Rational(93,7),-7]
    slices={}
    for z,e in zip(map(s.Rational,["1/2","2/5","0","1"]),map(s.Rational,["3/2","36/25","0","0"])):
        row=witness(z*q0,(1-z)*q0)
        assert row["actual"]==[0,0,e]
        slices[str(z)]=row
    extra=witness(vec([1,1,1,1]),q0)
    assert extra["pairings"][1] == 0
    print(json.dumps(dict(sympy=s.__version__,W=W,Ws=slices,two_recoils_zero_pairing=extra),
                     default=str,indent=2))

if __name__=="__main__":
    main()
