"""Seven-point identities on the entire linear loci, before any fixed-D Gram relations."""
import argparse
import itertools as it
import platform
from time import perf_counter
import sympy as s
import json
from pathlib import Path
pairs=list(it.combinations(range(1,7),2)); X=s.symbols("s0:15")
def dot(i,j): return X[pairs.index(tuple(sorted([i,j])))]
def six(i):return i%6+1
t={i:-sum(dot(i,j) for j in range(1,7) if j!=i) for i in range(1,7)}
def mass(i,j,k):return dot(i,j)+dot(j,k)+dot(i,k)
x=mass(1,2,3);y=mass(6,1,2);f4=t[3]*t[4]*t[5]*t[6]/12
cross=list(it.product((1,2),(4,5)))
def compact_terms():
    for k in range(6):
        a,b,c,d,e,f=(six(k+u) for u in range(6))
        yield dot(a,c)*(t[a]+t[b]+t[c])*t[d]*t[e]*t[f],mass(a,b,c),t[a]*t[b]*t[c]*t[d]
def on_slice(z):
    coeff=s.linear_eq_to_matrix(z,X)[0];mat,piv=coeff.rref()
    return {X[j]:-sum(mat[i,k]*X[k] for k in range(15) if k not in piv) for i,j in enumerate(piv)}
def calc(what,release=None):
    if what=="general":
        cond=[t[1],t[2]]
    elif what=="hard":
        cond=[t[1],t[2]]+[dot(*e) for e in cross if e!=release]
    else:
        cond=[t[3-release]]+[dot(*e) for e in cross]
    d=on_slice(cond)
    def v(a):return s.factor(s.sympify(a).xreplace(d))
    T={i:v(p) for i,p in t.items()};p,q=v(x),v(y);F=v(f4)
    assert p!=0 and q!=0
    vals=[v(n)/v(den)/12-v(ct)/12 for n,den,ct in compact_terms()]
    assert all(v(den)!=0 for _,den,_ in compact_terms())
    if what=="general":
        want=F*(v(dot(1,3))/p+v(dot(2,6))/q-1)
    else:
        i=release[0] if what=="hard" else release
        g=v(dot(2,6) if i==1 else dot(1,3))
        if what=="hard":want=-v(dot(*release))*F*g/(p*q)
        else:want=T[i]*g*T[4]*T[5]*(T[6]*q+T[3]*p-T[3]*T[6])/(12*p*q)
    res=s.factor(sum(vals)-want)
    assert res==0
    return [15-len(d),str(res)]
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    start = perf_counter()
    ids={"reduced":calc("general")}
    for a in cross:ids[f"hard-{a[0]}{a[1]}"]=calc("hard",a)
    for i in [1,2]:ids[f"charge-{i}"]=calc("charge",i)
    cons=s.expand(x+y+t[1]+t[2]+sum(dot(*e) for e in cross))
    assert cons==0
    result = {"python": platform.python_version(), "sympy": s.__version__,
              "seconds": round(perf_counter() - start, 6), "x_plus_y_conservation": str(cons),
              "free_coordinates_and_residual": ids}
    with args.output.open("x", encoding="utf-8", newline="\n") as handle:
        json.dump(result, handle, indent=2)
        handle.write("\n")


if __name__ == "__main__":
    main()
