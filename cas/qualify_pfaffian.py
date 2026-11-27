"""Recompute the minors and kernel conditions for the owner's check_23 dispositions."""
from functools import cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import sys
import sympy as sp

here = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
source = work / "check23-exact-inputs.json"
second = work / "check23-wolfram-results.json"
xs, ws = (json.loads(p.read_bytes()) for p in (source,second))


def pf_all(a):
    @cache
    def pf(indices):
        if not indices:
            return sp.Integer(1)
        first, *remaining = indices
        return sum((-1)**j * a[first,b] * pf(tuple(remaining[:j]+remaining[j+1:]))
                   for j,b in enumerate(remaining) if a[first,b] != 0)
    return pf


def mat(rows):
    return sp.Matrix([[sp.Rational(v) for v in row] for row in rows])


def verify_equal(values, expected):
    assert list(values) == [sp.Rational(v) for v in expected]


def minor_case(index, rank, label):
    x, w = xs["minor"][index], ws["minor"][index]
    m = mat(x["matrix"]); n=m.rows
    assert m.rank()==rank
    a,b = (sp.Matrix([sp.Rational(t) for t in x[key]]) for key in ("x","y"))
    ma,mb = m*a,m*b
    verify_equal(ma,w["x_kernel"]); verify_equal(mb,w["y_kernel"])
    pf = pf_all(m); pairs = list(combinations(range(n),2))
    cof=[(-1)**(i+j)*pf(tuple(k for k in range(n) if k not in (i,j))) for i,j in pairs]
    wedge=[a[i]*b[j]-a[j]*b[i] for i,j in pairs]
    verify_equal(cof,w["cofactors"])
    residual=[[c*v-d*u for d,v in zip(cof,wedge)] for c,u in zip(cof,wedge)]
    for row,expected in zip(residual,w["residuals"],strict=True):
        verify_equal(row,expected)
    if label=="invalid_frozen_pair":
        assert any(ma) and any(mb) and not any(cof)
    elif label=="degenerate_branch":
        assert not any(ma) and not any(mb) and any(wedge) and not any(cof)
    elif label=="nondegenerate":
        assert not any(ma) and not any(mb) and any(wedge) and any(cof)
    elif label=="negative_outside_kernel":
        assert not any(ma) and any(mb) and any(t for row in residual for t in row)
    if label!="negative_outside_kernel":
        assert all(t==0 for row in residual for t in row)
    return dict(role=label,index=index,n=n,rank=rank,corank=n-rank,
                Mx=list(map(str,ma)), My=list(map(str,mb)),cofactors=list(map(str,cof)),
                wedge=list(map(str,wedge)), nonzero_residual=next((str(t) for row in residual for t in row if t),"0"))


def scattering(index):
    row=xs["reduced"][index]
    z=[sp.Rational(v) for v in row["z"]]; s=mat(row["kk"]);n=len(z)
    a=sp.Matrix(n,n,lambda i,j: 0 if i==j else s[i,j]/(z[i]-z[j]))
    pf=pf_all(a)
    vals=[(-1)**(i+j)*pf(tuple(k for k in range(n) if k not in (i,j)))/(z[i]-z[j])
          for i,j in combinations(range(n),2)]
    verify_equal(vals,ws["reduced"][index]["values"])
    kernel_one=a*sp.ones(n,1); kernel_z=a*sp.Matrix(z)
    verify_equal(kernel_one,ws["reduced"][index]["kernel_one"])
    verify_equal(kernel_z,ws["reduced"][index]["kernel_z"])
    if index<3:
        assert not any(kernel_one) and not any(kernel_z) and len(set(vals))==1 and vals[0]!=0
    else:
        assert len(set(vals))==15
    return dict(n=n,values=list(map(str,vals)),distinct=len(set(vals)),
                kernel_one=list(map(str,kernel_one)),kernel_z=list(map(str,kernel_z)))


def psi_cases():
    counter=0
    stream=iter(zip(xs["psi"],ws["psi"],strict=True))
    def next_value():
        row,w=next(stream)
        a=mat(row["matrix"])
        val=pf_all(a)(tuple(range(a.rows)))
        assert val==sp.Rational(w["value"])
        return val
    output=[]
    for ii,n in enumerate((4,6)):
        z=[sp.Rational(v) for v in xs["reduced"][ii]["z"]]
        pairs=list(combinations(range(n),2))
        for i,j in pairs:
            expected=(-1)**(i+j)*next_value()/(z[i]-z[j])
            assert expected == (-1)**(n//2)*sp.Rational(ws["reduced"][ii]["values"][0])**2
            vals=[]
            for p,q in pairs:
                val=(-1)**(p+q)*next_value()/(z[p]-z[q])
                assert val==expected
                vals.append(str(val));counter+=1
            output.append(dict(n=n,trace=[i+1,j+1],reference=str(expected),values=vals))
    assert next(stream,None) is None and counter==261
    return output


orig=here / "frozen/batch3-supplement"
checked={"sympy":sp.__version__,"wolfram":ws["wolfram"],
         "frozen_original":{p.name:sha256(p.read_bytes()).hexdigest() for p in sorted(orig.glob("check_23_reduced_pfaffian.*"))},
         "witness_input_sha256":sha256(source.read_bytes()).hexdigest(),"wolfram_output_sha256":sha256(second.read_bytes()).hexdigest(),
         "invalid_frozen_pairs":[minor_case(i,r,"invalid_frozen_pair") for i,r in ((9,2),(14,4))],
         "degenerate_branch":[minor_case(i,r,"degenerate_branch") for i,r in ((10,2),(15,4))],
         "nondegenerate":[minor_case(i,r,"nondegenerate") for i,r in ((2,2),(7,4),(12,6))],
         "scattering":[scattering(i) for i in range(3)],"psi_changes":psi_cases(),
         "negative":{"outside_kernel":minor_case(17,4,"negative_outside_kernel"),
                     "off_scattering":scattering(3),"without_conservation":scattering(4)}}
path=work/"check23-reviewed.json"
data=json.dumps(checked,indent=2,ensure_ascii=False)+"\n"
if path.exists(): assert path.read_text(encoding="utf-8")==data
else: path.write_text(data,encoding="utf-8")
print("2 frozen pairs excluded, 2 degenerate branch controls, 3 nondegenerate pairs, 3 scattering solutions, 261 deletion tests, 3 negative controls")
