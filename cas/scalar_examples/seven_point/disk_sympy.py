"""Take exact constant terms of the reconstructed 120-column disk contraction."""
import argparse
from functools import lru_cache
from itertools import combinations
import ast
import json
from pathlib import Path
import platform
from time import perf_counter

import sympy as S


edges = list(combinations(range(1, 7), 2))
I = tuple(range(6))
zero = S.Integer(0)


def keydict(x):return dict(zip(edges,x))
def pair(g,i,j):return g[tuple(sorted((i,j)))] if i!=j else 0
def source(x):
    g=keydict(x);t=[-sum(pair(g,i+1,j+1) for j in I) for i in I];out=0;den=[]
    for start in I:
        i,j,k,l,m,n=[(start+a)%6 for a in I]
        d=sum(pair(g,a+1,b+1) for a,b in combinations([i,j,k],2));den.append(d)
        if d==0:return None
        out+=pair(g,i+1,k+1)*(t[i]+t[j]+t[k])*t[l]*t[m]*t[n]/d-t[i]*t[j]*t[k]*t[l]
    return S.cancel(out/12), t, den
@lru_cache(None)
def compile_poly(s, variables):
    tree=ast.parse(s,mode="eval")
    allowed=(ast.Expression,ast.BinOp,ast.UnaryOp,ast.Add,ast.Sub,ast.Mult,ast.Div,ast.Pow,ast.USub,ast.UAdd,ast.Name,ast.Load,ast.Constant)
    for node in ast.walk(tree):
        assert isinstance(node,allowed)
        if isinstance(node,ast.Name):assert node.id in variables
        if isinstance(node,ast.Constant):assert type(node.value)==int
    def degree(node):
        if isinstance(node,ast.Constant):return 0
        if isinstance(node,ast.Name):return 1
        if isinstance(node,ast.UnaryOp):return degree(node.operand)
        left,right=degree(node.left),degree(node.right)
        if isinstance(node.op,(ast.Sub,ast.Add)):return max(left,right)
        if isinstance(node.op,ast.Mult):return left+right
        if isinstance(node.op,ast.Pow):
            assert isinstance(node.right,ast.Constant) and node.right.value>=0
            return left*node.right.value
        assert isinstance(node.op,ast.Div) and right==0
        return left
    bound=degree(tree.body)
    class UseIntegers(ast.NodeTransformer):
        def visit_Constant(self,node):
            return ast.copy_location(ast.Call(ast.Name('Z',ast.Load()),[node],[]),node)
    tree=ast.fix_missing_locations(UseIntegers().visit(tree))
    return compile(tree,"<pinned polynomial>","eval"),bound
def evaldisk(data, xs, ds):
    variables = tuple(data['variables'])
    env=[dict(zip(variables,[S.Integer(x+i*d) for x,d in zip(xs,ds)])) for i in range(7)]
    # Half-integral coefficients arise only by polynomial division by literal integers.
    @lru_cache(None)
    def values(s,degree):
        val,bound=compile_poly(s, variables)
        assert bound <= (1 if degree==1 else 3)
        return tuple(S.Rational(eval(val,{"__builtins__":{},"Z":S.Integer},e)) for e in env[:degree+1])
    W=S.Matrix([[S.Integer(i)**j for j in range(7)] for i in range(7)]).inv()
    @lru_cache(None)
    def inv_factor(s):
        a,b=values(s,1);v=b-a
        if a==0:
            if v==0:raise ZeroDivisionError(s)
            return 1,(1/v,0,0)
        return 0,(1/a,-v/a**2,v**2/a**3)
    def prod(x,y):return [sum(x[j]*y[k-j] for j in range(k+1)) for k in range(3)]
    raw_singular=0; column_singular=0; neg2=neg1=fp=zero; active=0
    for row,graphs in zip(data["H3"],data["diagrams"]):
        per=[zero,zero,zero]; amp=[zero,zero,zero];rv=values(row,6)
        for s,den in graphs:
            inv=(1,0,0);pole=0
            for d in den:
                off,fac=inv_factor(d);pole+=off;inv=prod(inv,fac)
            assert pole<=2
            raw_singular+=int(pole>0)
            nv=values(s,6)
            # The row and numerator have degrees at most 3 each. Interpolate their product of degree <=6.
            kn=[sum(W[k,h]*nv[h] for h in range(7)) for k in range(pole+1)]
            kj=[sum(W[k,h]*nv[h]*rv[h] for h in range(7)) for k in range(pole+1)]
            for k in range(pole+1):
                per[2-pole+k]+=sum(kj[a]*inv[k-a] for a in range(k+1))
                amp[2-pole+k]+=sum(kn[a]*inv[k-a] for a in range(k+1))
        column_singular+=int(bool(amp[0] or amp[1]))
        active+=int(per[2]!=0)
        neg2+=per[0];neg1+=per[1];fp+=per[2]
    return {"principal":[str(neg2),str(neg1)],"finite":str(fp),"raw_graphs_with_zero_den":raw_singular,"C_columns_with_principal_part":column_singular,"nonzero_weighted_columns_constant":active}
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    start = perf_counter()
    data = json.loads(args.input.read_text(encoding="utf-8"))
    assert len(data["H3"]) == len(data["diagrams"]) == 120
    records = []
    for fixture in data["fixtures"]:
        point = [S.Rational(x) for x in fixture["sij"]]
        direction = fixture["direction14"]
        disk = evaldisk(data, point, direction)
        source_evaluation = source(point)
        if source_evaluation is None:
            raise ValueError(f'{fixture["case"]}: a pion channel vanishes')
        value, charges, channels = source_evaluation
        assert disk["principal"] == ["0", "0"] and disk["finite"] == str(value)
        records.append({"case": fixture["case"], "charges": list(map(str, charges)),
                        "pion_channels": list(map(str, channels)), "source": str(value), **disk})
    result = {"python": platform.python_version(), "sympy": S.__version__,
              "seconds": round(perf_counter() - start, 6), "cases": records}
    with args.output.open("x", encoding="utf-8", newline="\n") as handle:
        json.dump(result, handle, indent=2)
        handle.write("\n")


if __name__ == "__main__":
    main()
