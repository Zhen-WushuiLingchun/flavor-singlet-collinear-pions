(* Independent free-edge quotient via Solve, with complete rotation of the Cayley seed. *)
ClearAll["Global`*"];
args = Rest[$ScriptCommandLine];
If[Length[args] =!= 1 || FileExistsQ[args[[1]]], Exit[2]];
start = AbsoluteTime[];
vars=Array[z,15]; pairs=Subsets[Range[6],{2}]; cross=Tuples[{{1,2},{4,5}}];
p[i_,j_]:=If[i==j,0,vars[[First@FirstPosition[pairs,Sort[{i,j}]]]]];
c[i_]:=-Sum[p[i,j],{j,6}]; m[a_,b_,k_]:=p[a,b]+p[b,k]+p[a,k];
x=m[1,2,3];y=m[6,1,2];f=c[3]c[4]c[5]c[6]/12;
one[rr_,rules_]:=Module[{a,b,k,d,e,h,den,num,con},
{a,b,k,d,e,h}=rr;den=Expand[m[a,b,k]/.rules];If[den===0,Exit[3]];
num=p[a,k](c[a]+c[b]+c[k])c[d]c[e]c[h];con=c[a]c[b]c[k]c[d];
((Times@@(Factor[#/.rules]&/@List@@num))/den - (con/.rules))/12];
run[id_,conds_,expr_]:=Module[{ru,amp,rem},
ru=First@Quiet@Solve[Thread[conds==0],vars];amp=Total[one[RotateLeft[Range[6],#],ru]&/@Range[0,5]];
rem=Factor[amp-(expr/.ru)];If[rem=!=0,Print[id,rem];Exit[4]];id->{15-Length[ru],ToString[rem]}];
ls={run["reduced",{c[1],c[2]},f(p[1,3]/x+p[2,6]/y-1)]};
Do[g=If[ab[[1]]==1,p[2,6],p[1,3]];AppendTo[ls,run["hard-"<>StringJoin[ToString/@ab],Join[{c[1],c[2]},(p@@#)&/@DeleteCases[cross,ab]],-(p@@ab)f g/(x y)]],{ab,cross}];
Do[g=If[i==1,p[2,6],p[1,3]];AppendTo[ls,run["charge-"<>ToString[i],Join[{c[3-i]},p@@@cross],c[i]g c[4]c[5](c[6] y+c[3]x-c[3]c[6])/(12x y)]],{i,2}];
sum=Expand[x+y+c[1]+c[2]+Total[p@@@cross]];If[sum=!=0,Exit[5]];
Export[args[[1]], <|"wolfram" -> $Version, "seconds" -> N[AbsoluteTime[] - start],
  "x_plus_y_conservation" -> ToString[sum],
  "free_coordinates_and_residual" -> Association[ls]|>, "RawJSON"];
Exit[0];
