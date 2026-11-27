calc[k_,G_,word_,trace_,cut_,u_]:=Module[{n=Length[G],p,e,mm,yp,ep,zero,dp,inv,mom,j,y,b,c,jn,pn,parts,parts3,osp,sub,weight},
 p[t_]:=Join[k[t],ConstantArray[0,n+1]];
 e[t_]:=If[MemberQ[trace,t],UnitVector[2 n+1,2 n+1],Join[ConstantArray[0,n],k[t],{0}]];
 mm=ArrayFlatten[{{G,0,0},{0,-G,0},{0,0,{{1}}}}];zero=ConstantArray[0,2n+1];
 dp[x_,z_]:=x.mm.z;
 mom[w_]:=Total[k/@w];
 inv[w_]:=If[w===cut,u,1/(mom[w].G.mom[w])];
 parts[w_]:=Table[{Take[w,i],Drop[w,i]},{i,Length[w]-1}];
 parts3[w_]:=Flatten[Table[{x[[1]],r[[1]],r[[2]]},{x,parts[w]},{r,parts[x[[2]]]}],1];
 yp[w_]:=Total[p/@w];
 b[x_,z_,v_,w_]:=dp[x,z](v-w)+2dp[x,w]z-2dp[z,v]x;
 c[x_,z_,t_]:=2dp[x,t]z-dp[x,z]t-dp[z,t]x;
 y[w_]:=Total[Prepend[(b[j[#[[1]]],j[#[[2]]],yp[#[[1]]],yp[#[[2]]]]&/@parts[w]),zero]]+
          Total[Prepend[(c@@(j/@#)&/@parts3[w]),zero]];
 j[w_]:=j[w]=If[Length[w]==1,e[First[w]],inv[w]*y[w]];
 sub[w_,lens_]:=MapThread[Take[w,{#1,#2}]&,{Most[FoldList[Plus,1,lens]],Accumulate[lens]}];
 osp[w_]:=sub[w,#]&/@Select[Flatten[(Permutations/@IntegerPartitions[Length[w]]),1],
      Length[#]>=3&&OddQ[Length[#]]&&And@@(OddQ/@#)&];
 weight[v_]:=With[{z=Total[mom/@v[[1;;-1;;2]]]},(-1)^((Length[v]-1)/2) z.G.z];
 pn[w_]:=Total[(weight[#] Times@@(jn/@#))&/@osp[w]];
 jn[w_]:=jn[w]=If[Length[w]==1,1,-inv[w]*pn[w]];
 {dp[y[Most[word]],e[Last[word]]],pn[Most[word]]}];
(* The caller supplies the unmodified calc recurrence from the residue replay.
   Choosing the empty selected block evaluates the ordinary tree. *)

inputs = Import["assembly-inputs.json", "RawJSON"];
canonical[x_] := ToString[x, InputForm];
evaluate[s_] := Module[{n = s["n"], g = s["twiceGram"]/2, k, vals},
  k[i_] := If[i == n, -ConstantArray[1, n - 1], UnitVector[n - 1, i]];
  vals = (calc[k, g, Range[n], #, {}, 0] &) /@ s["pairs"];
  <|"Y" -> (canonical /@ vals[[All, 1]]), "A" -> canonical[vals[[1, 2]]]|>
];
softPath[source_] := Module[{n = source["n"], ell = source["ell"], g, k, kh, hard, dot, eqs},
  g = (source["s0"] + eps source["direction"])/2;
  k[i_] := If[i == n, -ConstantArray[1, n - 1], UnitVector[n - 1, i]];
  kh = k[ell]/eps;
  hard = Delete[Range[n], ell];
  dot[v_, w_] := Cancel[v . g . w];
  eqs = Function[ij, 2 dot[k[ij[[1]]], k[ij[[2]]]]] /@ Subsets[hard, {2}];
  <|"hard_pair_coefficients" -> (Function[q, canonical /@ {Coefficient[q, eps, 0],
      Coefficient[q, eps, 1]}] /@ eqs),
    "soft_direction_pairings" -> (canonical[2 dot[kh, k[#]]] & /@ hard),
    "null" -> (canonical[dot[k[#], k[#]]] & /@ Range[n]),
    "soft_vector_residual" -> (canonical /@ (k[ell] - eps kh))|>
];

incidence[labels_, pairs_] := Table[Boole[MemberQ[pair, i]], {i, labels}, {pair, pairs}];
faceFormsDim[n_, faces_] := Module[{pairs = Subsets[Range[n], {2}], rows, hard, inner, incl},
  rows = Flatten[Table[
    hard = Delete[Range[n], ell];
    inner = Subsets[hard, {2}];
    incl = First@FirstPosition[pairs, #] & /@ inner;
    (Normal[SparseArray[Thread[incl -> #], Length[pairs]]] & /@ NullSpace[incidence[hard, inner]]),
    {ell, faces}], 1];
  Length[pairs] - MatrixRank[rows]
];
faceForms[n_] := <|
  "conservation" -> MatrixRank[incidence[Range[n], Subsets[Range[n], {2}]]],
  "all_faces" -> faceFormsDim[n, Range[n]],
  "copy_faces_of_pair_1_4" -> faceFormsDim[n, Complement[Range[n], {1, 4}]],
  "two_faces" -> faceFormsDim[n, {2, 3}],
  "one_face" -> faceFormsDim[n, {2}]
|>;

Print[ExportString[<|"version" -> $Version, "rows" -> (evaluate /@ inputs["trees"]),
  "soft_path" -> softPath[inputs["soft_path"]],
  "face_forms" -> <|"6" -> faceForms[6], "8" -> faceForms[8]|>|>, "RawJSON"]];
