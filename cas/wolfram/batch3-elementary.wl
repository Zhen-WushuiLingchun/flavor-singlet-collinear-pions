(* Independent exact recomputation of elementary identities I1-I7.
   Dot products: implemented through Gram variables. Each vector is a coefficient
   list over a small formal basis; dot[u,v] = u . G . v with a symbolic symmetric
   Gram matrix G encoding the null conditions. I7 uses explicit Q^4 vectors with
   the stated bilinear form B. Exact arithmetic only. *)
(* Run with the working directory set to sub/replay. A non-ASCII literal path in this
   file was mis-decoded by wolframscript on this host, so the output path is built
   from Directory[]. *)
out = FileNameJoin[{Directory[], "identities.json"}];
recs = {};
add[id_, desc_, res_, pass_] := AppendTo[recs, <|"id" -> id, "description" -> desc,
   "result" -> ToString[res, InputForm], "pass" -> TrueQ[pass]|>];
dotG[G_][u_, v_] := Expand[u . G . v];

(* I1 *)
pairs = Select[Tuples[Range[0, 40, 2], 2], Total[#] >= 2 &];
ok1 = AllTrue[pairs, (-1)^((#[[1]] + #[[2]] - 2)/2) == -((-1)^(#[[1]]/2) (-1)^(#[[2]]/2)) &];
add["I1", "(-1)^((nL+nR-2)/2) == -((-1)^(nL/2)(-1)^(nR/2)) for even nL,nR in 0..40, nL+nR>=2",
  <|"pairs_checked" -> Length[pairs], "all_hold" -> ok1|>, ok1];
l1 = (-1)^Quotient[3 + 5 - 2, 2]; r1 = -((-1)^Quotient[3, 2] (-1)^Quotient[5, 2]);
add["I1c", "control: nL=3,nR=5 with Quotient exponents; sides should differ",
  <|"lhs" -> l1, "rhs" -> r1, "residual" -> l1 - r1|>, l1 =!= r1];

(* I2: basis {KI, P} *)
G2 = {{x, y}, {y, 0}}; d = dotG[G2];
KI = {1, 0}; P = {0, 1}; KJ = -(KI + P);
a = d[KI + P/2, KI + P/2]; b = (d[KI, KI] + d[KJ, KJ])/2; c = d[KI, KI] + d[KI, P];
e = d[KJ + P/2, KJ + P/2]; f1 = d[KI, P]; f2 = -d[KJ, P];
add["I2", "half divisor with P.P=0, KJ=-(KI+P), x=KI.KI, y=KI.P",
  <|"(KI+P/2)^2" -> a, "(KI.KI+KJ.KJ)/2" -> b, "KI.KI+KI.P" -> c, "(KJ+P/2)^2" -> e,
    "KI.P" -> f1, "-KJ.P" -> f2|>,
  Simplify[a - b] === 0 && Simplify[b - c] === 0 && Simplify[e - a] === 0 && Simplify[f1 - f2] === 0];
G2w = {{x, y}, {y, w}}; dw = dotG[G2w];
r2c = Expand[dw[KI + P/2, KI + P/2] - (dw[KI, KI] + dw[KJ, KJ])/2];
add["I2c", "control: P.P=w free; (KI+P/2)^2-(KI.KI+KJ.KJ)/2", <|"residual" -> r2c|>,
  r2c =!= 0 && FreeQ[r2c, x] && FreeQ[r2c, y] && PolynomialQ[r2c, w]];
r2d = Expand[d[KI + P/3, KI + P/3] - (d[KI, KI] + d[KJ, KJ])/2];
add["I2d", "control: P.P=0, P/3 instead of P/2", <|"residual" -> r2d|>, r2d =!= 0];

(* I3: basis {KI, q} *)
G3 = {{x, y}, {y, 0}}; d3 = dotG[G3];
KI3 = {1, 0}; q = {0, 1}; KJ3 = -(KI3 + 2 q);
s3 = {d3[KI3 + q, KI3 + q], d3[KI3 + q, KI3 + q], d3[KJ3 + q, KJ3 + q], d3[KJ3 + q, KJ3 + q]};
add["I3", "same channel ka=kb=q null, KJ=-(KI+2q): four squares equal", s3,
  Length[Union[Simplify /@ s3]] == 1];

(* I4 *)
G4 = {{0, s}, {s, 0}}; d4 = dotG[G4];
l4 = d4[{bi, bj}, {bi, bj}]; r4 = 2 bi bj s;
l4b = d4[{bi, bP/2}, {bi, bP/2}]; r4b = bi bP s;
add["I4", "(bi pi+bj pj)^2 == 2 bi bj pi.pj (null pi,pj, s=pi.pj); (bi ki+bP P/2)^2 == bi bP ki.P (null ki,P, s=ki.P)",
  <|"lhs1" -> l4, "rhs1" -> r4, "lhs2" -> l4b, "rhs2" -> r4b|>,
  Expand[l4 - r4] === 0 && Expand[l4b - r4b] === 0];

(* I5 *)
pxz = (1 - ax z) {1, 0}; pyz = (1 - ay z) {0, 1};
i5a = d4[pxz, pxz]; i5b = Expand[d4[pxz, pyz] - (1 - ax z) (1 - ay z) s];
kz = (1 - ai z) {1, 0}; Pz = (1 - aphi z) {0, 1};
i5c = Expand[d4[kz + Pz/2, kz + Pz/2] - (1 - ai z) (1 - aphi z) s];
fu = Expand[((1 - ax z) (1 - al z) s) /. z -> (1 - u)/al];
c0 = Simplify[Coefficient[fu, u, 0]]; c1 = Simplify[Coefficient[fu, u, 1]];
add["I5", "shift p(z)=(1-a z)p: px(z)^2=0; px(z).py(z)-(1-ax z)(1-ay z)s; (k(z)+P(z)/2)^2-(1-ai z)(1-aphi z)k.P; Taylor in u=1-al z",
  <|"px(z)^2" -> i5a, "residual_pair" -> i5b, "residual_half" -> i5c, "u^0" -> c0, "u^1" -> c1,
    "u^1_minus_(1-ax/al)s" -> Simplify[c1 - (1 - ax/al) s]|>,
  i5a === 0 && i5b === 0 && i5c === 0 && c0 === 0 && Simplify[c1 - (1 - ax/al) s] === 0];

(* I6 *)
FN[n_, ex_, as_] := (1 - as[[n]] z)^ex Product[1 - as[[i]] z, {i, n - 1}];
samples = <|7 -> {1/2, 2/3, 3, -5/7, 11/13, -2, 7/5}, 8 -> {1/2, 2/3, 3, -5/7, 11/13, -2, 7/5, 9/4},
   9 -> {1/2, 2/3, 3, -5/7, 11/13, -2, 7/5, 9/4, -17/19}|>;
degs = Association[Table[n -> Exponent[Expand[FN[n, 3, samples[n]]], z], {n, 7, 9}]];
syms = Array[aa, 7];
lc7 = Factor[Coefficient[Expand[FN[7, 3, syms]], z, 9]];
add["I6", "deg_z (1-a_N z)^3 Prod_{i<N}(1-a_i z) = N+2 for N=7,8,9 (rational distinct nonzero samples)",
  <|"degrees" -> degs, "samples" -> samples, "symbolic_leading_coefficient_N7" -> lc7,
    "symbolic_degree_N7" -> Exponent[Expand[FN[7, 3, syms]], z]|>,
  degs === <|7 -> 9, 8 -> 10, 9 -> 11|> &&
   AllTrue[Values[samples], (Length[Union[#]] == Length[#] && FreeQ[#, 0]) &] &&
   Exponent[Expand[FN[7, 3, syms]], z] == 9];
deg6c = Exponent[Expand[FN[7, 2, samples[7]]], z];
add["I6c", "control: exponent 2 at N=7 gives degree 8", <|"degree" -> deg6c|>, deg6c == 8];

(* I7 *)
B[v_, wv_] := v[[1]] wv[[4]] + v[[4]] wv[[1]] - v[[2]] wv[[3]] - v[[3]] wv[[2]];
ts = Range[7]; M = Transpose[Table[{1, t, t^2, t^3}, {t, ts}]];
ns = NullSpace[M];
cands = Flatten[Table[i ns[[1]] + j ns[[2]] + k ns[[3]], {i, 1, 3}, {j, 1, 3}, {k, 1, 3}], 2];
cvec = SelectFirst[cands, FreeQ[#, 0] &];
ps = Table[cvec[[i]] {1, ts[[i]], ts[[i]]^2, ts[[i]]^3}, {i, 7}];
nullOK = Count[ps, p_ /; B[p, p] == 0];
sumZero = Total[ps] === {0, 0, 0, 0};
det4 = Count[Subsets[Range[7], {4}], sub_ /; Det[ps[[sub]]] != 0];
pairNZ = Count[Subsets[Range[7], {2}], pr_ /; B[ps[[pr[[1]]]], ps[[pr[[2]]]]] != 0];
rank5 = Count[Subsets[Range[7], {2}], del_ /; MatrixRank[ps[[Complement[Range[7], del]]]] == 4];
five = Count[Subsets[Range[7], {5}], sub_ /; Module[{k = NullSpace[Transpose[ps[[sub]]]]},
     Length[k] == 1 && FreeQ[k[[1]], 0]]];
add["I7", "explicit Q^4 configuration p_i=c_i(1,t,t^2,t^3), B(v,w)=v1w4+v4w1-v2w3-v3w2",
  <|"nullspace_basis" -> ns, "c" -> cvec, "null_count" -> nullOK, "sum_zero" -> sumZero,
    "nonzero_4x4_dets" -> det4, "nonzero_pairings" -> pairNZ, "rank4_after_deleting_two" -> rank5,
    "five_subsets_1dim_all_nonzero_kernel" -> five|>,
  nullOK == 7 && sumZero && det4 == 35 && pairNZ == 21 && rank5 == 21 && five == 21];

Export[out, recs, "RawJSON"];
Print[ToString[#["id"]] <> " " <> ToString[#["pass"]] <> " " <> #["result"]] & /@ recs;
