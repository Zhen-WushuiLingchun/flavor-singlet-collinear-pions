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
