#!/usr/bin/env wolframscript
(* Independent ordered planar tree enumeration and exact Taylor jets. *)
(* Run from this directory so Windows does not reinterpret a non-ASCII
   absolute $InputFileName when opening the auxiliary files. *)
scriptPath = "verify_wolfram.wls";
fixturePath = "fixture.json";
outPath = "wolfram-result.json";
fixture = Import[fixturePath, "RawJSON"];
If[FileExistsQ[outPath], Print["Result already exists"]; Exit[2]];

require[condition_, label_] := If[! TrueQ[condition], Throw[label, "precondition"]];
readInteger[s_String] := If[StringStartsQ[s, "-"], -FromDigits[StringDrop[s, 1]], FromDigits[s]];
readRational[s_String] := Module[{parts = StringSplit[s, "/"]},
  require[And @@ (StringMatchQ[#, RegularExpression["-?[0-9]+"]] & /@ parts), "malformed rational"];
  Switch[Length[parts], 1, readInteger[First[parts]],
    2, readInteger[First[parts]]/readInteger[Last[parts]], _, Throw[s, "precondition"]]
];
asText[x_] := ToString[x, InputForm];
pairText[x_List] := asText /@ x;
zeroVector = ConstantArray[0, 4];
mass[x_List] := Det[Partition[x, 2]];
inner[x_List, y_List] := Expand[(mass[x + y] - mass[x] - mass[y])/2];
nullList[legs_List] := And @@ ((Expand[mass[#]] === 0) & /@ legs);
zeroVectorQ[x_List] := (Expand /@ x) === zeroVector;
recoil[change_List, h_Integer] :=
  ReplacePart[ConstantArray[zeroVector, h],
    {2 -> {-change[[1]], -change[[2]], 0, 0}, 3 -> {0, 0, -change[[3]], -change[[4]]}}];
move[hard_List, change_List] := MapThread[#1 + eps #2 &, {hard, change}];

oddCompositions[size_Integer, 1] := If[OddQ[size] && size >= 1, {{size}}, {}];
oddCompositions[size_Integer, count_Integer] /; count > 1 :=
  oddCompositions[size, count] = Flatten[
    Table[Prepend[#, first] & /@ oddCompositions[size - first, count - 1],
      {first, 1, size - count + 1, 2}], 1];
blocks[labels_List, sizes_List] := Module[{ends = Prepend[Accumulate[sizes], 0]},
  Table[Take[labels, {ends[[i]] + 1, ends[[i + 1]]}], {i, Length[sizes]}]
];
trees[labels_List] := trees[labels] = If[Length[labels] == 1, {First[labels]},
  Module[{choices},
    choices = Flatten[Table[oddCompositions[Length[labels], n], {n, 3, Length[labels], 2}], 1];
    Flatten[Table[Tuples[trees /@ blocks[labels, sizes]], {sizes, choices}], 1]
  ]
];
diagramMomentum[x_, legs_List] := Total[legs[[Flatten[{x}]]]];
diagramValue[tree_Integer, _List, _] := 1;
diagramValue[tree_List, legs_List, isRoot_] := Module[{moms, vertex, value, d},
  moms = diagramMomentum[#, legs] & /@ tree[[1 ;; ;; 2]];
  vertex = (-1)^((Length[tree] - 1)/2) Expand[mass[Total[moms]]];
  value = vertex * (Times @@ (diagramValue[#, legs, False] & /@ tree));
  If[isRoot, Return[value]];
  d = Expand[mass[diagramMomentum[tree, legs]]];
  require[d =!= 0, {"noninvertible Cayley tree", tree}];
  -value/d
];
amplitude[legs_List] := Cancel[Together[Total[
  diagramValue[#, legs, True] & /@ trees[Range[Length[legs] - 1]]]]];
jet[expr_] := Module[{rat = Cancel[Together[expr]], a, b, b0},
  a = Numerator[rat];
  b = Denominator[rat];
  b0 = b /. eps -> 0;
  require[b0 =!= 0, {"endpoint pole", rat}];
  {a/b, D[a/b, eps]} /. eps -> 0
];
onShellTree[hard_List, p_List, q_List] := Module[{legs},
  legs = Join[move[hard, recoil[p + q, Length[hard]]], {eps p, eps q}];
  require[nullList[legs] && zeroVectorQ[Total[legs]], "paths are null and conserving"];
  amplitude[legs]
];

hardRootJet[hard_List, u_List, j_Integer] := Module[{moved, order},
  moved = move[hard, recoil[u, Length[hard]]];
  moved = ReplacePart[moved, j -> (moved[[j]] + eps u)];
  order = RotateLeft[moved, j];
  require[zeroVectorQ[Total[order]], "off-shell root absorbs the parent"];
  jet[amplitude[order]][[2]]
];
angularHard[hard_List, v_List, j_Integer, project_] := Module[{directions, moved},
  directions = If[project, recoil[v, Length[hard]], ConstantArray[zeroVector, Length[hard]]];
  directions = ReplacePart[directions, j -> (directions[[j]] + v)];
  moved = move[hard, directions];
  require[And @@ ((Coefficient[Expand[mass[#]], eps] === 0) & /@ moved), "angular null jet"];
  If[project, require[zeroVectorQ[Total[moved]], "projected angular combination conserves"]];
  (* Use L as the same fixed root for both versions of the angular derivative. *)
  jet[amplitude[moved]][[2]]
];

checkCase[c_Association] := Module[
  {hard, p, q, h, totalSoft, bare, left, right, axes, h0, vL, vR, hh,
   wl, wr, dl, dr, g1, s0, dProjection, dDependent, hardMoving,
   projected, dependent, badFrozen, badSign, badNoPair, s0WithoutPair, guards, badIndices},
  hard = Map[readRational, c["hard"], {2}];
  p = readRational /@ c["p"];
  q = readRational /@ c["q"];
  h = Length[hard];
  totalSoft = p + q;
  require[c["n"] == h + 2 && nullList[Join[hard, {p, q}]] &&
    FreeQ[Join[hard, {p, q}], zeroVector] && zeroVectorQ[Total[hard]], "physical fixture"];
  require[hard[[2, 3 ;; 4]] === {0, 0} && hard[[3, 1 ;; 2]] === {0, 0}, "recoil frame"];
  require[(inner[p, q] === 0) === (c["kind"] === "slice"), "general versus collinear soft momenta"];
  guards = Sort[Flatten[Table[
    {start, width, mass[Total[Take[Append[hard, zeroVector], {start + 1, start + width}]]]},
    {width, 3, h - 1, 2}, {start, 0, h + 1 - width}], 1]];
  badIndices = (Take[#, 2] &) /@ Select[guards, Last[#] === 0 &];
  require[badIndices === {{0, h - 1}, {1, h - 1}}, "only the two exceptional channels have zero constant term"];
  require[And @@ Flatten[Table[inner[j, z] != 0, {j, {Last[hard], First[hard]}},
    {z, {p, q, totalSoft}}]], "nonzero endpoint units including both axes"];

  bare = jet[onShellTree[hard, p, q]];
  axes = {onShellTree[hard, p, zeroVector], onShellTree[hard, zeroVector, q]};
  h0 = amplitude[hard];
  require[amplitude[RotateLeft[hard]] === h0, "rooted hard values equal at the on-shell point"];
  hh = move[hard, recoil[totalSoft, h]];
  left = Last[hh]; right = First[hh];
  wl = inner[left, q]/(inner[left, totalSoft] + eps inner[p, q]);
  wr = inner[right, p]/(inner[right, totalSoft] + eps inner[p, q]);
  dl = wl hardRootJet[hard, totalSoft, h] - hardRootJet[hard, q, h];
  dr = wr hardRootJet[hard, totalSoft, 1] - hardRootJet[hard, p, 1];
  g1 = jet[(wl + wr - 1) h0 + eps (dl + dr)];

  s0 = ( (inner[left, p - q] + eps inner[p, q])/(inner[left, totalSoft] + eps inner[p, q]) +
    (inner[right, q - p] + eps inner[p, q])/(inner[right, totalSoft] + eps inner[p, q]) )/2;
  vL = (inner[Last[hard], p] q - inner[Last[hard], q] p)/inner[Last[hard], totalSoft];
  vR = (inner[First[hard], q] p - inner[First[hard], p] q)/inner[First[hard], totalSoft];
  dProjection = angularHard[hard, vL, h, True] + angularHard[hard, vR, 1, True];
  dDependent = angularHard[hard, vL, h, False] + angularHard[hard, vR, 1, False];
  hardMoving = amplitude[hh];
  projected = jet[-s0 h0 - eps dProjection];
  dependent = jet[-s0 hardMoving - eps dDependent];
  badFrozen = jet[-s0 h0 - eps dDependent];
  badSign = jet[s0 h0 + eps dProjection];
  s0WithoutPair = (inner[left, p - q]/inner[left, totalSoft] +
    inner[right, q - p]/inner[right, totalSoft])/2;
  badNoPair = jet[-s0WithoutPair h0 - eps dProjection];

  <|"id" -> c["id"],
    "actual" -> pairText[bare],
    "hard0" -> asText[h0],
    "soft_pair_dot" -> asText[inner[p, q]],
    "endpoint_units" -> pairText[{inner[Last[hard], totalSoft], inner[First[hard], totalSoft]}],
    "endpoint_interval_masses" -> ({#[[1]], #[[2]], asText[Last[#]]} & /@ guards),
    "axis_p_only" -> asText[First[axes]], "axis_q_only" -> asText[Last[axes]],
    "g1" -> pairText[g1], "g1_residual" -> pairText[bare - g1],
    "g2_projected" -> pairText[projected], "g2_projected_residual" -> pairText[bare - projected],
    "g2_dependent" -> pairText[dependent], "g2_dependent_residual" -> pairText[bare - dependent],
    "angular_projected" -> asText[dProjection], "angular_dependent" -> asText[dDependent],
    "hard_recoil_jet" -> pairText[jet[hardMoving]],
    "wrong_sign_residual" -> pairText[bare - badSign],
    "mixed_extension_residual" -> pairText[bare - badFrozen],
    "omit_pair_dot_residual" -> pairText[bare - badNoPair]|>
];

start = AbsoluteTime[];
out = TimeConstrained[Catch[checkCase /@ fixture["cases"], "precondition"], 1700, $Aborted];
If[! MatchQ[out, {__Association}], Print[InputForm[out]]; Exit[2]];
elapsed = N[AbsoluteTime[] - start];
hash[path_] := IntegerString[FileHash[path, "SHA256"], 16, 64];
Export[outPath, <|"system" -> "Wolfram", "version" -> $Version,
  "fixture_sha256" -> hash[fixturePath], "script_sha256" -> hash[scriptPath],
  "wall_seconds" -> elapsed, "cases" -> out|>, "RawJSON"];
expected = {"g1_residual", "g2_projected_residual", "g2_dependent_residual"};
failed = Select[out, Function[row,
  ! TrueQ[And @@ (row[#] === {"0", "0"} & /@ expected)] ||
    row["axis_p_only"] =!= "0" || row["axis_q_only"] =!= "0"]];
Print["cases=", Length[out], " failed=", Length[failed], " seconds=", elapsed];
If[failed =!= {}, Exit[1]];
Exit[0];
