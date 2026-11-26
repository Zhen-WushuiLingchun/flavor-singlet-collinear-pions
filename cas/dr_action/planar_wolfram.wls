(* Run with wolframscript -file planar_wolfram.wls.
   Build explicit planar diagrams in a Gram presentation of the external
   momenta and polarizations. At the eight-point cut, enumerate only diagrams
   carrying the cut edge and delete that denominator before specialization. *)

ClearAll[OrderedLeaf, OrderedBranch, orderedPartitions, treeSet, leafSet, containsEdge,
  ymFromDiagrams, ymTreeSum, cayleyFromDiagrams, bivectorDot, spinors, momenta, physicalGram,
  channels, raw, equal, nonzero, require, amp, symbolicFour, regularSample, physicalCut,
  helicityNormalization];

orderedPartitions[labels_, arity_] := Function[cuts,
    Take[labels, {#[[1]] + 1, #[[2]]}] & /@
      Partition[Join[{0}, cuts, {Length[labels]}], 2, 1]
  ] /@ Subsets[Range[Length[labels] - 1], {arity - 1}];

treeSet[{label_}, _] := {OrderedLeaf[label]};
treeSet[labels_, family_] := treeSet[labels, family] = Module[
  {arities, parts, treesForSplit},
  arities = Switch[family, "YM", {2, 3}, "Cubic", {2},
    "Cayley", Range[3, Length[labels], 2]];
  parts = Catenate[orderedPartitions[labels, #] & /@ arities];
  If[family === "Cayley", parts = Select[parts, AllTrue[#, OddQ[Length[#]] &] &]];
  treesForSplit[split_] := OrderedBranch @@@ Tuples[treeSet[#, family] & /@ split];
  Catenate[treesForSplit /@ parts]
];
leafSet[OrderedLeaf[i_]] := {i};
leafSet[tree_OrderedBranch] := leafSet[tree] = Catenate[leafSet /@ (List @@ tree)];
containsEdge[tree_, cut_] := AnyTrue[Cases[tree, _OrderedBranch, {1, Infinity}],
  leafSet[#] === cut &];

ymFromDiagrams[g_, trace_, family_: "YM", cut_: {}, copyPhase_: 1, ward_: 0, scale_: 1] :=
 Module[{n = Length[g], nDim, zz, zc, metric, p, e},
  nDim = 2 n + 1;
  zz = ConstantArray[0, {n, n}];
  zc = ConstantArray[0, {n, 1}];
  metric = ArrayFlatten[{{g, zz, zc}, {zz, -g, zc}, {Transpose[zc], Transpose[zc], {{1}}}}];
  p = Table[scale UnitVector[nDim, i], {i, n}];
  e = Table[Which[i === ward, p[[i]], MemberQ[trace, i], UnitVector[nDim, nDim],
    True, scale copyPhase UnitVector[nDim, n + i]], {i, n}];
  ymTreeSum[metric, p, e, family, cut]
];

ymTreeSum[metric_, p_, e_, family_, cut_] := Module[
  {dot, sumP, cubic, quartic, value, amputated, trees, sum},
  dot[a_, b_] := a . metric . b;
  sumP[labels_] := sumP[labels] = Total[p[[labels]]];
  (* Bracket the three cyclic terms of the cubic Lorentz tensor with
     root momentum -p-q; neither child is assumed to be on shell. *)
  cubic[a_, b_, pa_, pb_] := dot[a, b] (pa - pb) +
    dot[a, pa + 2 pb] b - dot[b, 2 pa + pb] a;
  quartic[a_, b_, c_] := 2 dot[a, c] b - dot[a, b] c - dot[b, c] a;
  value[OrderedLeaf[i_]] := e[[i]];
  value[tree_OrderedBranch] := value[tree] = If[leafSet[tree] === cut,
    amputated[tree], amputated[tree]/dot[sumP[leafSet[tree]], sumP[leafSet[tree]]]];
  amputated[tree_OrderedBranch] := Module[{children = List @@ tree, vectors, momenta},
    vectors = value /@ children;
    If[Length[children] === 2,
      momenta = sumP[leafSet[#]] & /@ children;
      cubic @@ Join[vectors, momenta],
      quartic @@ vectors]
  ];
  trees = treeSet[Range[Length[p] - 1], family];
  If[cut =!= {}, trees = Select[trees, containsEdge[#, cut] &]];
  sum = Total[amputated /@ trees];
  {Cancel[dot[e[[-1]], sum]], sum, Length[trees]}
];

cayleyFromDiagrams[g_, cut_: {}] := Module[
  {channel, value, amputated, trees},
  channel[labels_] := channel[labels] = Total[Flatten[g[[labels, labels]]]];
  value[_OrderedLeaf] := 1;
  value[tree_OrderedBranch] := value[tree] = If[leafSet[tree] === cut,
    -amputated[tree], -amputated[tree]/channel[leafSet[tree]]];
  amputated[tree_OrderedBranch] := Module[{children = List @@ tree, oddLabels, vertex},
    oddLabels = Catenate[leafSet /@ children[[1 ;; ;; 2]]];
    vertex = (-1)^((Length[children] - 1)/2) channel[oddLabels];
    vertex (Times @@ (value /@ children))
  ];
  trees = treeSet[Range[Length[g] - 1], "Cayley"];
  If[cut =!= {}, trees = Select[trees, containsEdge[#, cut] &]];
  {Cancel[Total[amputated /@ trees]], Length[trees]}
];

bivectorDot[a_, b_] := (a[[1]] b[[4]] + a[[4]] b[[1]] -
  a[[2]] b[[3]] - a[[3]] b[[2]])/2;
spinors[n_, cutParameter_] := Module[{left, right, end},
  left = Join[({1, #} & /@ Take[{1, 2, -1, 3, -3, 4}, n - 2]), {{1, 0}, {0, 1}}];
  right = Take[{{2, 1}, {-1, 3}, {3, -2}, {1, 4}, {-2, -3}, {4, 5}}, n - 2];
  If[cutParameter =!= None, right[[3 ;; 4]] = {{1, 18 - cutParameter}, {2, 4}}];
  end = -Transpose[Take[left, n - 2]] . right;
  {left, Join[right, end]}
];
momenta[n_, cutParameter_: None] := MapThread[Flatten[Outer[Times, #1, #2]] &,
  spinors[n, cutParameter]];
physicalGram[k_] := Outer[bivectorDot, k, k, 1];
channels[g_] := Module[{n = Length[g], order, pair, invariants},
  order = Range[n];
  invariants = Flatten[Table[Module[{block, complement, id, x},
    block = Take[RotateLeft[order, offset], width];
    complement = Complement[order, block];
    id = First[Sort[{Sort[block], complement}]];
    x = Total[Flatten[g[[block, block]]]];
    {id, x}], {offset, 0, n - 1}, {width, 2, n - 2}], 1];
  pair = DeleteDuplicatesBy[invariants, First];
  require["channel complements agree", AllTrue[invariants, MemberQ[pair, #] &]];
  pair
];

$raw = <||>;
$checks = {};
require[tag_, condition_] := If[TrueQ[condition], AppendTo[$checks, tag],
  Print["FAIL  " <> tag]; Exit[1]];
equal[tag_, a_, b_] := require[tag, Expand[Cancel[a - b]] === 0];
nonzero[tag_, a_] := require[tag, Expand[Cancel[a]] =!= 0];
raw[key_, val_] := AssociateTo[$raw, key -> ToString[Expand[Cancel[val]], InputForm]];
amp[result_] := First[result];

symbolicFour[] := Module[{g, u, pion, ym, exchange, expected},
  u = -s - t;
  g = {{0, s, u, t}, {s, 0, t, u}, {u, t, 0, s}, {t, u, s, 0}}/2;
  pion = amp[cayleyFromDiagrams[g]];
  equal["symbolic_four.cayley_is_s_plus_t", pion, s + t];
  raw["symbolic_four.cayley", pion];
  Do[Module[{trace = entry[[1]], tag, contact},
    tag = "symbolic_four.trace" <> StringJoin[ToString /@ trace];
    ym = amp[ymFromDiagrams[g, trace]];
    exchange = amp[ymFromDiagrams[g, trace, "Cubic"]];
    contact = ym - exchange;
    equal[tag <> ".conversion", ym, pion];
    equal[tag <> ".contact_calibration", contact, entry[[2]]];
    equal[tag <> ".exchange_calibration", exchange, entry[[3]]];
    raw[tag <> ".ym", ym]; raw[tag <> ".contact", contact]; raw[tag <> ".exchange", exchange]
  ], {entry, {{{1, 2}, s/2, s/2 + t}, {{1, 3}, s + t, 0}}}]
];

regularSample[n_, traces_] := Module[
  {k = momenta[n], tag = "regular" <> ToString[n], g, list, phase, pion, ym, ward, wrong},
  g = physicalGram[k];
  require[tag <> ".mass_shell", Diagonal[g] === ConstantArray[0, n]];
  require[tag <> ".conservation", Total[k] === ConstantArray[0, 4]];
  list = channels[g];
  require[tag <> ".all_channels_nonzero", AllTrue[list[[All, 2]], # =!= 0 &]];
  raw[tag <> ".channel_count", Length[list]];
  phase = (-1)^(n/2);
  pion = amp[cayleyFromDiagrams[g]];
  nonzero[tag <> ".nonzero_cayley", pion];
  raw[tag <> ".cayley", pion];
  Do[Module[{case = tag <> ".trace" <> StringJoin[ToString /@ trace]},
    ym = amp[ymFromDiagrams[g, trace]];
    equal[case <> ".conversion", ym, phase pion];
    raw[case <> ".ym", ym]
  ], {trace, traces}];
  ward = amp[ymFromDiagrams[g, First[traces], "YM", {}, 1, 3]];
  equal[tag <> ".ward", ward, 0]; raw[tag <> ".ward", ward];
  equal[tag <> ".momentum_degree_two",
    amp[ymFromDiagrams[g, First[traces], "YM", {}, 1, 0, 2]], 4 phase pion];
  If[n === 4 || n === 8,
    wrong = amp[ymFromDiagrams[g, First[traces], "YM", {}, I]];
    equal[tag <> ".missing_i_control", wrong, -phase pion];
    nonzero[tag <> ".detect_missing_i", wrong - phase pion];
    raw[tag <> ".missing_i_ym", wrong]
  ]
];

physicalCut[] := Module[
  {path = momenta[8, tau], cut = {1, 2, 3}, parent, k, g, list, sCut, ymRes,
    pionRes, left, right, gL, gR, ymL, ymR, jL, jR, pionL, pionR, projector, q},
  parent = Total[path[[cut]]];
  sCut = Expand[bivectorDot[parent, parent]];
  equal["cut8.simple_transverse_crossing", sCut, tau]; raw["cut8.s123", sCut];
  require["cut8.path_mass_shell", Map[Expand, Diagonal[physicalGram[path]]] === ConstantArray[0, 8]];
  require["cut8.path_conservation", Expand[Total[path]] === ConstantArray[0, 4]];
  k = path /. tau -> 0;
  parent = parent /. tau -> 0;
  g = physicalGram[k];
  list = channels[g];
  require["cut8.only_s123_vanishes", First /@ Select[list, Last[#] === 0 &] === {cut}];
  raw["cut8.other_channels_nonzero", Length[list] - 1];
  ymRes = amp[ymFromDiagrams[g, {1, 6}, "YM", cut]];
  pionRes = amp[cayleyFromDiagrams[g, cut]];
  nonzero["cut8.nonzero_ym_residue", ymRes];
  nonzero["cut8.nonzero_pion_residue", pionRes];
  raw["cut8.ym_residue", ymRes]; raw["cut8.cayley_residue", pionRes];

  left = Join[k[[1 ;; 3]], {-parent}];
  right = Join[k[[4 ;; 8]], {parent}];
  require["cut8.lower_conservation", Total[left] === Total[right] === ConstantArray[0, 4]];
  gL = physicalGram[left]; gR = physicalGram[right];
  require["cut8.side1.channels_nonzero", AllTrue[channels[gL][[All, 2]], # =!= 0 &]];
  require["cut8.side2.channels_nonzero", AllTrue[channels[gR][[All, 2]], # =!= 0 &]];
  {ymL, jL} = Take[ymFromDiagrams[gL, {1, 4}], 2];
  {ymR, jR} = Take[ymFromDiagrams[gR, {3, 6}], 2];
  pionL = amp[cayleyFromDiagrams[gL]]; pionR = amp[cayleyFromDiagrams[gR]];
  raw["cut8.ym_left", ymL]; raw["cut8.ym_right", ymR];
  raw["cut8.cayley_left", pionL]; raw["cut8.cayley_right", pionR];
  raw["cut8.ym_product", ymL ymR]; raw["cut8.cayley_product", pionL pionR];
  equal["cut8.positive_YM_sewing", ymRes, ymL ymR];
  equal["cut8.negative_Cayley_sewing", pionRes, -pionL pionR];
  nonzero["cut8.reject_negative_YM_sewing", ymRes + ymL ymR];
  nonzero["cut8.reject_positive_Cayley_sewing", pionRes - pionL pionR];
  equal["cut8.left_conversion", ymL, pionL];
  equal["cut8.right_conversion", ymR, -pionR];
  equal["cut8.full_conversion", ymRes, pionRes];

  require["cut8.left_in_trace_direction", jL === ymL UnitVector[9, 9]];
  require["cut8.right_in_trace_direction", jR === ymR UnitVector[13, 13]];
  q = k[[4]];
  equal["cut8.null_reference", bivectorDot[q, q], 0];
  nonzero["cut8.null_reference_not_collinear", bivectorDot[parent, q]];
  (* Both currents are orthogonal to the physical momenta K and q. *)
  projector = Last[jL] Last[jR];
  equal["cut8.projector_equals_residue", projector, ymRes];
  raw["cut8.vector_projector", projector]
];

helicityNormalization[n_] := Module[
  {tag = "ref07.helicity" <> ToString[n], left, right, p, e, allPlus, allMinus,
    ref = {1, 7}, refTilde = {1, 13}, outer, denominator, parkeTaylor, g, basis,
    momBasis, polBasis, bg, ward, wardBasis, cubicWard},
  {left, right} = If[n === 3,
    {{{1, 0}, {0, 1}, {-1, -1}}, ConstantArray[{2, 1}, 3]}, spinors[n, None]];
  outer[a_, b_] := Flatten[Outer[Times, a, b]];
  p = MapThread[outer, {left, right}];
  allPlus = MapThread[outer[ref, #2]/Det[{ref, #1}] &, {left, right}];
  allMinus = MapThread[-outer[#1, refTilde]/Det[{#2, refTilde}] &, {left, right}];
  e = Join[Take[allMinus, 2], Drop[allPlus, 2]];
  require[tag <> ".unit_pairs", MapThread[2 bivectorDot[#1, #2] &, {allPlus, allMinus}] ===
    ConstantArray[-1, n]];
  require[tag <> ".transverse", MapThread[bivectorDot, {p, e}] === ConstantArray[0, n]];
  denominator = Times @@ MapThread[Det[{#1, #2}] &, {left, RotateLeft[left]}];
  nonzero[tag <> ".angle_denominator", denominator];
  require[tag <> ".all_channels_nonzero", AllTrue[Last /@ channels[physicalGram[p]], # =!= 0 &]];
  parkeTaylor = Det[Take[left, 2]]^4/denominator;
  g = 2 physicalGram[Join[p, e]];
  basis = IdentityMatrix[2 n];
  momBasis = Take[basis, n]; polBasis = Drop[basis, n];
  bg = amp[ymTreeSum[g, momBasis, polBasis, "YM", {}]];
  equal[tag <> ".literal_ratio_two", bg, 2 parkeTaylor];
  raw[tag <> ".bg", bg]; raw[tag <> ".parke_taylor", parkeTaylor];
  wardBasis = ReplacePart[polBasis, 3 -> momBasis[[3]]];
  ward = amp[ymTreeSum[g, momBasis, wardBasis, "YM", {}]];
  equal[tag <> ".ward", ward, 0]; raw[tag <> ".ward", ward];
  If[n === 4,
    cubicWard = amp[ymTreeSum[g, momBasis, wardBasis, "Cubic", {}]];
    nonzero[tag <> ".reject_missing_quartic", cubicWard];
    raw[tag <> ".cubic_only_ward", cubicWard]
  ]
];

symbolicFour[];
regularSample[4, {{1, 2}, {1, 3}}];
regularSample[6, {{1, 2}, {1, 4}, {3, 6}}];
regularSample[8, {{1, 2}, {1, 6}, {3, 7}}];
physicalCut[];
Scan[helicityNormalization, {3, 4, 5, 6, 8}];
Print[ExportString[<|"cas" -> $Version, "data" -> $raw, "checks" -> $checks|>, "RawJSON"]];
