(* Exact six-point audit from the Ref18 perturbiner EOM.
   This implementation first grows the entire noncommutative integrand-word
   polynomial for each integration word; it does not start from a P2 table.
   CHECK lines are residuals and DATA lines contain exact comparison payloads. *)

freeVariables = {s12, s13, s14, s23, s24, s34, s25, s35, s45};
chartVariables = {s12, s13, s14, s23, s24, x};
pathVariables = {tau};
words = Permutations[{2, 3, 4}];
wordKey[word_List] := StringJoin[ToString /@ word];
wordNames = wordKey /@ words;

pathInputs = {
  {{{1, 1}, {0, 1}, {1, 0}, {1, 2}, {2, 1}, {1, 3}}, {{1, 2}, {2, -1}, {1, 1}, {2, -3}}},
  {{{1, -1}, {2, 1}, {0, 1}, {1, 2}, {1, 1}, {1, -2}}, {{2, 3}, {-1, 4}, {3, 2}, {2, -1}}}
};

reducedFraction[value_] := Cancel[Together[value]];

packed[value_, variables_List] := Module[{reduced, numerator, denominator, scale, text},
  reduced = reducedFraction[value];
  If[reduced === 0, Return["0"]];
  numerator = Reverse@SortBy[CoefficientRules[Numerator[reduced], variables], First];
  denominator = Reverse@SortBy[CoefficientRules[Denominator[reduced], variables], First];
  scale = denominator[[1, 2]];
  text[rules_] := StringRiffle[
    (StringRiffle[ToString /@ #[[1]], ","] <> ":" <>
      ToString[#[[2]]/scale, InputForm]) & /@ rules, ";"];
  text[numerator] <> "/" <> text[denominator]
];

checks = 0;
failures = {};
check[key_, value_, variables_: freeVariables] := Module[{residual = packed[value, variables]},
  ++checks;
  Print["CHECK|", key, "|", residual];
  If[residual =!= "0", AppendTo[failures, key]]
];
data[key_, value_, variables_: freeVariables] := Print["DATA|", key, "|", packed[value, variables]];
require[condition_, name_] := If[!TrueQ[condition], Print["ERROR|", name]; Exit[2]];

deconcatenate[word_List, size_Integer] := Module[{cuts},
  Table[
    cuts = Join[{0}, internal, {Length[word]}];
    Table[Take[word, {cuts[[i]] + 1, cuts[[i + 1]]}], {i, size}],
    {internal, Subsets[Range[Length[word] - 1], {size - 1}]}
  ]
];

wordAdd[parts__Association] := Merge[{parts}, Total];
wordScale[scale_, part_Association] := Map[scale # &, part];
wordProduct[left_Association, right_Association] := Module[{products},
  products = Flatten[KeyValueMap[Function[{first, a},
    KeyValueMap[Function[{second, b}, first <> second -> a b], right]], left], 1];
  Association @@ products
];
wordBracket[left_Association, right_Association] :=
  wordAdd[wordProduct[left, right], wordScale[-1, wordProduct[right, left]]];

bgMatrices[pair_, labels_List] := Module[
  {orderings, splitLeg, channel, cross, current, amputated, coefficient, inverse,
   z0, z2, kernel},
  orderings = Permutations[labels];
  splitLeg = Length[labels] + 2;
  channel[word_] := Total[pair @@@ Subsets[word, {2}]];
  cross[left_, right_] := Total[Flatten[Outer[pair, left, right]]];
  current[word_List] := current[word] = If[Length[word] == 1,
    {Association[wordKey[word] -> 1], <||>},
    Module[{propagator = channel[word]},
      require[reducedFraction[propagator] =!= 0, "BG channel identically zero for " <> wordKey[word]];
      (Map[reducedFraction[#/propagator] &, #] &) /@ amputated[word]
    ]
  ];
  amputated[word_List] := amputated[word] = Module[
    {lead = <||>, weight2 = <||>, a, b, ca, cb, cc, cd},
    Do[
      {a, b} = current /@ blocks;
      lead = wordAdd[lead, wordBracket[a[[1]], b[[1]]]];
      weight2 = wordAdd[weight2, wordBracket[a[[2]], b[[1]]], wordBracket[a[[1]], b[[2]]]],
      {blocks, deconcatenate[word, 2]}
    ];
    Do[
      {ca, cb, cc} = First /@ (current /@ blocks);
      weight2 = wordAdd[weight2,
        wordScale[-cross[blocks[[2]], blocks[[3]]], wordBracket[wordBracket[ca, cb], cc]],
        wordScale[cross[blocks[[1]], blocks[[2]]], wordBracket[ca, wordBracket[cc, cb]]]],
      {blocks, deconcatenate[word, 3]}
    ];
    Do[
      {ca, cb, cc, cd} = First /@ (current /@ blocks);
      weight2 = wordAdd[weight2, wordBracket[wordBracket[ca, cb], wordBracket[cd, cc]],
        wordScale[-1, wordBracket[wordBracket[ca, cc], wordBracket[cd, cb]]]],
      {blocks, deconcatenate[word, 4]}
    ];
    {lead, weight2}
  ];
  coefficient[beta_, gamma_, order_] := reducedFraction@Lookup[
    amputated[Join[{1}, beta, {splitLeg}]][[order]],
    wordKey[Join[{splitLeg, 1}, gamma]], 0];

  (* Ref18 (2.16) with the dual-basis minus sign fixed by four points. *)
  inverse[{}, {}] = 1;
  inverse[first_List, second_List] := Module[{last, before},
    last = Last[first];
    before = Take[second, First@FirstPosition[second, last] - 1];
    (pair[1, last] + Total[(pair[#, last] &) /@ before]) *
      inverse[Most[first], DeleteCases[second, last]]
  ];
  z0 = Table[coefficient[beta, gamma, 1], {beta, orderings}, {gamma, orderings}];
  z2 = Table[coefficient[beta, gamma, 2], {beta, orderings}, {gamma, orderings}];
  kernel = Table[-inverse[gamma, delta], {gamma, orderings}, {delta, orderings}];
  {z0, z2, kernel}
];

matrixEntries[matrix_, callback_] := Do[
  callback[wordNames[[i]] <> "_" <> wordNames[[j]], i, j, matrix[[i, j]]],
  {i, Length[matrix]}, {j, Length[First[matrix]]}
];

freePair[i_Integer, i_Integer] := 0;
freePair[i_Integer, j_Integer] /; i > j := freePair[j, i];
MapThread[(freePair[First[#1], Last[#1]] = #2) &, {{{1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4},
     {3, 4}, {2, 5}, {3, 5}, {4, 5}}, freeVariables}];
freePair[1, 5] = -Total[freeVariables];
Do[freePair[i, 6] = -Total[freePair[i, #] & /@ Range[5]], {i, 5}];

cayleyAmplitude[word_List, pair_] := Module[{channel, join, current},
  channel[labels_] := Total[pair @@@ Subsets[labels, {2}]];
  current[labels_List] := current[labels] = If[Length[labels] == 1, 1,
    -join[labels]/channel[labels]];
  join[labels_List] := Total[Flatten[Table[
    (-1)^((size - 1)/2) *
      channel[Flatten[blocks[[1 ;; ;; 2]]]] * (Times @@ (current /@ blocks)),
    {size, 3, Length[labels], 2},
    {blocks, Select[deconcatenate[labels, size], AllTrue[#, OddQ[Length[#]] &] &]}
  ]]];
  reducedFraction[join[Most[word]]]
];

cayleySixDisplay[{o_, i_, j_, k_, a_, b_}, pair_] := Module[{channel},
  channel[labels_] := Total[pair @@@ Subsets[labels, {2}]];
  channel[{o, j, a}] - pair[o, j] pair[k, b]/channel[{o, i, j}]
    - pair[j, a] pair[i, b]/channel[{j, k, a}] - pair[o, a] pair[i, k]/channel[{i, j, k}]
];

endpointRows[genericPeriod_] := Module[
  {a = s12, b = s13, c = s14, d = s23, e = s24, f, hard, pair, channel, t,
   t1, t2, t3, t4, guard, period, column, k1, k3, g1, g2, g3, r3, mix, h3,
   rho, i, j, k, key, fullWord, actual, allowed, q, phase, eta, jks, chargeProduct, bare,
   periodCorrection, minor, witness, publishedLead, residue, cutSpecs, cutRule},
  f = -(a+b+c+d+e);
  hard[i_Integer, i_Integer] := 0;
  hard[i_Integer, j_Integer] /; i > j := hard[j, i];
  {hard[1, 2], hard[1, 3], hard[1, 4], hard[2, 3], hard[2, 4], hard[3, 4]} =
    {a, b, c, d, e, f};
  t[i_Integer] := -Total[hard[i, #] & /@ Range[4]];
  {t1, t2, t3, t4} = t /@ Range[4];
  guard[i_Integer] := hard[1, i] + (hard @@ DeleteCases[{2, 3, 4}, i]);
  pair[i_Integer, i_Integer] := 0;
  pair[i_Integer, j_Integer] /; i > j := pair[j, i];
  pair[5, 6] = 0;
  pair[i_Integer, j_Integer] /; i < j && j <= 4 := hard[i, j];
  pair[i_Integer, 5] := x t[i];
  pair[i_Integer, 6] := (1-x) t[i];
  channel[labels_] := Total[pair @@@ Subsets[labels, {2}]];

  period = genericPeriod /. {s34 -> f, s25 -> t2/2, s35 -> t3/2, s45 -> t4/2};
  column = k1 = k3 = ConstantArray[0, 6];
  Do[
    rho = words[[pos]];
    {i, j, k} = rho;
    key = wordNames[[pos]];
    fullWord = Join[{1}, rho, {5, 6}];
    actual = cayleyAmplitude[fullWord, pair];
    check["A6_at_split_recursion_" <> key, actual - cayleySixDisplay[fullWord, pair], chartVariables];
    check["A6_three_term_cancellation_" <> key,
      channel[{1, j, 5}] - (1-x) hard[1, j] - x hard[i, k], chartVariables];
    check["C6_arbitrary_split_" <> key,
      actual + x (1-x) t[i] t[j]/((1-x) hard[j, k] + x hard[1, i]), chartVariables];
    column[[pos]] = actual /. x -> 1/2;
    check["C6_equal_split_" <> key, column[[pos]] + t[i] t[j]/(2 guard[i]), chartVariables];
    data["C6_" <> key, column[[pos]], chartVariables];
    allowed = Select[Most[rho], # < k &] === Range[2, k-1] &&
      Select[Most[rho], # > k &] === Reverse[Range[k+1, 4]];
    q = t[k]/2;
    phase = q + Total[t /@ Range[k+1, 4]] +
      Total[hard @@@ Select[Subsets[rho, {2}], #[[1]] > #[[2]] &]];
    eta = (-1)^(6+k);
    If[allowed, k1[[pos]] = eta q; k3[[pos]] = -eta (q phase^2/2 + q^3/6)],
    {pos, 6}
  ];

  g1 = {t4, -t3, 0, 0, -t3, t2};
  g2 = {0, 0, t4, -t2, t3, -t2};
  g3 = (c+e) (b+c) g1 + b e g2 - t1 t4 guard[2] UnitVector[6, 1];
  r3 = Lookup[<|
    (* Appearance order in Ref07 Eq. (5.13), p. 25. *)
    "234" -> a t4 (a-t4),
    "243" -> a (f+t4) (a-f-t4),
    "324" -> t4 (a+d) (a+d-t4),
    "432" -> -(a-f+t1) (-d+t4+t1) (-a-d+f+t4),
    "342" -> -(a+d-t4) (d+f-t4-t1) (a-f+t1),
    "423" -> (a-f-t4) (a-d-f+t1) (-d+t4+t1)
  |>, wordNames];

  mix = reducedFraction /@ (k1 . period);
  h3 = reducedFraction /@ (2 k3 + mix/3);
  Do[
    {i, j, k} = words[[pos]];
    key = wordNames[[pos]];
    check["H1_equals_G1_" <> key, 2 k1[[pos]] - g1[[pos]], chartVariables];
    check["R3_printed_equals_unified_" <> key,
      r3[[pos]] - hard[1, i] t[k] (hard[1, i]-t[k]), chartVariables];
    check["six_H3_equals_R3_" <> key, 6 h3[[pos]] - r3[[pos]], chartVariables];
    data["H3_" <> key, h3[[pos]], chartVariables];
    data["R3_" <> key, r3[[pos]], chartVariables],
    {pos, 6}
  ];
  Do[
    jks = t /@ DeleteCases[{2, 3, 4}, i];
    check["Cubic_pair_kinematics_" <> ToString[i],
      2 hard[1, i] - Total[jks] - guard[i], chartVariables];
    check["Cubic_pair_" <> ToString[i],
      Total@Pick[r3 column, First /@ words, i] + hard[1, i] t2 t3 t4/2, chartVariables],
    {i, 2, 4}
  ];

  chargeProduct = t1 t2 t3 t4;
  check["G1_C6", g1 . column, chartVariables];
  check["G2_C6", g2 . column, chartVariables];
  check["G3_C6", g3 . column - chargeProduct/2, chartVariables];
  check["R3_C6", r3 . column - chargeProduct/2, chartVariables];
  check["H3_C6", h3 . column - chargeProduct/12, chartVariables];
  check["Ref07_unscaled_vs_contour_coefficient", h3 . column/2 - r3 . column/12, chartVariables];
  check["source_coupling", h3 . column - 4 chargeProduct/48, chartVariables];
  data["H3_C6", h3 . column, chartVariables];
  bare = reducedFraction[2 k3 . column];
  periodCorrection = reducedFraction[mix . column/3];
  data["2K3_C6", bare, chartVariables];
  data["K1P2_C6_over3", periodCorrection, chartVariables];
  cutSpecs = {{2, s13 -> -s14-s23-s24}, {4, s14 -> -s23}};
  Do[
    {i, cutRule} = spec;
    residue = reducedFraction[guard[i] bare] /. cutRule;
    require[reducedFraction[residue] =!= 0, "contour residue should be nonzero"];
    data["2K3_C6_residue_d" <> ToString[i], residue, chartVariables];
    check["period_residue_cancels_d" <> ToString[i],
      reducedFraction[guard[i] (bare + periodCorrection)] /. cutRule, chartVariables],
    {spec, cutSpecs}
  ];
  minor = {t2, t4} . (h3 - g3/6)[[3 ;; 4]];
  check["H3_minus_G3_over6_span_obstruction", minor - b t2 t4 (b+e)/6, chartVariables];
  require[reducedFraction[minor] =!= 0, "expected nonzero row-span obstruction"];
  data["H3_minus_G3_over6_span_obstruction", minor, chartVariables];
  witness = Thread[chartVariables -> {1, 2, 3, 4, 5, 0}];
  publishedLead = {t4, t2, 0, 0, t2, -t3} . column;
  KeyValueMap[data["witness_" <> #1, #2 /. witness, chartVariables] &,
    <|"Ref07_Eq5_12_C6" -> publishedLead, "2K3_C6" -> bare,
      "K1P2_C6_over3" -> periodCorrection, "H3_C6" -> h3 . column, "span_obstruction" -> minor|>];
  check["Ref07_Eq5_12_printed_witness", (publishedLead /. witness) + 7, chartVariables];
];

spinorMatrices[input_] := Module[
  {l1, l2, l3, l4, lp, lu, r1, r2, rp, ru, left, right, fixed, recoil},
  {l1, l2, l3, l4, lp, lu} = input[[1]];
  {r1, r2, rp, ru} = input[[2]];
  left = {l1, l2, l3, l4, lp+tau lu, lp-tau lu};
  right = {r1, r2, {0, 0}, {0, 0}, (rp+tau ru)/2, (rp-tau ru)/2};
  fixed = {1, 2, 5, 6};
  (* Project momentum conservation against the other free spinor. *)
  recoil[target_, dual_] := Expand[
    -Total[(Det[{left[[dual]], left[[#]]}] right[[#]]) & /@ fixed]/
      Det[{left[[dual]], left[[target]]}]
  ];
  right[[3]] = recoil[3, 4];
  right[[4]] = recoil[4, 3];
  {left, right, MapThread[Outer[Times, #1, #2] &, {left, right}]}
];

pathChecks[index_, input_, freePeriod_] := Module[
  {left, right, pair, endpoint, norm, key, momenta, lead, z0, z2, kernel, period, substitutions, guard},
  {left, right, momenta} = spinorMatrices[input];
  pair[i_Integer, j_Integer] := Expand[Det[left[[{i, j}]]] Det[right[[{i, j}]]]];
  endpoint[value_] := reducedFraction[value] /. tau -> 0;
  key = "path" <> ToString[index] <> "_";
  Do[check[key <> "null_" <> ToString[i], Det[momenta[[i]]], pathVariables], {i, 6}];
  Do[
    check[key <> "conservation_" <> ToString[a-1] <> ToString[b-1],
      Total[momenta][[a, b]], pathVariables];
    check[key <> "equal_split_" <> ToString[a-1] <> ToString[b-1],
      endpoint[momenta[[5, a, b]] - momenta[[6, a, b]]], pathVariables],
    {a, 2}, {b, 2}
  ];
  norm = endpoint[pair[5, 6]/tau^2];
  require[NumberQ[norm] && norm != 0, "expected a nonzero quadratic coefficient of s56"];
  data[key <> "s56", pair[5, 6], pathVariables];
  Do[
    guard = Total[pair @@@ Subsets[block, {2}]];
    require[reducedFraction[guard] =!= 0, "path BG channel identically zero for " <> wordKey[block]];
    If[block =!= {1, 2, 3, 4},
      require[endpoint[guard] =!= 0, "unexpected endpoint zero of " <> wordKey[block]]],
    {size, 2, 4}, {block, Subsets[Range[5], {size}]}
  ];
  {z0, z2, kernel} = bgMatrices[pair, {2, 3, 4}];
  period = Map[reducedFraction, z2 . kernel, {2}];
  matrixEntries[z0 . kernel,
    Function[{name, i, j, value}, check[key <> "Z0S_" <> name,
      value - Boole[i == j], pathVariables]]];
  substitutions = Thread[freeVariables ->
    (pair @@@ {{1,2}, {1,3}, {1,4}, {2,3}, {2,4}, {3,4}, {2,5}, {3,5}, {4,5}})];
  matrixEntries[period, Function[{name, i, j, value}, Module[{den},
    den = Denominator[value];
    check[key <> "P2_denominator_" <> name,
      den/Last[CoefficientList[den, tau]] - 1, pathVariables];
    check[key <> "P2_generic_" <> name, value - (freePeriod[[i, j]] /. substitutions), pathVariables];
    data[key <> "P2_endpoint_" <> name, endpoint[value], pathVariables]
  ]]];
  lead = endpoint[tau^2 z0[[1, 1]]];
  require[NumberQ[lead] && lead != 0, "missing double pole in the generated Z0"];
  data[key <> "tau2_Z0_234_234_endpoint", lead, pathVariables];
  data[key <> "Z0_234_234", z0[[1, 1]], pathVariables];
];

yangMillsBridge[] := Module[
  {left, right, matrices, pair, directions, momenta, metric4, dot, zeros, trace, spin, parentHalf,
   v3, v4, endpoint, p, q, ep, eq, u, canceled, amplitudes, copies, frozen, key, copyValues,
   strictValues, word, i, lorentzVariables, d0, d1, a0, apole},
  {left, right, matrices} = spinorMatrices[First[pathInputs]];
  pair[i_Integer, j_Integer] := Expand[Det[left[[{i, j}]]] Det[right[[{i, j}]]]];
  directions = Flatten /@ matrices;
  zeros = {0, 0, 0, 0};
  momenta = Join[#, zeros, {0}] & /@ directions;
  spin = Join[zeros, #, {0}] & /@ directions;
  trace = UnitVector[9, 9];
  parentHalf = spin[[5]] /. tau -> 0;
  metric4 = {{0, 0, 0, 1}, {0, 0, -1, 0}, {0, -1, 0, 0}, {1, 0, 0, 0}}/2;
  dot[a_, b_] := a[[1 ;; 4]] . metric4 . b[[1 ;; 4]] -
    a[[5 ;; 8]] . metric4 . b[[5 ;; 8]] + a[[9]] b[[9]];
  v3[pm_, qm_, a_, b_] := dot[a, b] (pm-qm) + dot[a, pm+2 qm] b - dot[b, 2 pm+qm] a;
  v4[a_, b_, c_] := 2 dot[a, c] b - dot[b, c] a - dot[a, b] c;
  endpoint[value_] := Module[{r = reducedFraction[value]},
    require[(Denominator[r] /. tau -> 0) =!= 0, "strict bridge endpoint is singular"];
    r /. tau -> 0
  ];

  {p, q} = momenta[[{5, 6}]];
  {ep, eq} = spin[[{5, 6}]];
  u = (p-q)/(2 tau);
  check["strict_bridge_ea_u", dot[ep, u], pathVariables];
  check["strict_bridge_eb_u", dot[eq, u], pathVariables];
  check["strict_bridge_ea_eb", dot[ep, eq] + pair[5, 6]/2, pathVariables];
  canceled = v3[p, q, ep, eq]/pair[5, 6] + (p-q)/2;
  MapIndexed[check["strict_bridge_canceled_current_" <> ToString[#2[[1]]-1], #1, pathVariables] &, canceled];

  amplitudes[polarizations_] := Module[{momentum, numerator, current, propagator},
    momentum[labels_] := momentum[labels] = Total[momenta[[labels]]];
    propagator[labels_] := Total[pair @@@ Subsets[labels, {2}]];
    current[labels_] := current[labels] = If[Length[labels] == 1,
      polarizations[[First[labels]]], reducedFraction /@ (numerator[labels]/propagator[labels])];
    numerator[labels_] := numerator[labels] = Total@Join[
      (v3[momentum[#[[1]]], momentum[#[[2]]], current[#[[1]]], current[#[[2]]]] &) /@
        deconcatenate[labels, 2],
      (v4 @@ (current /@ #) &) /@ deconcatenate[labels, 3]
    ];
    (reducedFraction[dot[polarizations[[1]], numerator[Join[#, {5, 6}]]]] &) /@ words
  ];
  Do[
    copies = ReplacePart[spin, (# -> trace &) /@ traceLegs];
    frozen = ReplacePart[copies, {5 -> parentHalf, 6 -> parentHalf}];
    key = "strict_bridge_" <> wordKey[traceLegs] <> "_";
    copyValues = amplitudes[copies];
    strictValues = amplitudes[frozen];
    Do[
      word = Join[{1}, words[[i]], {5, 6}];
      check[key <> "YM_plus_Cayley_" <> wordNames[[i]],
        copyValues[[i]] + cayleyAmplitude[word, pair], pathVariables];
      check[key <> "transport_finite_" <> wordNames[[i]],
        endpoint[copyValues[[i]] - strictValues[[i]]], pathVariables];
      data[key <> "reduced_finite_" <> wordNames[[i]], -endpoint[strictValues[[i]]], pathVariables],
      {i, 6}
    ],
    {traceLegs, {{1, 4}, {2, 3}}}
  ];
  lorentzVariables = {d0, d1, a0, apole};
  check["strict_bridge_laurent_finite_coefficient",
    SeriesCoefficient[(d0+tau d1) (apole/tau+a0), {tau, 0, 0}] - (d0 a0+d1 apole),
    lorentzVariables];
];

periodInsertion[] := Module[{x0, x1, x2, c0, c1, c2, relation, equations, entries},
  relation = x0 c0 + (x0+x1) c1 + (x0+x1+x2) c2;
  equations = (Coefficient[Expand[relation], #] &) /@ {x0, x1, x2};
  entries = Table[Coefficient[equation, variable], {equation, equations}, {variable, {c0, c1, c2}}];
  check["period_constant_insertion_full_rank", Det[entries] - 1];
];

Print["VERSION|wolfram|", $Version];
{rawLeading, rawQuadratic, kltKernel} = bgMatrices[freePair, {2, 3, 4}];
genericPeriod = Map[reducedFraction, rawQuadratic . kltKernel, {2}];
matrixEntries[rawLeading . kltKernel,
  Function[{name, i, j, value}, check["free_Z0S_" <> name, value - Boole[i == j]]]];
matrixEntries[genericPeriod, Function[{name, i, j, value}, Module[{den, powers},
  den = Denominator[value];
  check["free_P2_denominator_" <> name, den/First[Reverse@SortBy[CoefficientRules[den, freeVariables], First]][[2]] - 1];
  powers = First /@ CoefficientRules[Numerator[value], freeVariables];
  require[AllTrue[powers, Total[#] == 2 &], "P2 has a nonquadratic term in " <> name];
  data["free_P2_" <> name, value]
]]];
Do[
  cayleyWord = Join[{1}, words[[i]], {5, 6}];
  check["A6_generic_recursion_" <> wordNames[[i]],
    cayleyAmplitude[cayleyWord, freePair] - cayleySixDisplay[cayleyWord, freePair]], {i, 6}
];

fourPair[1, 2] = s12;
fourPair[2, 3] = s23;
fourPair[1, 3] = -s12-s23;
fourPair[i_Integer, j_Integer] /; i > j := fourPair[j, i];
fourVariables = {s12, s23};
{baseLeading, baseQuadratic, baseKLT} = bgMatrices[fourPair, {2}];
check["A4_recursion", cayleyAmplitude[{1, 2, 3, 4}, fourPair] - s12 - s23, fourVariables];
check["four_point_orientation_Z0", baseLeading[[1, 1]] + 1/s12, fourVariables];
check["four_point_beta_BG", (baseQuadratic . baseKLT)[[1, 1]] + s12 s23, fourVariables];
logF = LogGamma[1+alpha s12] + LogGamma[1+alpha s23] - LogGamma[1+alpha (s12+s23)];
check["four_point_beta_logGamma", Expand[6 SeriesCoefficient[logF, {alpha, 0, 2}]/Pi^2] + s12 s23,
  fourVariables];
endpointRows[genericPeriod];
Do[pathChecks[i, pathInputs[[i]], genericPeriod], {i, Length[pathInputs]}];
yangMillsBridge[];
periodInsertion[];
Print["SUMMARY|checks|", checks, "|failures|", Length[failures]];
Exit[Boole[Length[failures] != 0]];
