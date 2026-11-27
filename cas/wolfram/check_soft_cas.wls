(* Independent exact recomputation. The split form is a matrix and all
   Mandelstam variables are entries of its Gram matrix multiplied by two. *)

metric = {{0, 0, 0, 1}, {0, 0, -1, 0}, {0, -1, 0, 0}, {1, 0, 0, 0}};
weights6 = {1, -3, 2, 2, -3, 1};
weights7 = {1, -3, 3, -2, 3, -3, 1};
shifts6 = {9, 11, 21, -9, 1, 3};
shifts7 = {1, 2/3, 4/3, 8, 29/3, 22/3, 6};

SetAttributes[canonical, Listable];
canonical[value_] := ToString[value, InputForm];
curve[t_] := {1, t, t^2, t^3};
momenta[weights_] := MapThread[Times, {weights, curve /@ Range[Length[weights]]}];
gram[ps_] := ps . metric . Transpose[ps];
shift[ps_, coeffs_, zValue_] := MapThread[(1 - #2 zValue) #1 &, {ps, coeffs}];
coefficients[expression_, size_] :=
  canonical[Table[Coefficient[Expand[expression], z, k], {k, 0, size - 1}]];

pointData[ps_] := Module[{n = Length[ps], g = gram[ps]},
  <|
    "momenta" -> canonical[ps],
    "shell" -> canonical[Diagonal[g]],
    "conservation" -> canonical[Total[ps]],
    "quadruple_determinants" -> canonical[Det[ps[[#]]] & /@ Subsets[Range[n], {4}]],
    "pairings" -> canonical[Extract[g, Subsets[Range[n], {2}]]]
  |>
];

conservedTable[n_] := Module[{values, dist},
  values = If[n == 6, {0, 1, 1, -4}, {0, 1, 2, -3}];
  dist[i_, j_] := Min[Abs[i - j], n - Abs[i - j]];
  Table[values[[1 + dist[i, j]]], {i, n}, {j, n}]
];

shiftData[ps_, a_] := Module[
  {n = Length[ps], before, after, free, s, quartic, control, mult, pairResiduals, rootResiduals},
  before = 2 gram[ps];
  after = 2 gram[shift[ps, a, z]];
  free = conservedTable[n];
  s[i_, j_] := after[[i, j]];
  quartic = 2 s[1, 2] s[3, 4] s[5, n] s[2, n] - 3 s[2, 3]^2 s[1, 4] s[5, n]
    + s[3, n]^4 + s[1, n];
  If[n == 6,
    control = s[1, n] s[2, n] s[3, n] s[4, 5];
    mult = Join[ConstantArray[1, n - 1], {3}],
    control = s[1, n] s[2, n] s[3, 4] s[5, 6];
    mult = Join[ConstantArray[1, n - 1], {2}]
  ];
  pairResiduals = Function[ij, Module[{i = ij[[1]], j = ij[[2]]},
      coefficients[s[i, j] - before[[i, j]] (1 - a[[i]] z) (1 - a[[j]] z), 3]]]
    /@ Subsets[Range[n], {2}];
  rootResiduals = Table[
    coefficients[PolynomialRemainder[control, (1 - a[[i]] z)^mult[[i]], z], mult[[i]]],
    {i, n}];
  <|
    "shifts" -> canonical[a],
    "weighted_conservation" -> canonical[Total[MapThread[Times, {a, ps}]]],
    "gram4_on_shell" -> canonical[Det[before[[1 ;; 4, 1 ;; 4]]]],
    "gram5_on_shell" -> canonical[Det[before[[1 ;; 5, 1 ;; 5]]]],
    "gram5_compared_row_sums" -> canonical[Total /@ free],
    "gram5_on_compared_table" -> canonical[Det[free[[1 ;; 5, 1 ;; 5]]]],
    "shifted_pair_residuals" -> pairResiduals,
    "quartic_coefficients" -> coefficients[quartic, 9],
    "control_coefficients" -> coefficients[control, 9],
    "control_multiplicities" -> mult,
    "control_root_residuals" -> rootResiduals,
    "control_singlet_cubic_residual" ->
      coefficients[PolynomialRemainder[control, (1 - Last[a] z)^3, z], 3]
  |>
];

channelDatum[ps_, active_, ell_, parentWeight_] :=
  Module[{q = Total[ps[[active]]] + parentWeight Last[ps]},
    {ell, active, canonical[q . metric . q]}
  ];

channelData[ps_, a_] := Module[{n = Length[ps], soft, ordinary, half},
  soft = Table[shift[ps, a, 1/a[[ell]]], {ell, n}];
  ordinary = Flatten[Table[
    channelDatum[soft[[ell]], #, ell, 0] & /@ Subsets[Delete[Range[n], ell], {2, n - 3}],
    {ell, n}], 1];
  half = Flatten[Table[
    channelDatum[soft[[ell]], #, ell, 1/2] & /@ Subsets[Delete[Range[n - 1], ell], {1, n - 3}],
    {ell, n - 1}], 1];
  <|"ordinary" -> ordinary, "half_parent" -> half|>
];

p6 = momenta[weights6];
p7 = momenta[weights7];
parallel = Join[{First[p6]/3, 2 First[p6]/3}, Rest[p6]];
base = curve /@ Range[3];
opposite = Join[base, -base];

Print[ExportString[
  <|"version" -> $Version,
    "data" -> <|
      "points" -> <|"six" -> pointData[p6], "seven" -> pointData[p7],
        "proportional" -> pointData[parallel], "opposite" -> pointData[opposite]|>,
      "shifts" -> <|"six" -> shiftData[p6, shifts6], "seven" -> shiftData[p7, shifts7]|>,
      "common_shift" -> channelData[p7, shifts7]
    |>
  |>, "RawJSON", "Compact" -> True]];
