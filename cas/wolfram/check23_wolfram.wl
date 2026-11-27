(* Independent exact check by skew Gaussian elimination. *)
Module[{here, data, number, encode, pfaffian, reduced, minor, psi, results},
  here = Directory[];
  data = Import[FileNameJoin[{here, "check23-exact-inputs.json"}], "RawJSON"];
  If[!AssociationQ[data], Exit[1]];
  number[x_String] := ToExpression[x];
  number[x_Integer] := x;
  encode[x_Rational] := ToString[x, InputForm];
  encode[x_Association] := Map[encode, x];
  encode[x_List] := Map[encode, x];
  encode[x_] := x;
  pfaffian[m_] := Module[{size = Length[m], k, q, moved, pivot, a, b, tail, sign = 1},
    If[size == 0, Return[1]];
    k = SelectFirst[Range[2, size], m[[1, #]] != 0 &, Missing["NoPivot"]];
    If[MissingQ[k], Return[0]];
    q = Range[size];
    If[k != 2, q[[{2, k}]] = q[[{k, 2}]]; sign = -1];
    moved = m[[q, q]];
    pivot = moved[[1, 2]];
    If[size == 2, Return[sign pivot]];
    a = moved[[1, 3 ;; size]];
    b = moved[[2, 3 ;; size]];
    tail = moved[[3 ;; size, 3 ;; size]];
    sign pivot pfaffian[tail + (Outer[Times, b, a] - Outer[Times, a, b])/pivot]
  ];
  reduced[input_] := Module[{z, kk, n, matrix, labelPairs, values},
    z = number /@ input["z"];
    kk = Map[number, input["kk"], {2}];
    n = Length[z];
    matrix = Table[If[a == b, 0, kk[[a, b]]/(z[[a]] - z[[b]])], {a, n}, {b, n}];
    labelPairs = Subsets[Range[n], {2}];
    values = Map[Function[p, With[{other = Complement[Range[n], p]},
      (-1)^Total[p] pfaffian[matrix[[other, other]]]/(z[[p[[1]]]] - z[[p[[2]]]])]], labelPairs];
    <|"values" -> values, "kernel_one" -> matrix.ConstantArray[1, n], "kernel_z" -> matrix.z|>
  ];
  minor[input_] := Module[{matrix, x, y, n, labelPairs, cofactor, wedge},
    matrix = Map[number, input["matrix"], {2}];
    x = number /@ input["x"];
    y = number /@ input["y"];
    n = Length[x];
    labelPairs = Subsets[Range[n], {2}];
    cofactor = Map[Function[p, With[{other = Complement[Range[n], p]},
      (-1)^Total[p] pfaffian[matrix[[other, other]]]]], labelPairs];
    wedge = Map[Function[p, x[[p[[1]]]] y[[p[[2]]]] - x[[p[[2]]]] y[[p[[1]]]]], labelPairs];
    <|"cofactors" -> cofactor, "x_kernel" -> matrix.x, "y_kernel" -> matrix.y,
      "residuals" -> Outer[Times, cofactor, wedge] - Outer[Times, wedge, cofactor]|>
  ];
  psi[input_] := <|"value" -> pfaffian[Map[number, input["matrix"], {2}]]|>;
  results = <|"wolfram" -> $Version, "minor" -> (minor /@ data["minor"]),
    "reduced" -> (reduced /@ data["reduced"]), "psi" -> (psi /@ data["psi"])|>;
  results = encode[results];
  If[Export[FileNameJoin[{here, "check23-wolfram-results.json"}], results, "RawJSON"] === $Failed, Exit[1]];
  Print[$Version, "  cases (minor/reduced/Psi) = ",
    Length /@ Lookup[results, {"minor", "reduced", "psi"}]];
]
