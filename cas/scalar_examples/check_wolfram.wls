(* Exact seven-state Adler residual and weak-contact recoil, using the
   published bispinor convention s_ij = det(lambda_i,lambda_j) det(tilde_i,tilde_j). *)
args = Rest[$ScriptCommandLine];
If[Length[args] =!= 2 || FileExistsQ[args[[2]]], Exit[2]];
start = AbsoluteTime[];
adler = Module[{t, softContact, softExchange, residual},
  t = Array[charge, 6];
  softContact = -Total[Table[Times @@ Take[RotateLeft[t, i], 4], {i, 0, 5}]] / 12 /. charge[6] -> 0;
  (* At k6=0 the regular three-pion denominator s_561 equals s_51. *)
  softExchange = (t[[5]] + t[[1]]) (Times @@ t[[2 ;; 4]]) / 12;
  residual = Expand[softContact + softExchange];
  If[residual =!= 0 || Expand[softContact - softExchange] === 0, Exit[3]];
  <|"residual_terms" -> 0|>
];
vertex[charges_, gram_] := Sum[With[{w = RotateLeft[Range[6], i]},
  charges[[w[[1]]]] charges[[w[[2]]]] gram[[w[[3]], w[[4]]]] gram[[w[[5]], w[[6]]]]], {i, 0, 5}];
scaling = Module[{t, pairs, gram, expression, pion, singlet, z},
  t = Array[charge, 6];
  pairs = Subsets[Range[6], {2}];
  gram = Table[If[i === j, 0, pair @@ Sort[{i, j}]], {i, 6}, {j, 6}];
  expression = vertex[t, gram];
  pion = Table[Expand[(expression /. Join[{t[[leg]] -> z t[[leg]]},
    (# -> z #) & /@ (pair @@@ Select[pairs, MemberQ[#, leg] &])]) - z expression], {leg, 6}];
  singlet = Expand[(expression /. Thread[t -> z t]) - z^2 expression];
  If[pion =!= ConstantArray[0, 6] || singlet =!= 0, Exit[8]];
  <|"pion_residuals" -> (ToString /@ pion), "singlet_residual" -> ToString[singlet]|>
];
weak = Module[{data, integer, rat, poly, left, right, momenta, gram, chargeValues,
    contact, coefficients, valuation, z},
  data = Import[args[[1]], "RawJSON"];
  integer[s_String] := Which[
    StringMatchQ[s, DigitCharacter ..], FromDigits[s],
    StringMatchQ[s, "-" ~~ DigitCharacter ..], -FromDigits[StringDrop[s, 1]],
    True, Exit[4]];
  rat[{p_String, q_String}] := integer[p] / integer[q];
  poly[v_List] := Sum[rat[v[[j]]] z^(j - 1), {j, Length[v]}];
  left = Map[poly, data["lambda_coefficients"], {2}];
  right = Map[poly, data["tilde_coefficients"], {2}];
  If[Dimensions[left] =!= {7, 2} || Dimensions[right] =!= {7, 2}, Exit[5]];
  momenta = MapThread[Outer[Times, #1, #2] &, {left, right}];
  If[!AllTrue[momenta, Expand[Det[#]] === 0 &] ||
    Expand[Total[momenta]] =!= ConstantArray[0, {2, 2}] ||
    (momenta[[7]] /. z -> 0) =!= ConstantArray[0, {2, 2}], Exit[6]];
  gram = Table[Det[left[[{i, j}]]] Det[right[[{i, j}]]], {i, 7}, {j, 7}];
  chargeValues = gram[[1 ;; 6, 7]];
  contact = Expand[vertex[chargeValues, gram]];
  coefficients = CoefficientList[contact, z];
  valuation = First[FirstPosition[coefficients, Except[0], {0}, {1}, Heads -> False]] - 1;
  If[valuation =!= 2, Exit[7]];
  <|"seed" -> data["seed"], "valuation" -> valuation,
    "coefficients" -> (ToString[#, InputForm] & /@ coefficients)|>
];
Export[args[[2]], <|"wolfram" -> $Version, "adler" -> adler, "weak_contact" -> weak,
  "soft_scaling" -> scaling, "seconds" -> N[AbsoluteTime[] - start]|>, "RawJSON"];
Exit[0];
