(* Exact checks for the displayed three-pion current and its six-pion use.
   Same mathematical formulas as the SymPy check; not an independent
   action derivation or all-multiplicity proof. *)
ClearAll[t, a, b, c];
ts = Array[t, 6];
cyc[j_] := 1 + Mod[j - 1, 6];
v6 = -Total[Table[Times @@ ts[[cyc /@ Range[j, j + 3]]], {j, 6}]]/12;
w6 = Times @@ ts[[{1, 3, 5}]] Total[ts[[{2, 4, 6}]]]/12;
localPieces = Table[
  With[{block = cyc /@ Range[j, j + 2]},
    Total[ts[[block]]] Times @@ ts[[Complement[Range[6], block]]]/12],
  {j, {2, 4, 6}}];
expected = Expand[w6 - v6];
actual = Expand[Total[localPieces]];
encode[p_] := SortBy[
  ({First[#], ToString[Last[#], InputForm]} & /@ CoefficientRules[p, ts]), First];
result = <|
  "engine" -> "Wolfram", "version" -> $Version,
  "scope" -> "Exact finite algebraic examples only; s_ijk != 0 for current evaluation",
  "current_residual" -> ToString[Together[-(a + c)/(a + b + c) - (b/(a + b + c) - 1)], InputForm],
  "six_pion_residual" -> ToString[Expand[expected - actual], InputForm],
  "wrong_current_sign_residual" -> ToString[Together[-(a + c)/(a + b + c) - (b/(a + b + c) + 1)], InputForm],
  "wrong_exchange_sign_detected" -> (Expand[expected + actual] =!= 0),
  "contact_difference_coefficients" -> encode[expected],
  "current_local_pieces_coefficients" -> encode[actual]
|>;
Print[ExportString[result, "RawJSON"]];
If[result["current_residual"] =!= "0" || result["six_pion_residual"] =!= "0" ||
  result["wrong_current_sign_residual"] =!= "-2" || !result["wrong_exchange_sign_detected"], Exit[1]];
