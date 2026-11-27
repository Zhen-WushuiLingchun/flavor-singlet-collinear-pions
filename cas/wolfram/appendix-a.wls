(* Dense exact Wolfram recomputation of the frozen tree calculations.
   The metric incorporates the orthogonal physical, copy and anchor spaces.
   Rational functions are reduced as they enter each current. *)
ClearAll["Global`*"];

parse[x_Integer] := x;
parse[x_String] := Module[{parts = StringSplit[x, "/"], signed},
  signed[s_] := If[StringStartsQ[s, "-"], -FromDigits[StringDrop[s, 1]], FromDigits[s]];
  If[Length[parts] == 1, signed[First[parts]], signed[First[parts]]/FromDigits[Last[parts]]]
];
canonical[x_] := ToString[x, InputForm];
encode[x_Rational] := canonical[x];
encode[x_Association] := Map[encode, x];
encode[x_List] := Map[encode, x];
encode[x_] := x;

reduce[x_] := If[NumberQ[x], x, Cancel[Together[x]]];
inverse[x_] := If[TrueQ[reduce[x] == 0], 0, reduce[1/x]];
vectorReduce[v_] := reduce /@ v;
parts[word_, arity_] := If[Length[word] < arity, {},
  TakeList[word, Differences[Join[{0}, #, {Length[word]}]]] & /@
    Subsets[Range[Length[word] - 1], {arity - 1}]
];
oddParts[word_] := Join @@
  Table[Select[parts[word, arity], AllTrue[#, OddQ[Length[#]] &] &],
    {arity, 3, Length[word], 2}];

ymTree[k_, gram_, word_, anchors_, overrides_] := Module[
  {d = Length[gram], dr, p, e, dot, mom, vectorZero, current, numerator, cubic, quartic},
  dr = ArrayFlatten[{{gram, 0, 0}, {0, -gram, 0}, {0, 0, {{1}}}}];
  vectorZero = ConstantArray[0, 2 d + 1];
  p[r_] := Join[k[r], ConstantArray[0, d + 1]];
  e[r_] := If[KeyExistsQ[overrides, ToString[r]], overrides[ToString[r]],
    If[MemberQ[anchors, r], UnitVector[2 d + 1, 2 d + 1],
      Join[ConstantArray[0, d], k[r], {0}]]];
  dot[u_, v_] := reduce[u . dr . v];
  mom[w_] := mom[w] = Total[p /@ w];
  cubic[a_, b_] := With[{u = current[a], v = current[b], pa = mom[a], pb = mom[b]},
    dot[u, v] (pa - pb) + 2 dot[u, pb] v - 2 dot[v, pa] u];
  quartic[a_, b_, c_] := With[{u = current[a], v = current[b], w = current[c]},
    2 dot[u, w] v - dot[u, v] w - dot[v, w] u];
  numerator[w_] := vectorReduce[Total@Join[{vectorZero},
    (cubic @@ # & /@ parts[w, 2]), (quartic @@ # & /@ parts[w, 3])]];
  current[w_] := current[w] = If[Length[w] == 1, e[First[w]],
      vectorReduce[inverse[dot[mom[w], mom[w]]] numerator[w]]];
  dot[numerator[Most[word]], e[Last[word]]]
];

cayleyTree[k_, gram_, word_, explicitTreeSum_] := Module[
  {momentum, square, vertex, current, numerator, weights, termWeights, w = Most[word]},
  momentum[ws_] := momentum[ws] = Total[k /@ ws];
  square[u_] := reduce[u . gram . u];
  vertex[split_] := (-1)^((Length[split] - 1)/2) square[Total[momentum /@ split[[1 ;; -1 ;; 2]]]];
  numerator[ws_] := reduce@Total[(vertex[#] (Times @@ (current /@ #))) & /@ oddParts[ws]];
  current[ws_] := current[ws] = If[Length[ws] == 1, 1,
    -reduce[inverse[square[momentum[ws]]] numerator[ws]]];
  weights[ws_] := weights[ws] = If[Length[ws] == 1, {1},
    -inverse[square[momentum[ws]]] termWeights[ws]];
  termWeights[ws_] := Join @@
    Function[split, vertex[split] ((Times @@ # &) /@ Tuples[weights /@ split])] /@ oddParts[ws];
  If[explicitTreeSum,
    With[{terms = termWeights[w]}, <|"value" -> canonical[numerator[w]],
      "tree_sum" -> canonical[Total[terms]], "trees" -> Length[terms]|>],
    numerator[w]]
];

linearBlocks[word_] := Flatten[
  Table[Take[Most[word], {i, i + width - 1}],
    {width, 2, Length[word] - 2}, {i, 1, Length[word] - width}], 1];
cyclicBlocks[word_] := Join @@ Table[
  Table[Take[RotateLeft[word, i], width], {width, 2, Length[word] - 2}],
  {i, 0, Length[word] - 1}];
val[x_] := If[TrueQ[x == 0], Null,
  Exponent[Numerator[x], t, Min] - Exponent[Denominator[x], t, Min]];
laurent[x_, order_] := canonical[SeriesCoefficient[x, {t, 0, order}]];

evaluate[row_] := Module[
  {word = row["word"], kind = row["kind"], anchors, gram, g0, g1, k, override, channel,
   tree, y, a, product, result, cut, ell, hard, pos, adjacent, get, conserved, rowSoft,
   hardChannels, adjacentSlopes, zeroOthers, fraction, coefficients, regularSamples},
  get[key_, fallback_] := Lookup[row, key, fallback];
  anchors = get["anchors", {}];
  If[KeyExistsQ[row, "metric"], gram = Map[parse, row["metric"], {2}],
    g0 = Map[parse, row["twiceGram0"], {2}]/2;
    g1 = Map[parse, get["twiceGram1", 0 g0], {2}]/2;
    gram = g0 + t g1];
  k[r_] := parse /@ row["momenta"][ToString[r]];
  override = (parse /@ # &) /@ get["polarization", <||>];
  channel[w_] := With[{p = Total[k /@ w]}, Expand[p . gram . p]];
  y := ymTree[k, gram, word, anchors, override];
  a := cayleyTree[k, gram, word, False];
  Switch[kind,
    "YM", canonical[y],
    "Cayley", If[TrueQ[get["expand", False]], cayleyTree[k, gram, word, True], canonical[a]],
    "soft",
      ell = row["soft_leg"]; hard = DeleteCases[word, ell]; pos = First@FirstPosition[word, ell];
      adjacent = Extract[word, List /@ (1 + Mod[{pos - 2, pos}, Length[word]])];
      conserved = Total[k /@ word] == ConstantArray[0, Length[gram]];
      rowSoft = AllTrue[word, Function[r, (k[ell] . g0 . k[r]) == 0]];
      hardChannels = (channel[#] /. t -> 0) & /@ cyclicBlocks[hard];
      adjacentSlopes = Coefficient[channel[{ell, #}], t, 1] & /@ adjacent;
      {result, fraction} = {y, a};
      <|"orders" -> (val /@ {result, fraction}), "first" -> (laurent[#, 1] & /@ {result, fraction}),
        "difference" -> canonical[reduce[result - (-1)^(Length[word]/2) fraction]],
        "domain" -> (conserved && rowSoft &&
          AllTrue[word, Function[r, k[r] . gram . k[r] == 0]] &&
          FreeQ[hardChannels, 0] && FreeQ[adjacentSlopes, 0])|>,
    "polynomial",
      tree = If[row["tree"] == "YM", y, a];
      product = Times @@ (channel /@ DeleteCases[linearBlocks[word], row["omit"]]);
      result = reduce[product tree];
      regularSamples = AllTrue[parse /@ row["samples"],
        Function[x, FreeQ[(channel /@ linearBlocks[word]) /. t -> x, 0]]];
      coefficients = If[PolynomialQ[result, t],
        canonical /@ Table[Coefficient[result, t, j], {j, 0, row["degree_bound"]}], Null];
      <|"samples" -> (canonical[result /. t -> #] & /@ (parse /@ row["samples"])),
        "coefficients" -> coefficients, "regular_samples" -> regularSamples,
        "degree" -> If[PolynomialQ[result, t], Exponent[result, t], Null]|>,
    "cut_order" | "cut_diff" | "witness_cut",
      cut = row["cut"];
      zeroOthers = Select[DeleteCases[linearBlocks[word], cut], (channel[#] /. t -> 0) == 0 &];
      {result, fraction} = {y, a};
      If[kind == "witness_cut", (laurent[channel[cut] #, 0] &) /@ {result, fraction},
        <|"orders" -> (val /@ {result, fraction}),
          "minus_one" -> (laurent[#, -1] & /@ {result, fraction}),
          "other_poles_at_0" -> zeroOthers,
          "selected_transverse" -> ((channel[cut] /. t -> 0) == 0 && Coefficient[channel[cut], t, 1] != 0),
          "difference_numerator_at_0" -> laurent[
            Times @@ (channel /@ linearBlocks[word]) (result - (-1)^(Length[word]/2) fraction), 0]|>]
  ]
];

inputs = Import["inputs.json", "RawJSON"];
result = Association@KeyValueMap[(#1 -> (evaluate /@ #2)) &, inputs];
If[Export["wolfram-results.json", encode[<|"version" -> $Version, "results" -> result|>],
    "RawJSON"] === $Failed, Exit[1]];
Print[ExportString[<|"version" -> $Version, "rows" -> Map[Length, result]|>, "RawJSON"]];

