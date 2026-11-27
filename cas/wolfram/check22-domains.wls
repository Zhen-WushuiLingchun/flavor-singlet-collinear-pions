(* Re-evaluate check_22 part 4, including the full rational difference. *)
Get["appendix-a-core.wls"];

orderedCoefficientList[polynomial_] := If[polynomial === 0, {0}, CoefficientList[polynomial, t]];
canonicalFraction[value_] := Module[{x = reduce[value], denom, leading},
  denom = orderedCoefficientList[Denominator[x]];
  leading = Last[denom];
  <|"numerator" -> (canonical /@ (orderedCoefficientList[Numerator[x]]/leading)),
    "denominator" -> (canonical /@ (denom/leading))|>
];

audit[row_] := Module[
  {word = row["word"], cut = row["cut"], g0, g1, g, blockSquare, blocks, k, y, a, diff,
    x, r, cx, cy, ratio, record},
  g0 = Map[parse, row["twiceGram0"], {2}]/2;
  g1 = Map[parse, row["twiceGram1"], {2}]/2;
  g = g0 + t g1;
  k[i_] := parse /@ row["momenta"][ToString[i]];
  blockSquare[block_, metric_] := With[{p = Total[k /@ block]}, Expand[p . metric . p]];
  blocks = linearBlocks[word];
  y = ymTree[k, g, word, row["anchors"], <||>];
  a = cayleyTree[k, g, word, False];
  diff = reduce[y - (-1)^(Length[word]/2) a];
  record = <|"id" -> row["id"], "n" -> Length[word], "cut" -> cut, "channels" -> blocks,
    "endpoint_channels" -> (canonical[blockSquare[#, g0]] & /@ blocks),
    "selected_slope" -> canonical[blockSquare[cut, g1]],
    "zero_endpoint" -> (g0 == 0 g0), "coefficient_powers" -> Range[-1, 5],
    "difference_coefficients" -> (laurent[diff, #] & /@ Range[-1, 5]),
    "difference" -> canonicalFraction[diff],
    "cleared_difference" -> canonicalFraction[Times @@ (blockSquare[#, g] & /@ blocks) diff],
    "tree_values" -> (canonicalFraction /@ {y, a})|>;
  If[KeyExistsQ[row, "drawn_x"],
    {x, r} = (Map[parse, row[#], {2}]/2 &) /@ {"drawn_x", "drawn_y"};
    cx = blockSquare[cut, x]; cy = blockSquare[cut, r]; ratio = cx/cy;
    Join[record, <|"projection" -> <|"selected_c_x" -> canonical[cx],
      "selected_c_y" -> canonical[cy], "ratio" -> canonical[ratio],
      "draws_proportional" -> (x == ratio r), "endpoint_reproduced" -> (g0 == x - ratio r)|>|>],
    Join[record, <|"endpoint_tree_values" -> (canonical /@ ({y, a} /. t -> 0))|>]]
];

rows = audit /@ Import["inputs.json", "RawJSON"];
If[Export["wolfram-results.json", <|"version" -> $Version, "rows" -> rows|>, "RawJSON"] === $Failed, Exit[1]];
Print[$Version, "  checked rows: ", Length[rows]];

