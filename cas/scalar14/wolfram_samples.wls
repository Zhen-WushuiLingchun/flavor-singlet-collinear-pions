(* Exact rational samples of the disk and chiral trees. *)
ClearAll["Global`*"];
$HistoryLength = 0;
$IterationLimit = Infinity;
started = AbsoluteTime[];

If[Length[$ScriptCommandLine] =!= 3,
  Print["Usage: wolframscript -local -file wolfram_samples.wls INPUT_DIRECTORY NEW_OUTPUT_JSON"];
  Exit[2]
];
output = Last[$ScriptCommandLine];
temporary = output <> ".tmp";
If[FileExistsQ[output] || FileExistsQ[temporary], Print["Output already exists"]; Exit[2]];
directory = $ScriptCommandLine[[2]];
input = Import[FileNameJoin[{directory, "hard-grams.json"}], "RawJSON"];
period = Get[FileNameJoin[{directory, "canonical-p2.wl"}]];
permutations = Permutations[Range[2, 6]];
hardWords = Prepend[#, 1] & /@ permutations;
orders = Join[#, {7, 8}] & /@ hardWords;
nonzeroColumns = Select[Range[Length[period]], period[[#]] =!= 0 &];
periodSymbols = DeleteDuplicates[Cases[period, s_Symbol /;
  StringMatchQ[SymbolName[s], "s" ~~ DigitCharacter ..], Infinity]];
periodSubsets = (ToExpression /@ Characters[StringDrop[SymbolName[#], 1]]) & /@ periodSymbols;
require[condition_, message_] := If[!TrueQ[condition], Print[message]; Exit[2]];
require[Length[period] === 120 && Length[input["samples"]] === 5, "Unexpected input dimensions"];

shuffles[{}, b_List] := {b};
shuffles[a_List, {}] := {a};
shuffles[a_List, b_List] := Join[
  Prepend[#, First[a]] & /@ shuffles[Rest[a], b],
  Prepend[#, First[b]] & /@ shuffles[a, Rest[b]]
];
kernelTerms[g_List, hard_List] := Module[{q, s, rho, pos, phase, terms = {}},
  q[i_] := g[[hard[[i]], 7]];
  s[i_, j_] := g[[hard[[i]], hard[[j]]]];
  Do[
    rho = Append[w, ell];
    pos = AssociationThread[rho, Range[Length[rho]]];
    phase = -g[[hard[[1]], 8]] - q[2] + (-1)^ell q[ell] +
      Sum[Sign[pos[j] - pos[j + 1]] (q[j] + q[j + 1]), {j, 3, 5, 2}] +
      Total[Flatten[Table[If[pos[i] > pos[j], s[i, j], 0], {i, 2, 6}, {j, i + 1, 6}]]];
    AppendTo[terms, {Join[{hard[[1]]}, hard[[rho]], {7, 8}], (-1)^ell, q[ell], phase}],
    {ell, 2, 6}, {w, shuffles[Range[2, ell - 1], Reverse[Range[ell + 1, 6]]]}
  ];
  terms
];
oddParts[n_, 1] := If[OddQ[n] && n > 0, {{n}}, {}];
oddParts[n_, k_] := Flatten[
  Table[Prepend[#, a] & /@ oddParts[n - a, k - 1], {a, 1, n - k + 1, 2}], 1
];
blocks[word_, sizes_] := TakeList[word, sizes];
invariant[g_, word_] := Total[Extract[g, #] & /@ Subsets[word, {2}]];
splitGram[g_] := Module[{out = ConstantArray[0, {8, 8}]},
  out[[1 ;; 6, 1 ;; 6]] = g[[1 ;; 6, 1 ;; 6]];
  Do[out[[i, 7]] = out[[7, i]] = out[[i, 8]] = out[[8, i]] = g[[i, 7]]/2, {i, 6}];
  out
];

(* Use the ordered Cayley recursion and evaluate P2 directly on each relabelled basis word. *)
diskValues[gram_] := Module[{g = splitGram[gram], inv, vertexSum, current, tree, periodAction, cubic},
  inv[w_List] := inv[w] = invariant[g, w];
  current[w_List] := current[w] = If[Length[w] === 1, 1,
    require[inv[w] =!= 0, {"Vanishing Cayley denominator", w}]; -vertexSum[w]/inv[w]
  ];
  vertexSum[w_List] := vertexSum[w] = Total[Flatten[Table[
    With[{parts = blocks[w, sizes]},
      (-1)^((k - 1)/2) inv[Flatten[parts[[1 ;; -1 ;; 2]]]] Times @@ (current /@ parts)
    ], {k, 3, Length[w], 2}, {sizes, oddParts[Length[w], k]}]]];
  tree[w_List] := tree[w] = vertexSum[Most[w]];
  periodAction[w_List] := periodAction[w] = Module[{rules},
    rules = Thread[periodSymbols -> (inv[w[[#]]] & /@ periodSubsets)];
    Total[Table[
      (period[[i]] /. rules) tree[Join[{1}, w[[permutations[[i]]]], {7, 8}]],
      {i, nonzeroColumns}
    ]]
  ];
  cubic[{w_, sign_, q_, e_}] :=
    sign ((-q e^2 - q^3/3) tree[w] + (q/3) periodAction[w]);
  Total[cubic /@ kernelTerms[g, #]] & /@ hardWords
];

(* Cyclic matrix units encode the trace. The series uses matrix products. *)
contact[n_] := Module[{m, d, ls, parts},
  m = Normal @ SparseArray[Table[{i, Mod[i, n] + 1} -> 1, {i, n}], {n, n}];
  d = DiagonalMatrix[Array[t, n]].m;
  ls[r_] := 2 I^r Sum[(-1)^a MatrixPower[m, a].d.MatrixPower[m, r - a - 1], {a, 0, r - 1}];
  parts = Select[Tuples[Range[n - 3], 4], Total[#] == n &];
  Expand[Total[(Tr[Dot @@ (ls /@ #)] &) /@ parts]/768]
];
c4 = contact[4];
c6 = contact[6];
vertex[ts_List] := If[Length[ts] == 4, c4, c6] /. Thread[Array[t, Length[ts]] -> ts];
chiralValue[g_, order_] := Module[{ts, exchanges, w, a, b, den},
  ts = g[[order, 7]];
  exchanges = Table[
    w = RotateLeft[order, r];
    a = Take[w, 3];
    b = Drop[w, 3];
    den = invariant[g, a];
    require[den =!= 0, {"Vanishing singlet exchange denominator", a}];
    vertex[Prepend[g[[b, 7]], Total[g[[a, 7]]]]] g[[a[[1]], a[[3]]]]/den,
    {r, 0, 5}
  ];
  vertex[ts] + Total[exchanges]
];
show[x_] := ToString[x, InputForm];
exactRational[s_String] := Module[{},
  require[StringMatchQ[s, RegularExpression["-?[0-9]+(/[1-9][0-9]*)?"]], "Invalid rational input"];
  ToExpression[s]
];
sample[item_] := Module[{g, chiral, disk, residuals},
  require[Dimensions[item["hard_gram"]] === {7, 7}, "Expected seven-leg Gram matrix"];
  g = Map[exactRational, item["hard_gram"], {2}];
  require[g === Transpose[g] && Diagonal[g] === ConstantArray[0, 7] &&
    (Total /@ g) === ConstantArray[0, 7], "Inconsistent massless conserved Gram matrix"];
  chiral = chiralValue[g, #] & /@ hardWords;
  disk = diskValues[g];
  residuals = MapThread[Subtract, {disk, chiral}];
  Print[item["name"], ": ", Count[residuals, 0], " exact zero residuals among ", Length[residuals]];
  <|"name" -> item["name"], "contact_and_exchange" -> (show /@ chiral),
    "disk" -> (show /@ disk), "residuals" -> (show /@ residuals)|>
];
samples = sample /@ input["samples"];
pass = (Expand[c4 - Times @@ Array[t, 4]/12] === 0) &&
  AllTrue[samples, #["residuals"] === ConstantArray["0", 120] &];
result = <|"engine" -> "Wolfram", "version" -> $Version,
  "seconds" -> N[AbsoluteTime[] - started], "status" -> If[pass, "PASS", "FAIL"],
  "four_pion_normalization" -> (Expand[c4 - Times @@ Array[t, 4]/12] === 0),
  "contact4" -> show[c4], "contact6" -> show[c6], "hard_words" -> hardWords,
  "samples" -> samples|>;
require[Check[Export[temporary, result, "RawJSON"], $Failed] =!= $Failed, "Failed to write result"];
require[Check[RenameFile[temporary, output], $Failed] =!= $Failed, "Failed to finalize result"];
Exit[If[pass, 0, 1]];
