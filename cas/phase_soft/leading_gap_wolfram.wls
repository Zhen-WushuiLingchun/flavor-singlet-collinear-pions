(* Independent finite leading-kernel and gap checks on rank > 4 Gram data.
   The determinant/rank and momentum conservation are evaluated from an
   explicit matrix. The ordered tree sum uses all cut masks of each word. *)

assert[label_, statement_] := If[!TrueQ[statement], Print[label, " = ", InputForm[statement]]; Exit[1]];

oddPartitions[word_] := Module[{length = Length[word], ends, chunks},
  Reap[Do[
    ends = Join[{0}, Pick[Range[length-1],IntegerDigits[mask,2,length-1],1], {length}];
    If[Length[ends] >= 4 && AllTrue[Differences[ends],OddQ],
      chunks = Take[word,{#[[1]]+1,#[[2]]}]& /@ Partition[ends,2,1];
      Sow[chunks]],
    {mask,0,2^(length-1)-1}]][[2]] /. {z_List} :> z
];

checkLeading[n_] := Module[
  {h = n-2, hard, open, mixed, pairs, i, j, q, rho, ell, contained, terms, prop, curr, num, am,
   e, ep, rad, cross, rank, minch = <||>, omitted},
  hard = ConstantArray[0,{h,h}];
  pairs = Subsets[Range[h],{2}];
  Do[{i,j}=pairs[[index]]; hard[[i,j]]=hard[[j,i]]=3^(index-1),{index,Length[pairs]}];
  hard[[h-1,h]] -= Total[Flatten[hard]]/2;
  hard[[h,h-1]] = hard[[h-1,h]];
  q = -Total[hard]/2;
  open = ArrayFlatten[{{hard,Transpose[{q,q}]},{{q,q},ConstantArray[0,{2,2}]}}];
  mixed = ArrayFlatten[{{hard,Transpose[{2 q}]},{{2 q},{{0}}}}];
  rank = MatrixRank[mixed];
  assert["rows_sum_zero", AllTrue[Total[open],#==0&]];
  assert["rank", rank==h];

  prop[labels_List] := Total[Flatten[open[[labels,labels]]]]/2;
  curr[labels_List] := curr[labels] = If[Length[labels]==1,1,
    AssociateTo[minch,Sort[labels] -> prop[labels]];
    assert["nonzero_propagator", prop[labels]!=0];
    -num[labels]/prop[labels]];
  num[labels_List] := num[labels] = Total[(
    (-1)^((Length[#]-1)/2) prop[Flatten[#[[1;;-1;;2]]]] (Times @@ (curr /@ #)))& /@ oddPartitions[labels]];
  am[labels_List] := num[Most[labels]];
  terms = Reap[Do[
    ell = Last[rho];
    contained = Most[rho];
    If[Select[contained,#<ell&] == Range[2,ell-1] &&
       Select[contained,#>ell&] == Range[h,ell+1,-1],
      Sow[{ell,rho,(-1)^ell q[[ell]] am[Join[{1},rho,{n-1,n}]]}]],
    {rho,Permutations[Range[2,h]]}]][[2,1]];
  assert["H1C_residual", Total[terms[[All,3]]] == 0];
  omitted = -2 First[Select[terms,#[[1]]==2&]][[3]];
  assert["omit_first_H1_term_residual", omitted!=0];

  ep[p_,r_] := Total[q[[p+1;;r]]] am[Join[Range[p],{n-1},Range[p+1,r],{n},Range[r+1,h]]];
  e[p_,r_] := e[p,r] = Which[p<r,ep[p,r],r<p,-ep[r,p],True,0];
  rad = Table[Total[Table[e[p,r],{r,h}]],{p,h}];
  cross = Table[Sum[e[p,r],{p,divider},{r,divider+1,h}],{divider,h-1}];
  assert["gap_leading_residuals", AllTrue[rad,#==0&]];
  assert["divider_leading_residuals", AllTrue[cross,#==0&]];
  <|"n"->n, "mixed_gram_rank"->rank, "nonzero_odd_channels"->Length[minch],
    "leading_terms"->Length[terms], "H1C_residual"->"0", "gap_leading_residuals"->(ToString /@ rad),
    "divider_leading_residuals"->(ToString /@ cross), "omit_first_H1_term_residual"->ToString[omitted,InputForm]|>
];

Print[ExportString[<|"run_id"->"phase-soft-leading-wolfram-002", "wolfram"->$Version,
  "results"->(checkLeading /@ {8,10})|>,"RawJSON"]];
Exit[0];
