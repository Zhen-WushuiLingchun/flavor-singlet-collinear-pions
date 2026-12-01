(* Independent ordered Cayley BG reconstruction with a common cubic disk row. *)
ClearAll["Global`*"];
$HistoryLength = 0;
args = Rest[$ScriptCommandLine];
If[Length[args] =!= 2 || FileExistsQ[args[[2]]], Exit[2]];
start = AbsoluteTime[];
input = Import[args[[1]], "RawJSON"];
fixtures = input["fixtures"];
If[!AssociationQ[input] || !ListQ[fixtures] || Length[input["H3"]] =!= 120, Exit[3]];
names = input["variables"];
If[Length[names] =!= 14 || !DuplicateFreeQ[names] ||
  !AllTrue[names, StringMatchQ[#, "s" ~~ DigitCharacter ~~ DigitCharacter] &], Exit[4]];
symbols = ToExpression /@ names;
integer[s_String] := Which[
  StringMatchQ[s, DigitCharacter ..], FromDigits[s],
  StringMatchQ[s, "-" ~~ DigitCharacter ..], -FromDigits[StringDrop[s, 1]],
  True, Exit[5]];
parse[s_String] := With[{namePattern = Alternatives @@ names, r = StringReplace[s, "**" -> "^"]},
  If[!StringMatchQ[r, Repeated[DigitCharacter | WhitespaceCharacter | "+" | "-" | "*" | "/" | "^" | "(" | ")" | namePattern]], Exit[6]];
  ToExpression[r]];
weight = parse /@ input["H3"];
orders=Join[{1},#,{7,8}]& /@ Permutations[Range[2,6]];
parts[n_]:=parts[n]=Select[Flatten[Permutations/@IntegerPartitions[n],1],OddQ[Length[#]]&&Length[#]>=3&&And@@(OddQ/@#)&];
polynomialPart[v_,k_]:=If[Head[v]===SeriesData,SeriesCoefficient[v,k],If[k==0,v,0]];
run[rec_]:=Module[{xx=integer /@ rec["sij"],dir=rec["direction14"],ss,t,rs,ww,c,amps,weighted,val},
 Clear[inv,cur,num,edge];
 ss=MapThread[Series[#1+#2 u,{u,0,5}]&,{xx,Append[dir,-Total[dir]]}];
 gg=ConstantArray[0,{8,8}];
 MapThread[Function[{ij,s},gg[[ij[[1]],ij[[2]]]]=s;gg[[ij[[2]],ij[[1]]]]=s],{Subsets[Range[6],{2}],ss}];
 t=-Total[gg[[1;;6,1;;6]],{2}];
 Do[gg[[i,7]]=gg[[7,i]]=gg[[i,8]]=gg[[8,i]]=t[[i]]/2,{i,6}];
 inv[w_List]:=inv[w]=Total[(gg[[Sequence@@#]])& /@ Subsets[w,{2}]];
 cur[w_List]:=cur[w]=If[Length[w]==1,1,-num[w]/inv[w]];
 num[w_List]:=num[w]=Total[Function[sz,Module[{blocks=TakeList[w,sz]},
    (-1)^((Length[sz]-1)/2) inv[Flatten[blocks[[1;;-1;;2]]]] Times@@(cur /@ blocks)]] /@parts[Length[w]]];
 c=num[Most[#]]& /@orders;
 (* Evaluate the precomputed row first on a scalar line, then retain its exact polynomial jet. *)
 rs=Thread[symbols->(Most[xx]+dir*u)];
 ww=Series[#, {u,0,3}]& /@ (weight /.rs);
 weighted=MapThread[Times,{ww,c}];val=Total[weighted];
 <|"case"->rec["case"],"finite"->ToString[polynomialPart[val,0],InputForm],
 "principal"->(ToString[polynomialPart[val,#],InputForm]& /@{-2,-1}),
 "C_columns_with_principal_part"->Count[c,v_/;(polynomialPart[v,-2]!=0||polynomialPart[v,-1]!=0)],
 "nonzero_weighted_columns_constant"->Count[weighted,v_/;polynomialPart[v,0]!=0]|>
];
results = run /@ fixtures;
Export[args[[2]], <|"wolfram" -> $Version, "seconds" -> N[AbsoluteTime[] - start],
  "cases" -> results|>, "RawJSON"];
Exit[0];
