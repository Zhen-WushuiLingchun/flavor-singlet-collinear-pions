(* Regenerate the nine-state coefficient and normalization checks in a native Wolfram kernel. *)
Module[{mode=Environment["QTDS70_MODE"], n=8, word, out, temporary, started,
  s, u, v, sij, t, dot, sq, oddComp, splitW, vc, jc, jq, polarity, vphi, wphi,
  oddGaps, partition, partitions, key, currentWords, names, variables, tags,
  formalTable, formalC, formalQ, sourceTrees, terms, tagTable, result,
  fieldRun, mappedRun, rationalRows, mappedTerms},

 If[!MemberQ[{"field","mapped"},mode],Print["Set QTDS70_MODE to field or mapped."];Exit[2]];
 out="wolfram-"<>mode<>".json";
 temporary=out<>".tmp";
 If[FileExistsQ[out]||FileExistsQ[temporary],Print["Expected a fresh Wolfram output path."];Exit[2]];
 started=AbsoluteTime[];
 word=Range[n];
 key[w_]:=StringJoin[ToString/@w];

 sij[i_,j_]:=If[i==j,0,With[{a=Min[i,j],b=Max[i,j]},
   If[mode==="mapped",(19 a+7 b)u+(11 a-13 b)v+a b+a+b,s[a,b]]]];
 t[i_]:=-Sum[sij[i,j],{j,1,n}];
 dot[aa_,bb_]:=Sum[sij[i,j],{i,aa},{j,bb}]/2;
 sq[aa_]:=Sum[sij[aa[[i]],aa[[j]]],{i,1,Length[aa]},{j,i+1,Length[aa]}];
 oddComp[len_,1]:=If[OddQ[len]&&len>0,{{len}},{}];
 oddComp[len_,p_]:=Flatten[Table[Prepend[#,a]&/@oddComp[len-a,p-1],{a,1,len-p+1,2}],1];
 splitW[w_,c_]:=Module[{pos=0},Table[pos+=c[[k]];w[[pos-c[[k]]+1;;pos]],{k,Length[c]}]];

 vc[legs_]:=Module[{r=Length[legs]},(-1)^(r/2) Sum[
   If[OddQ[j-i],legs[[i,2]] legs[[j,2]] dot[legs[[i,1]],legs[[j,1]]],0],
   {i,1,r},{j,i+1,r}]];
 jc[w_]:=jc[w]=If[Length[w]==1,1,Module[{len=Length[w],total=0,blocks,legs},
   Do[blocks=splitW[w,c];
     legs=Append[({#,1}&/@blocks),{w,-1}];
     total+=vc[legs] Times@@(jc/@blocks),{p,3,len,2},{c,oddComp[len,p]}];
   Together[-total/sq[w]]]];
 polarity[orientation_,i_]:=orientation If[OddQ[i],1,-1];
 jq[orientation_,w_]:=jq[orientation,w]=If[Length[w]==1,1,Module[{total=0,blocks,vertex},
   Do[blocks=splitW[w,c];
     vertex=If[polarity[orientation,First[w]]==1,-2 dot[blocks[[1]],blocks[[3]]],2 dot[blocks[[2]],w]];
     total+=vertex Times@@(jq[orientation,#]&/@blocks),{c,oddComp[Length[w],3]}];
   Together[-total/sq[w]]]];

 oddGaps[starts_,size_]:=And@@(OddQ/@Differences[Append[starts,First[starts]+size]]);
 vphi[charges_]:=Module[{r=Length[charges]},(-1)^(r/2-2)/12 Total[
   (Times@@charges[[#]])&/@Select[Subsets[Range[r],{4}],oddGaps[#,r]&]]];
 wphi[charges_,signs_]:=Module[{r=Length[charges],tx,tb},
   tx=Pick[charges,signs,1];tb=Pick[charges,signs,-1];
   Switch[r,4,Times@@charges/12,6,Times@@tx Total[tb]/12,8,Times@@tx/6,
     _,Print["Unexpected source valence: ",r];Exit[3]]];
 partition[starts_]:=Module[{gaps=Differences[Append[starts,First[starts]+n]]},
   Table[word[[Mod[starts[[k]]+i,n]+1]],{k,Length[starts]},{i,0,gaps[[k]]-1}]];
 partitions=partition/@Flatten[Table[Select[Subsets[Range[0,n-1],{r}],oddGaps[#,n]&],{r,4,n,2}],1];
 sourceTrees[orientation_,charges_,cCurrent_,qCurrent_]:=Module[{ac=0,aq=0,ts,signs},
   Do[ts=Total[charges[[#]]]&/@blocks;
     signs=polarity[orientation,First[#]]&/@blocks;
     ac+=vphi[ts] Times@@(cCurrent/@blocks);
     aq+=wphi[ts,signs] Times@@(qCurrent/@blocks),{blocks,partitions}];
   {ac,aq}];

 currentWords=SortBy[DeleteDuplicates[Select[Flatten[partitions,1],Length[#]>1&]],{Length,Identity}];
 names=key/@currentWords;
 variables=Table[Unique["current"],{Length[names]}];
 tags=Table[Unique["tag"],{n}];
 formalTable=AssociationThread[names,variables];
 formalC[w_]:=If[Length[w]==1,1,formalTable[key[w]]];
 formalQ[orientation_,w_]:=If[Length[w]==1||polarity[orientation,First[w]]==1,formalC[w],
   Switch[Length[w],3,formalC[w]-1,5,formalC[w]-Sum[formalC[w[[i;;i+2]]],{i,1,3}]+1,
     _,Print["Unexpected current word: ",w];Exit[3]]];
 terms[f_]:=({Flatten[MapThread[ConstantArray,{names,First[#]}]],ToString[Last[#],InputForm]}&
   /@CoefficientRules[Expand[f],variables]);
 tagTable[f_]:=Module[{rules=CoefficientRules[Expand[f],tags]},
   If[!AllTrue[First/@rules,Total[#]==4&&Max[#]==1&],Print["Expected squarefree quartic tags."];Exit[3]];
   Association[(key[Pick[word,First[#],1]]->Last[#])&/@rules]];
 fieldRun[orientation_]:=Module[{substitutions,cur=<||>,res=<||>,coeff=<||>,ac,aq,ct,qt,label,left,right,diff},
   substitutions=Thread[variables->(jc/@currentWords)];
   Do[label=key[w];
     diff=Together[jq[orientation,w]-(formalQ[orientation,w]/.substitutions)];
     If[diff=!=0,Print["Orientation ",orientation,", current ",label,": ",InputForm[diff]];Exit[3]];
     AssociateTo[cur,label->ToString[diff,InputForm]],{w,currentWords}];
   {ac,aq}=sourceTrees[orientation,tags,formalC,(formalQ[orientation,#]&)];
   ct=tagTable[ac];qt=tagTable[aq];
   Do[label=key[subset];
     left=Lookup[ct,label,0];right=Lookup[qt,label,0];diff=Expand[left-right];
     If[diff=!=0,Print["Orientation ",orientation,", tag ",label,": ",InputForm[diff]];Exit[3]];
     AssociateTo[res,label->ToString[diff,InputForm]];
     AssociateTo[coeff,label-><|"cayley"->terms[left],"qtds"->terms[right]|>],
     {subset,Subsets[word,{4}]}];
   <|"orientation"->orientation,"cyclic_source_partitions"->Length[partitions],
     "current_residuals"->cur,"source_t_subset_residuals"->res,"coefficients"->coeff|>];

 mappedTerms[f_]:=({First[#],ToString[Last[#],InputForm]}&/@CoefficientRules[Expand[f],{u,v}]);
 rationalRows[f_]:=<|"numerator"->mappedTerms[Numerator[f]],"denominator"->mappedTerms[Denominator[f]]|>;
 mappedRun[]:=Module[{ac,aq,diff},
   {ac,aq}=Cancel[Together[#]]&/@sourceTrees[1,t/@word,jc,(jq[1,#]&)];
   diff=Together[ac-aq];
   If[diff=!=0,Print["Mapped residual: ",InputForm[diff]];Exit[3]];
   <|"map"->"s_ij=(19i+7j)u+(11i-13j)v+ij+i+j, 1<=i<j<=n",
     "variables"->{"u","v"},"orientation"->1,"mapped_residual"->ToString[diff,InputForm],
     "P_squared"->rationalRows[Total[sij@@#&/@Subsets[word,{2}]]],
     "amplitude_canonical"->rationalRows[ac],"amplitude_qtds_canonical"->rationalRows[aq]|>];

 result=If[mode==="field",
   <|"free_sij"->Length[Subsets[word,{2}]],"source_mass_constraint"->"none",
     "excluded_loci"->("K_"<>#<>"^2"&/@names),"formal_currents"->names,"runs"->(fieldRun/@{1,-1})|>,
   mappedRun[]];
 result=Join[result,<|"mode"->mode,"pions"->n,"software"-><|"wolfram_kernel"->$Version|>,
   "elapsed_seconds"->(AbsoluteTime[]-started),"normalization"-><|
     "pair"->"s_ij=2*k_i.k_j","source_momentum"->"P=-sum_i k_i","physical_tag"->"t_i=-sum_(j!=i) s_ij",
     "propagator"->"-1/K_w^2","W4"->"t1*t2*t3*t4/12"|>|>];
 If[Export[temporary,result,"RawJSON"]===$Failed||RenameFile[temporary,out]===$Failed,Exit[4]];
 Print["Computed nine-state ",mode," results."];
 Exit[0]
]
