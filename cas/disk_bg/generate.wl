(* Bounded v1.17 worldsheet deltas. Native Wolfram implementation of the
   literal paired BG currents; SymPy uses noncommutative word polynomials.
   Scalars only: no FeynCalc package is required or implicitly claimed.
   Finite n=4/5 controls do not replace the accepted all-n Lean proofs. *)
Begin["WorldsheetDelta20261008`"];
ClearAll["WorldsheetDelta20261008`*"];

PairKey[i_, j_] := "q" <> StringJoin[ToString /@ Sort[{i,j}]];
SP[tab_, i_, j_] := If[i===j, 0, tab[PairKey[i,j]]];
Mass[tab_, word_] := Total[SP[tab,#[[1]],#[[2]]]& /@ Subsets[word,{2}]];
DotMass[tab_, u_, v_] := Total[Flatten[Table[SP[tab,i,j],{i,u},{j,v}]]];
PartitionsWord[word_, r_] := (With[{edges=Join[{0},#,{Length[word]}]},
  Table[Take[word,{edges[[i]]+1,edges[[i+1]]}],{i,r}]]& /@
  Subsets[Range[Length[word]-1],{r-1}]);

cub12 = {{{1,3,2},1},{{1,2,3},-1},{{3,1,2},1},{{3,2,1},-1}};
cub23 = {{{2,1,3},1},{{1,2,3},-1},{{2,3,1},1},{{3,2,1},-1}};
quart = {{{1,2,4,3},1},{{1,2,3,4},-1},{{1,3,2,4},1},{{1,4,2,3},-1},
  {{2,1,3,4},1},{{2,1,4,3},-1},{{2,3,1,4},-1},{{2,4,1,3},1},
  {{3,1,4,2},-1},{{3,2,4,1},1},{{3,4,1,2},1},{{3,4,2,1},-1},
  {{4,1,3,2},1},{{4,2,3,1},-1},{{4,3,1,2},-1},{{4,3,2,1},1}};
SlotPolynomial[tab_, aa_, bb_, signs_] := Total[(#[[2]] *
  Times@@Table[Current[tab,aa[[i]],bb[[#[[1,i]]]]][[1]],{i,Length[aa]}])& /@ signs];

Current[tab_, aa_, bb_] := Current[tab,aa,bb] = If[
  Length[aa]===Length[bb] && Sort[aa]===Sort[bb],
  If[Length[aa]===1,{1,0},Cancel[Together[#/Mass[tab,aa]]]& /@ NumeratorBG[tab,aa,bb]], {0,0}];
NumeratorBG[tab_, aa_, bb_] := Module[{n0=0,n2=0,c0,c2,a,b},
  Do[c0=Table[Current[tab,a[[i]],b[[j]]][[1]],{i,2},{j,2}];
     c2=Table[Current[tab,a[[i]],b[[j]]][[2]],{i,2},{j,2}];
     n0+=Det[c0]; n2+=c0[[1,1]]c2[[2,2]]+c2[[1,1]]c0[[2,2]]-
       c0[[1,2]]c2[[2,1]]-c2[[1,2]]c0[[2,1]],
     {a,PartitionsWord[aa,2]},{b,PartitionsWord[bb,2]}];
  Do[n2+=DotMass[tab,a[[1]],a[[2]]]SlotPolynomial[tab,a,b,cub12]+
       DotMass[tab,a[[2]],a[[3]]]SlotPolynomial[tab,a,b,cub23],
     {a,PartitionsWord[aa,3]},{b,PartitionsWord[bb,3]}];
  Do[n2+=SlotPolynomial[tab,a,b,quart],
     {a,PartitionsWord[aa,4]},{b,PartitionsWord[bb,4]}];
  Cancel[Together[#]]& /@ {n0,n2}];

(* The closed product of the actual right-to-left recursive kernel. *)
Kernel[tab_, gamma_, delta_] := -Times@@Table[SP[tab,1,gamma[[k]]]+
  Total[SP[tab,#,gamma[[k]]]& /@ Select[Take[gamma,k-1],
    First@FirstPosition[delta,#] < First@FirstPosition[delta,gamma[[k]]]&]],{k,Length[gamma]}];
BGMatrixData[n_,tab_] := Module[{cols=Permutations[Range[2,n-2]],z0,z2,kernel},
  z0=Table[NumeratorBG[tab,Join[{1},beta,{n-1}],Join[{n-1,1},gamma]][[1]],{beta,cols},{gamma,cols}];
  z2=Table[NumeratorBG[tab,Join[{1},beta,{n-1}],Join[{n-1,1},gamma]][[2]],{beta,cols},{gamma,cols}];
  kernel=Table[Kernel[tab,gamma,delta],{gamma,cols},{delta,cols}];
  {cols,z0,z2,kernel,Map[Cancel[Together[#]]&,z2.kernel,{2}]}];

RC[x_] := {Numerator[x],Denominator[x]};
CRat[x_,vars_] := Module[{value=Cancel[Together[x]],nr,dr,lead},
  If[!FreeQ[value,Indeterminate|ComplexInfinity|DirectedInfinity[_]],Throw["Nonfinite rational"]];
  nr=SortBy[CoefficientRules[Expand[Numerator[value]],vars],First];
  dr=SortBy[CoefficientRules[Expand[Denominator[value]],vars],First];
  lead=Last[dr][[2]];
  <|"numerator"->({#[[1]],RC[#[[2]]/lead]}& /@ Select[nr,#[[2]]=!=0&]),
    "denominator"->({#[[1]],RC[#[[2]]/lead]}& /@ Select[dr,#[[2]]=!=0&])|>];
EM[m_,vars_] := Map[CRat[#,vars]&,m,{2}];
ZeroMatrixQ[m_] := And@@(TrueQ[Cancel[Together[#]]===0]& /@ Flatten[m]);
CheckDelta[name_,test_] := AppendTo[checks,<|"id"->name,"passed"->TrueQ[test]|>];
SlotTerms[signs_] := SortBy[({Ordering[#[[1]]],#[[2]]}& /@ signs),First];

BuildDelta[] := Module[{vertices,table4,root4,positions,betaWords,pt,left,right,coeff,
  ratio,ratioCoeff,s=q12,t=q23,a,x,word,common,generic=<||>,n,pairs,keys,vars,tab,
  mat,dmat,cols,z0,z2,kernel,period,raw,doubled,m,phase,gram,hard,parent,momenta,
  dot,qvalues,endpoint,tau,path,specialized,pathPolynomial,termPaths,residues,
  finiteTerms,terms,poles,finite,i,j,k,tr,rr,fr,subsetPath,mass,subset,size,values},
  checks={}; vertices=<|"cubic12"->SlotTerms[cub12],"cubic23"->SlotTerms[cub23],"quartic"->SlotTerms[quart]|>;
  CheckDelta["vertex_word_counts",Length /@ Values[vertices] === {4,4,16}];
  ratio=Gamma[1+a s]Gamma[1+a t]/Gamma[1+a(s+t)];
  ratioCoeff=Table[Cancel[Together[Coefficient[Normal@Series[ratio,{a,0,2}],a,k]]],{k,0,2}];
  CheckDelta["beta_gamma_c0",ratioCoeff[[1]]===1];
  CheckDelta["beta_gamma_c1",ratioCoeff[[2]]===0];
  CheckDelta["beta_gamma_c2",Cancel[Together[ratioCoeff[[3]]/Zeta[2]+s t]]===0];
  table4=<|"q12"->s,"q23"->t,"q13"->-s-t|>; positions=<|1->0,2->x,3->1|>;
  betaWords=Table[pt=1/Times@@Table[positions[word[[k]]]-positions[word[[k+1]]],{k,2}];
    left=Limit[x pt,x->0];right=Limit[(1-x)pt,x->1];
    CheckDelta["beta_PT_"<>StringJoin[ToString /@ word],Cancel[Together[pt-left/x-right/(1-x)]]===0];
    (* Direct Euler-Beta Gamma ratio; the prefactor a removes its simple pole. *)
    coeff=Table[Cancel[Together[Coefficient[Normal@Series[
      a(left Gamma[a s]Gamma[1+a t]+right Gamma[1+a s]Gamma[a t])/Gamma[1+a(s+t)],
      {a,0,2}],a,k]/If[k===2,Zeta[2],1]]],{k,0,2}];
    root4=NumeratorBG[table4,{1,2,3},word];
    CheckDelta["beta_BG_"<>StringJoin[ToString /@ word],
      Cancel[Together[coeff[[1]]-root4[[1]]]]===0 && coeff[[2]]===0 &&
      Cancel[Together[coeff[[3]]-root4[[2]]]]===0];
    <|"word"->word,"PT"->CRat[pt,{x}],"PT_partial_fraction_weights"->{left,right},
      "coefficients_zeta2_stripped_at_w2"->(CRat[#,{s,t}]& /@ coeff)|>,{word,Permutations[{1,2,3}]}];
  common=<|"vertex_word_terms"->vertices,"beta"-><|"variables"->{"q12","q23"},"words"->betaWords,
    "gamma_ratio_coefficients"->Table[CRat[ratioCoeff[[k+1]]/If[k===2,Zeta[2],1],{s,t}],{k,0,2}]|>|>;
  Do[pairs=DeleteCases[Subsets[Range[n-1],{2}],{1,n-1}];keys=PairKey@@#& /@ pairs;vars=ToExpression /@ keys;
    tab=AssociationThread[keys,vars];AssociateTo[tab,PairKey[1,n-1]->-Total[vars]];
    mat=BGMatrixData[n,tab];dmat=BGMatrixData[n,Map[2#&,tab]];
    {cols,z0,z2,kernel,period}=mat;m=n-3;phase=(-1)^n;
    raw={phase z0,ConstantArray[0,Dimensions[z0]],phase z2};
    doubled={phase dmat[[2]],ConstantArray[0,Dimensions[z0]],phase dmat[[3]]};
    CheckDelta["n"<>ToString[n]<>"_kernel_inverse",ZeroMatrixQ[Inverse[z0]-kernel]];
    CheckDelta["n"<>ToString[n]<>"_ZS_identity",ZeroMatrixQ[z0.kernel-IdentityMatrix[Length[cols]]]];
    CheckDelta["n"<>ToString[n]<>"_P2_polynomial",And@@(PolynomialQ[#,vars] &&
      Max[Total /@ (First /@ CoefficientRules[Expand[#],vars])]===2& /@ Select[Flatten[period],#=!=0&])];
    Do[CheckDelta["n"<>ToString[n]<>"_raw_scale_w"<>ToString[k],ZeroMatrixQ[doubled[[k+1]]-2^(k-m)raw[[k+1]]]],{k,0,2}];
    CheckDelta["n"<>ToString[n]<>"_dual_scale",ZeroMatrixQ[dmat[[4]]-2^m kernel]];
    CheckDelta["n"<>ToString[n]<>"_period_scale",ZeroMatrixQ[dmat[[5]]-4period]];
    CheckDelta["n"<>ToString[n]<>"_raw_phase_pairing",ZeroMatrixQ[raw[[1]].(phase kernel)-IdentityMatrix[Length[cols]]]];
    AssociateTo[common,"n"<>ToString[n]-><|"variables"->keys,"columns"->cols,"extreme_pair"->{1,n-1},
      "extreme_value"->CRat[tab[PairKey[1,n-1]],vars],"raw_phase"->phase,
      "Z0"->EM[z0,vars],"Z2"->EM[z2,vars],"Smat"->EM[kernel,vars],"ZS"->EM[z0.kernel,vars],"P2"->EM[period,vars],
      "raw_coefficients_zeta2_stripped_at_w2"->(EM[#,vars]& /@ raw),"raw_dual"->EM[phase kernel,vars],
      "full_raw_coefficients"->(EM[#,vars]& /@ doubled),"full_raw_dual"->EM[phase dmat[[4]],vars],
      "full_P2"->EM[dmat[[5]],vars],"kernel_determinant"->CRat[Det[kernel],vars]|>];
    AssociateTo[generic,ToString[n]-><|"variables"->vars,"table"->tab,"matrices"->mat|>],{n,{4,5}}];
  gram={{0,1,2,0},{1,0,-3,0},{2,-3,0,0},{0,0,0,1}};hard=Take[IdentityMatrix[4],3];
  parent=-Total[hard];momenta=Join[hard,{parent/2,parent/2}];dot[u_,v_]:=u.gram.v;
  qvalues=Association[Table[PairKey@@p->dot[momenta[[p[[1]]]],momenta[[p[[2]]]]],{p,Subsets[Range[4],{2}]}]];
  vars=generic["5"]["variables"];tab=generic["5"]["table"];
  {cols,z0,z2,kernel,period}=generic["5"]["matrices"];
  keys=DeleteCases[Keys[tab],"q14"];values=qvalues /@ keys;endpoint=Thread[vars->values];
  CheckDelta["endpoint_nullness",And@@(dot[#,#]===0& /@ momenta)];
  CheckDelta["endpoint_conservation",Total[momenta]===ConstantArray[0,4]];
  CheckDelta["endpoint_total_pair_zero",Total[Values[qvalues]]===0];
  CheckDelta["endpoint_hard_mass_zero",Total[qvalues /@ {"q12","q13","q23"}]===0];
  CheckDelta["endpoint_extreme_elimination",(tab["q14"]/.endpoint)===qvalues["q14"]];
  path=Thread[vars->values+tau];specialized=period/.endpoint;pathPolynomial=Map[Expand,period/.path,{2}];
  termPaths={};residues={};finiteTerms={};
  Do[tr={};rr={};fr={};Do[
    terms=Table[Cancel[Together[(z2[[i,k]]kernel[[k,j]])/.path]],{k,2}];
    poles=Limit[tau#,tau->0]& /@ terms;
    finite=MapThread[Limit[#1-#2/tau,tau->0]&,{terms,poles}];
    CheckDelta["endpoint_pole_cancellation_"<>ToString[i-1]<>"_"<>ToString[j-1],Total[poles]===0];
    CheckDelta["endpoint_finite_part_"<>ToString[i-1]<>"_"<>ToString[j-1],Total[finite]===specialized[[i,j]]];
    CheckDelta["endpoint_cleared_path_"<>ToString[i-1]<>"_"<>ToString[j-1],Cancel[Together[Total[terms]-pathPolynomial[[i,j]]]]===0];
    AppendTo[tr,CRat[#,{tau}]& /@ terms];AppendTo[rr,RC /@ poles];AppendTo[fr,RC /@ finite],{j,2}];
    AppendTo[termPaths,tr];AppendTo[residues,rr];AppendTo[finiteTerms,fr],{i,2}];
  CheckDelta["endpoint_nonzero_individual_pole",AnyTrue[Flatten[residues,2],#[[1]]=!=0&]];
  subsetPath=Flatten[Table[Table[mass=Mass[tab,subset]/.path;
    CheckDelta["endpoint_path_mass_"<>StringJoin[ToString /@ subset],Cancel[Together[mass]]=!=0];
    <|"subset"->subset,"mass_path"->CRat[mass,{tau}]|>,{subset,Subsets[Range[4],{size}]}],{size,{2,3}}],1];
  AssociateTo[common,"singular_endpoint"-><|"metric"->gram,"momenta"->Map[RC,momenta,{2}],
    "free_coordinate_values"->(RC /@ values),"finite_pairs"->(<|"pair"->#,"value"->RC[qvalues[PairKey@@#]]|>& /@ Subsets[Range[4],{2}]),
    "proper_subset_mass_paths"->subsetPath,"KLT_summand_paths"->termPaths,"summand_pole_residues"->residues,
    "summand_finite_parts"->finiteTerms,"cleared_P2_path"->EM[pathPolynomial,{tau}],
    "P2_endpoint"->EM[specialized,vars],"full_P2_endpoint"->EM[4specialized,vars]|>];
  prettyMatrices=Association["n4"->generic["4"]["matrices"],"n5"->generic["5"]["matrices"],
    "singularEndpointP2"->specialized,"summandPoleResidues"->residues];
  <|"status"->If[And@@Lookup[checks,"passed"],"PASS","FAIL"],"version"->$Version,
    "implementation"->"Literal paired double-current vertices and closed recursive KLT product",
    "checks"->checks,"common"->common,
    "claim_ceiling"->"Exact n4/n5 deltas only; all-n claims come from separate accepted Lean proofs"|>];

Global`worldsheetDeltaResult=Catch[BuildDelta[]];
Global`worldsheetDeltaPretty=prettyMatrices;
If[ValueQ[Global`resultPath],Export[Global`resultPath,Global`worldsheetDeltaResult,"RawJSON"]];
Print["WORLD_SHEET_DELTA ",Global`worldsheetDeltaResult["status"]," checks=",Length[Global`worldsheetDeltaResult["checks"]]];
End[];
