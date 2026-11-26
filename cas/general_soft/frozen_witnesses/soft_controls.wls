(* Reconstruct the Cayley numerator from ordered odd partitions over Q[x]. *)
ClearAll["Global`*"];
d[v_] := Det[Partition[v,2]];
b[v_,w_] := Expand[(d[v+w]-d[v]-d[w])/2];
comps[0] = {{}};
comps[n_Integer?Positive] := comps[n] = Flatten[
  Table[Prepend[#,j]& /@ comps[n-j], {j,1,n,2}],1];
parts[w_] := Map[TakeList[w,#]&, Select[comps[Length[w]], OddQ[Length[#]] && Length[#]>=3 &]];
num[w_] := Total[Function[bb,(-1)^Quotient[Length[bb]-1,2]*
             d[Total[Flatten[bb[[1;;-1;;2]],1]]]*Times@@(cur/@bb)]/@parts[w]] // Cancel;
cur[{v_}] := 1;
cur[w_] := -num[w]/d[Total[w]];
jet[f_,n_:1] := Table[SeriesCoefficient[Together[f],{x,0,j}],{j,0,n}];
require[check_,tag_] := If[!TrueQ[check],Print["FAIL ",tag];Quit[1]];
dir[k_,p_,q_] := b[k,p]*q-b[k,q]*p;
h0={{1,1,0,0},{-1,1,-1,1},{0,-2,0,-3},{0,0,1,2}};
q0={3,1,6,2};
rooted[w_,c_] := Most[RotateLeft[w,c]];
dv[c_,idx_,dd_] := jet[num[rooted[ReplacePart[h0,idx->h0[[idx]]+x*dd],c]]][[2]];
test[p_,q_,neg_:False] := Module[{P,h,l,r,a,bq,ab,denl,denr,wl,wr,lead,
   ul,ur,nl,nr,nx,amp,n,angular,der,indices,sw,ls,mut,lead0,controls,ph},
   P=p+q; h=h0; h[[1]]-=x Join[Take[P,2],{0,0}]; h[[4]]-=x Join[{0,0},Take[P,-2]];
   require[And@@(PossibleZeroQ[d[#]]& /@ Join[h,{p,q}]),"null"];
   require[Expand[Total[h]+x P]===ConstantArray[0,4],"conservation"];
   require[And@@(# =!= {0,0,0,0}& /@ (D[h[[{1,4}]],x])),"two recoils"];
   ph=Join[h0,ConstantArray[{0,0,0,0},2]];
   require[And@@(d[Total[Take[RotateLeft[ph,#],3]]]!=0& /@ {2,5}),"regular channel"];
   l=First[h]; r=Last[h]; a=x*p; bq=x*q; ab=b[a,bq];
   denl=b[r,a+bq]+ab; denr=b[l,a+bq]+ab;
   ul=b[Last[h0],P];ur=b[First[h0],P];require[ul!=0&&ur!=0,"physical units"];
   wl=b[r,bq]/denl; wr=b[l,a]/denr;
   lead=((b[r,a-bq]+ab)/denl+(b[l,bq-a]+ab)/denr)/2;
   require[Together[lead-1+wl+wr]===0,"A1"];
   amp=num[Append[h,a]];
   nl=num[Most[h]]; nr=num[Rest[h]]; nx=num[ReplacePart[Most[h],1->l+a]];
   require[jet[amp-wl*nl-wr*nr+nx]==={0,0},"G1"];
   n=Table[num[rooted[h,c]],{c,4}];
   angular=Table[dv[c,4,dir[h0[[4]],p,q]]/ul+dv[c,1,dir[h0[[1]],q,p]]/ur,{c,4}];
   require[And@@Table[jet[amp+lead*n[[c]]+x*angular[[c]]]==={0,0},{c,4}],"G2"];
   controls={};
   If[P===q0 && b[p,q]===0,
      require[Together[lead]===0 && dir[h0[[4]],p,q]===0*q0 &&
              dir[h0[[1]],q,p]===0*q0,"vanishing soft operators on Ws"]];
   If[neg,
    require[(jet /@ {wl,wr,lead,nl,nr,nx})==={{5,7},{3/7,-1},{-31/7,-6},{3,-6},{3,-7},{3,-8}},"W weights and numerators"];
    require[(jet /@ n)==={{3,-7},{3,-6},{3,-7},{3,-6}},"W hard words"];
    require[Table[{dv[c,4,dir[h0[[4]],p,q]],dv[c,1,dir[h0[[1]],q,p]]},{c,4}]===
      {{-3,0},{0,11/2},{-3,0},{0,11/2}},"W angular derivatives"];
    lead0=(b[r,a-bq]/b[r,a+bq]+b[l,bq-a]/b[l,a+bq])/2;
    sw=((b[l,a-bq]+ab)/denr+(b[r,bq-a]+ab)/denl)/2;
    ls=dv[4,1,dir[h0[[1]],p,q]]/ur+dv[4,4,dir[h0[[4]],q,p]]/ul;
    mut={amp-lead*n[[4]]-x*angular[[4]],amp+lead*First[jet[n[[4]]]]+x*angular[[4]],
       amp+lead*n[[1]]+x*angular[[4]],amp+lead0*n[[4]]+x*angular[[4]],amp+lead*n[[4]],
       amp+sw*n[[4]]+x*ls,amp+lead*n[[4]]+x*dv[4,1,p],
       amp-wl*nl-wr*nr,amp-wl*nl-wr*nr+nl};
    controls=jet /@ mut;
    require[controls==={{186/7,-14},{0,-186/7},{0,31/7},{0,2178/7},{0,11/7},
                         {186/7,-68},{0,-3/7},{-3,8},{0,2}},"nine mutant residuals"]];
   {jet[amp,2],controls}];
W=test[{-1,2,1,-2},q0,True];
require[Take[First[W],2]==={93/7,-7},"W"];
Ws=Table[First[test[z*q0,(1-z)*q0]],{z,{1/2,2/5,0,1}}];
require[Ws==={{0,0,3/2},{0,0,36/25},{0,0,0},{0,0,0}},"Ws"];
extra=First[test[{1,1,1,1},q0]];
require[b[h0[[1]],{1,1,1,1}]===0,"individual pairing zero"];
Print[InputForm[{$Version,W,Ws,extra}]];Quit[0];
