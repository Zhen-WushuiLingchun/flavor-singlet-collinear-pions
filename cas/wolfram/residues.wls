(* The propagator of the selected block is marked by u. All other denominators are evaluated
   on the cut. Finite differences in u extract its coefficient in the full tree numerator.
   The second finite difference is a control for repeated occurrences of the selected edge. *)
ClearAll["Global`*"];
samples=Import["residue-inputs.json","RawJSON"];
calc[k_,G_,word_,trace_,cut_,u_]:=Module[{n=Length[G],p,e,mm,yp,ep,zero,dp,inv,mom,j,y,b,c,jn,pn,parts,parts3,osp,sub,weight},
 p[t_]:=Join[k[t],ConstantArray[0,n+1]];
 e[t_]:=If[MemberQ[trace,t],UnitVector[2 n+1,2 n+1],Join[ConstantArray[0,n],k[t],{0}]];
 mm=ArrayFlatten[{{G,0,0},{0,-G,0},{0,0,{{1}}}}];zero=ConstantArray[0,2n+1];
 dp[x_,z_]:=x.mm.z;
 mom[w_]:=Total[k/@w];
 inv[w_]:=If[w===cut,u,1/(mom[w].G.mom[w])];
 parts[w_]:=Table[{Take[w,i],Drop[w,i]},{i,Length[w]-1}];
 parts3[w_]:=Flatten[Table[{x[[1]],r[[1]],r[[2]]},{x,parts[w]},{r,parts[x[[2]]]}],1];
 yp[w_]:=Total[p/@w];
 b[x_,z_,v_,w_]:=dp[x,z](v-w)+2dp[x,w]z-2dp[z,v]x;
 c[x_,z_,t_]:=2dp[x,t]z-dp[x,z]t-dp[z,t]x;
 y[w_]:=Total[Prepend[(b[j[#[[1]]],j[#[[2]]],yp[#[[1]]],yp[#[[2]]]]&/@parts[w]),zero]]+
          Total[Prepend[(c@@(j/@#)&/@parts3[w]),zero]];
 j[w_]:=j[w]=If[Length[w]==1,e[First[w]],inv[w]*y[w]];
 sub[w_,lens_]:=MapThread[Take[w,{#1,#2}]&,{Most[FoldList[Plus,1,lens]],Accumulate[lens]}];
 osp[w_]:=sub[w,#]&/@Select[Flatten[(Permutations/@IntegerPartitions[Length[w]]),1],
      Length[#]>=3&&OddQ[Length[#]]&&And@@(OddQ/@#)&];
 weight[v_]:=With[{z=Total[mom/@v[[1;;-1;;2]]]},(-1)^((Length[v]-1)/2) z.G.z];
 pn[w_]:=Total[(weight[#] Times@@(jn/@#))&/@osp[w]];
 jn[w_]:=jn[w]=If[Length[w]==1,1,-inv[w]*pn[w]];
 {dp[y[Most[word]],e[Last[word]]],pn[Most[word]]}];
verify[s_]:=Module[{n=s["n"],w=s["W"],cut=s["I"],tr=s["anchors"],g=Map[(Rational@@#)&,s["twiceGram"],{2}]/2,k,km,ki,l,r,
                     pre,post,mom,lower,left,sec,vals,red},
  k[i_]:=If[i==n,-ConstantArray[1,n-1],UnitVector[n-1,i]];
  ki=Total[k/@cut];If[ki.g.ki!=0,Return[$Failed]];
  pre=Take[w,First@FirstPosition[w,First[cut]]-1]; post=Drop[w,Length[pre]+Length[cut]];
  vals=Table[calc[k,g,w,tr,cut,u],{u,0,2}]; left=vals[[2]]-vals[[1]];sec=vals[[3]]-2vals[[2]]+vals[[1]];
  l[i_]:=If[i===0,-ki,k[i]];r[i_]:=If[i===0,ki,k[i]];
  lower=calc[l,g,Append[cut,0],{First[tr],0},{},0]*calc[r,g,Join[pre,{0},post],{0,Last[tr]},{},0]*{1,-1};
  <|"n"->n,"cut"->cut,"value"->(ToString[#,InputForm]&/@left),
    "lowerProduct"->(ToString[#,InputForm]&/@lower),"secondDifference"->sec,
    "difference"->left[[1]]-(-1)^(n/2)left[[2]],"pass"->(sec=={0,0}&&left==lower&&
      (ToString[#,InputForm]&/@left)===s["exact"]&&left[[1]]==(-1)^(n/2)left[[2]])|>];
rows=verify/@samples;
result=And@@(TrueQ[#["pass"]]&/@rows);
Print[ExportString[<|"version"->$Version,"rows"->rows,"pass"->result|>,"RawJSON"]];
Exit[If[result,0,1]];
