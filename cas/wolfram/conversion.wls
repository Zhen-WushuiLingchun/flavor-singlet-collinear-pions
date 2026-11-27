ClearAll["Global`*"];
metric = DiagonalMatrix[{1,-1,-1,-1,-1,1,1,1,1}];
dot[u_,v_] := u.metric.v;
null[{x_,y_,z_}] := {x^2+y^2+z^2,x^2+y^2-z^2,2 x z,2 y z};
physical[x_] := Join[x, ConstantArray[0,5]];
copy[x_] := Join[ConstantArray[0,4],x,{0}];
pol = {1,4,-3,2,6,-1,8,3,2};
inner = {3,-2,5,1,7,-4,2,9,-5};
pairs = {{{1,2,3},{2,-1,5}},{{3,1,-2},{1,4,1}},{{2,5,1},{-3,2,4}},
         {{1,-1,4},{5,2,-1}},{{4,3,2},{1,1,-6}},{{2,-3,1},{3,5,2}}};
strength[u_,v_] := Outer[Times,u,v]-Outer[Times,v,u];
row[pp_,kk_,mode_] := Module[{p=physical[null[pp]],k=physical[null[kk]],
   q=copy[null[pp]],e=If[mode==1,pol,copy[null[kk]]],l,num,den},
   l=-p-k;
   num=dot[q.metric.strength[k,e],q.metric.strength[l,inner]];
   den=dot[p+k,p+k];
   {dot[k,p],num/den,-dot[q,e] dot[q,inner]/2}];
(* The free symmetric pairing, with basis order Q,P,k,e,f. *)
g=Table[Subscript[s,Min[i,j],Max[i,j]],{i,5},{j,5}];
{cq,cp,ck,ce,cf}=IdentityMatrix[5];
contract=Expand[(cq.g.strength[ck,ce]).g.(cq.g.strength[-cp-ck,cf])];
prop=Expand[(cp+ck).g.(cp+ck)];
on={g[[2,2]]->0,g[[3,3]]->0,g[[1,2]]->0,g[[1,3]]->0};
res=Expand[contract+prop*g[[1,4]]*g[[1,5]]/2];
rows=Flatten[Table[row[p[[1]],p[[2]],m],{p,pairs},{m,2}],1];
controls=Table[Expand[res/.Delete[on,i]],{i,4}];
pass=And[Expand[contract/.on]==-g[[2,3]]g[[1,4]]g[[1,5]],Expand[prop/.on]==2g[[2,3]],
 (res/.on)===0,And@@(#=!=0&/@controls),And@@(#[[1]]!=0&&#[[2]]==#[[3]]&/@rows)];
Print[ExportString[<|"version"->$Version,"pass"->pass,
  "basis"->{"Q","P","k","e","f"},"numeratorCoefficient"->Coefficient[contract/.on,g[[2,3]]g[[1,4]]g[[1,5]]],
  "denominatorCoefficient"->Coefficient[prop/.on,g[[2,3]]],"residual"->(res/.on),
  "rows"->Map[ToString[#,InputForm]&,rows,{2}],"negativePolynomials"->(ToString[#,InputForm]&/@controls)|>,"RawJSON"]];
Exit[If[TrueQ[pass],0,1]];
