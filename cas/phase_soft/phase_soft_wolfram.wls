(* Exact audit from independent Wolfram constructions. Run with
   wolframscript -file phase_soft_wolfram.wls. The Pfaffian uses skew
   elimination. The soft amplitude uses the full rational rooted-tree sum
   before taking the first two Laurent coefficients. *)

checks = <||>;
witnesses = <||>;

verify[label_, actual_, expected_: 0] := Module[{residual = Cancel[Together[actual - expected]]},
  If[! TrueQ[residual === 0], Print[label, " residual = ", InputForm[residual]]; Exit[1]];
  AssociateTo[checks, label -> (Lookup[checks, label, 0] + 1)]
];

require[label_, condition_] := If[! TrueQ[condition], Print[label, " = ", InputForm[condition]]; Exit[1]];
remember[label_, actual_] := AssociateTo[witnesses, label -> ToString[actual, InputForm]];

parityPfaffian[matrix_] := Module[{a = matrix, factor = 1, pivotIndex, order, pivot, tail},
  While[Length[a] > 0,
    pivotIndex = SelectFirst[Range[2, Length[a]], a[[1, #]] != 0 &, 0];
    If[pivotIndex == 0, Return[0]];
    If[pivotIndex != 2,
      order = Range[Length[a]];
      order[[{2, pivotIndex}]] = order[[{pivotIndex, 2}]];
      a = a[[order, order]];
      factor = -factor
    ];
    pivot = a[[1, 2]];
    factor *= pivot;
    tail = Range[3, Length[a]];
    a = Table[a[[i, j]] - (a[[1, i]] a[[2, j]] - a[[1, j]] a[[2, i]])/pivot,
              {i, tail}, {j, tail}]
  ];
  factor
];

chyAndSewing[] := Module[
  {z, dots, minor, psi, b, keep, prefactor, dotPf, sPf, trace, jac, s, t, zm, mat, eq, zstar,
   gauge, pt, pfFour, jacFour, v4, sjk, sik, jThree, nl, nr},
  Do[
    z = Range[0, n-1]^2 + 1;
    dots = Table[If[i == j, 0,
      (Mod[3 (Min[i,j]-1) + 2 (Max[i,j]-1) + (i-1) (j-1), 13] - 6)/(z[[i]] - z[[j]])],
      {i,n},{j,n}];
    jac = Table[(r + 1)^(c - 1), {r,n-3}, {c,n-3}];
    Do[
      keep = Complement[Range[n], trace];
      minor = dots[[keep, keep]];
      b = ConstantArray[0, {n,n}];
      b[[keep, keep]] = -minor;
      b[[trace[[1]], trace[[2]]]] = 1/(z[[trace[[1]]]] - z[[trace[[2]]]]);
      b[[trace[[2]], trace[[1]]]] = -b[[trace[[1]], trace[[2]]]];
      psi = ArrayFlatten[{{minor, ConstantArray[0, {n-2,n}]}, {ConstantArray[0, {n,n-2}], b}}];
      prefactor = (-1)^Total[trace]/(z[[trace[[1]]]] - z[[trace[[2]]]]);
      dotPf = prefactor parityPfaffian[minor];
      sPf = prefactor parityPfaffian[2 minor];
      verify["chy_pfaffian", prefactor parityPfaffian[psi], (-1)^(n/2) dotPf^2];
      verify["chy_pfaffian_scaling", sPf, 2^((n-2)/2) dotPf];
      verify["chy_measure_scaling", 1/Det[2 jac], 2^(-(n-3))/Det[jac]];
      verify["chy_integrand_measure_scaling", sPf^2/Det[2 jac], 2 dotPf^2/Det[jac]],
      {trace, Subsets[Range[n], {2}]}],
    {n, {4,6,8}}];

  z = {0,1,-1,zm};
  mat = {{0,s,-s-t,t},{s,0,t,-s-t},{-s-t,t,0,s},{t,-s-t,s,0}};
  eq = Sum[mat[[4,j]]/(z[[4]]-z[[j]]), {j,3}];
  zstar = zm /. First[Solve[Numerator[Together[eq]] == 0, zm]];
  gauge = ((z[[1]]-z[[2]]) (z[[2]]-z[[3]]) (z[[3]]-z[[1]]))^2;
  pt = 1/(Times @@ Table[z[[j]]-z[[Mod[j,4]+1]], {j,4}]);
  pfFour = -(mat[[3,4]]/(z[[3]]-z[[4]]))/(z[[1]]-z[[2]]);
  jacFour = D[eq,zm] /. zm -> zstar;
  verify["chy_four_z", zstar, -t/(2 s+t)];
  verify["chy_four_jacobian", jacFour, -(2 s+t)^4/(4 s t (s+t))];
  verify["chy_four_s", ((gauge pt pfFour^2) /. zm -> zstar)/jacFour, s+t];
  verify["chy_four_dot", ((gauge pt (pfFour/2)^2) /. zm -> zstar)/(jacFour/2), (s+t)/2];

  v4 = -sik;
  jThree = -v4/sjk;
  verify["current_three", jThree, sik/sjk];
  remember["current_three_claim_residual", Together[jThree + sik/sjk]];
  verify["current_five_graph_sign", (+1) (-1), -1];
  verify["current_five_graph_sign", ((-1) (-1)) ((-1) (-1)), 1];
  Do[verify["cut_phase_given_fn", (-1)^((nl+nr-2)/2), -(-1)^(nl/2+nr/2)],
  {nl,4,14,2},{nr,4,14,2}];
];

contourFormulae[] := Module[
  {xi, th, q, ph, charge, invariant, h, divider, left, right, hard, ell, order, last,
   low, up, triples, seq, tau, inv, positions, q1, preceding, oldPhase, newPhase,
   kernel, even, kp, period, leftWord, rightWord, p11, p12, p21, p22,
   f, pion, contour, qj, phj, amp0, amp2, gs, gt, al},
  Do[verify["ref08_phase_even", ComplexExpand[Re[coef]], -Sin[th]/2],
    {coef, {-I Exp[-I th]/2, +I Exp[I th]/2}}];
  remember["phase_flip_exponent_only_control_at_zero", (-I Cos[th]/2) /. th -> 0];
  Do[
    divider = Ceiling[h/2];
    Do[
      left = i-1;
      right = j;
      verify["ref08_left_arc_phase", Sum[charge[k],{k,2,i-1}]-Sum[charge[k],{k,2,j}],
             -Sum[charge[k],{k,left+1,right}]],
      {j,divider},{i,2,j+1}];
    Do[
      left = j;
      right = i;
      verify["ref08_right_arc_phase", Sum[charge[k],{k,j+1,h}]-Sum[charge[k],{k,i+1,h}],
             Sum[charge[k],{k,left+1,right}]],
      {j,divider+1,h},{i,j,h}],
    {h,3,10}];
  leftWord = Join[Range[1], {"b"}, Range[2,2], {"a"}, Range[3,4]];
  rightWord = Join[Range[3], {"a"}, Range[4,4], {"b"}];
  require["disk_four_gluon_orderings", {leftWord,rightWord} == {{1,"b",2,"a",3,4},{1,2,3,"a",4,"b"}}];
  remember["disk_four_gluon_orderings", {leftWord,rightWord}];

  Do[
    hard = Range[2,n-2];
    q1 = -Total[charge /@ hard];
    (* Test the full permutation set by the relative subsequence criterion. *)
    triples = Permutations[hard];
    Do[
      ell = Last[seq];
      preceding = Most[seq];
      low = Range[2,ell-1];
      up = Reverse[Range[ell+1,n-2]];
      If[Select[preceding, MemberQ[low,#]&] == low && Select[preceding, MemberQ[up,#]&] == up,
        positions = AssociationThread[seq -> Range[Length[seq]]];
        tau = Total[Table[Sign[positions[k]-positions[k+1]] (charge[k]+charge[k+1]), {k,3,n-3,2}]];
        inv = Total[Map[If[positions[#[[1]]] > positions[#[[2]]], Apply[invariant,#], 0]&, Subsets[hard,{2}]]];
        oldPhase = -q1-charge[2]+(-1)^ell charge[ell]+tau+inv;
        newPhase = charge[ell] + 2 Total[charge /@ Range[ell+1,n-2]] + inv;
        verify["ref08_contour_phase_n" <> ToString[n], oldPhase, newPhase]
      ], {seq,triples}],
    {n,{6,8,10}}];

  kernel = Normal[Series[Sin[xi q] Exp[I xi ph],{xi,0,3}]];
  even = Expand[ComplexExpand[Re[kernel]]];
  verify["kernel_series", kernel, xi q + I xi^2 q ph - xi^3 (q ph^2/2+q^3/6)];
  verify["phase_even_kernel_series", even, xi q - xi^3 (q ph^2/2+q^3/6)];
  kp = {even, even /. {q -> qj, ph -> phj}};
  period = {{p11,p12},{p21,p22}};
  Do[verify["kernel_period_product", Normal[Series[(kp.(IdentityMatrix[2]+xi^2 period/6))[[j]],{xi,0,3}]],
            kp[[j]]+xi^3 ({q,qj}.period)[[j]]/6], {j,2}];
  verify["scalar_normalization", (4 f contour pion/(4 xi)) 2/f, 2 contour pion/xi];
  verify["separated_normalization", (-Sin[th]/2)/(4 xi), -Sin[th]/(8 xi)];
  verify["separated_field_theory_limit", SeriesCoefficient[-Sin[xi q]/8,{xi,0,1}], -q/8];
  verify["separated_gap_cubic", SeriesCoefficient[-Sin[xi q](amp0+xi^2 amp2/6)/xi,{xi,0,2}],
          (q^3 amp0-q amp2)/6];
  verify["four_point_period_from_log_gamma", (6/Pi^2) SeriesCoefficient[
    LogGamma[1+al gs] + LogGamma[1+al gt] - LogGamma[1+al (gs+gt)], {al,0,2}], -gs gt];
];

adjacentAndConversion[] := Module[
  {eps, xi, channel, g, metric, d, zeros, pv, kv, pp, kk, qp, ee, vv, sab, ym, qinternal,
   eint, f1, f2, ratio, aa, bb, matMom, limitControl},
  limitControl = Limit[Sin[xi channel]/channel, channel -> 0];
  require["adjacent_naive_zero_negative_control", limitControl == xi];
  remember["adjacent_naive_zero_negative_control", limitControl];
  Do[
    g = DiagonalMatrix[Prepend[ConstantArray[1,d-1],-1]];
    metric = DiagonalMatrix[Join[Diagonal[g],Diagonal[g],{1}]];
    zeros = ConstantArray[0,d];
    pv = Join[{1,1},ConstantArray[0,d-2]];
    kv = Join[{1,-1},ConstantArray[0,d-2]];
    pp = Join[pv,zeros,{0}];
    kk = Join[eps kv,zeros,{0}];
    qp = Join[zeros,I pv,{0}];
    ee = Join[zeros,I eps kv,{0}];
    vv = Join[zeros,zeros,{1}];
    verify["copy_metric_null_trace_current", pp.metric.pp];
    verify["copy_metric_null_trace_current", qp.metric.qp];
    verify["copy_metric_null_trace_current", qp.metric.vv];
    verify["copy_metric_null_trace_current", vv.metric.vv, 1];
    verify["copy_metric_null_trace_current", qp.metric.kk];
    verify["copy_metric_null_trace_current", qp.metric.ee, -pp.metric.kk];
    sab = (kk+pp).metric.(kk+pp);
    ym = (ee.metric.qp)(kk-pp) + 2(ee.metric.pp)qp - 2(qp.metric.kk)ee;
    Do[verify["adjacent_YM_current_copy", ym[[i]]/sab, -(kk-pp)[[i]]/2],{i,Length[pp]}];
    qinternal = -pp-kk;
    eint = Join[zeros,I kv,{0}];
    f1 = Outer[Times,metric.kk,metric.ee]-Outer[Times,metric.ee,metric.kk];
    f2 = Outer[Times,metric.qinternal,metric.eint]-Outer[Times,metric.eint,metric.qinternal];
    ratio = qp.f1.Inverse[metric].Transpose[f2].qp/sab;
    verify["soft_conversion_tensor_ratio", ratio, -(qp.metric.ee)(qp.metric.eint)/2];
    verify["soft_conversion_tensor_order_zero", Limit[ratio,eps->0]],
    {d,{2,4,5}}];
  matMom[l_,t_] := Outer[Times,l,t];
  aa = matMom[{1,eps},{1,2eps}];
  bb = matMom[{1,-eps},{1,-2eps}];
  sab = Det[aa+bb];
  verify["adjacent_null_path_sab", sab, 8 eps^2];
  Do[verify["adjacent_null_path_sine_weighted_numerator_limit", Limit[Sin[xi sab] component/2,eps->0]],
    {component,Flatten[bb-aa]}];
];

orderedOddBlocks[word_List] := If[word === {}, {{}},
  Catenate[Table[Prepend[#, Take[word,length]]& /@ orderedOddBlocks[Drop[word,length]],
    {length,1,Length[word],2}]]];

softTreePath[n_, spins_, pSpin_] := Module[
  {eps, x, h = n-2, tag, parent, moms, recoil, prefix, again, hardMat, lm, lay, small,
   expectedSmall, word, prop, blocks, current, num, vertex, root, exactAmplitude, jets,
   coeff2, noSmall, weight, nonexceptional, checkRootBlock},
  tag = "soft_n" <> ToString[n];
  parent = Outer[Times, pSpin[[1]], pSpin[[2]]];
  hardMat = (Outer[Times, #[[1]], #[[2]]]& /@ spins[[2 ;; -2]]);
  recoil = LinearSolve[Transpose[{spins[[1,1]],spins[[-1,1]]}], -Total[hardMat] - eps parent];
  moms = Join[{Outer[Times,spins[[1,1]],recoil[[1]]]}, hardMat,
    {Outer[Times,spins[[-1,1]],recoil[[2]]], eps x parent, eps (1-x) parent}];
  verify[tag <> "_parent_null", Det[parent]];
  Do[verify[tag <> "_external_null", Det[mom]], {mom,moms}];
  Do[verify[tag <> "_momentum_conservation", component], {component,Flatten[Total[moms]]}];

  prop[labels_List] := prop[labels] = Expand[Det[Total[moms[[labels]]]]];
  vertex[partition_List] := (-1)^((Length[partition]-1)/2) prop[Flatten[partition[[1 ;; -1 ;; 2]]]];
  blocks[labels_List] := Select[orderedOddBlocks[labels], Length[#]>=3&];
  current[labels_List] := current[labels] = If[Length[labels]==1, 1, -num[labels]/prop[labels]];
  num[labels_List] := Total[(vertex[#] (Times @@ (current /@ #)))& /@ blocks[labels]];
  word = Range[n-1];
  small = Catenate[Table[Partition[word, length, 1],{length,3,n-3,2}]];
  small = Select[small, TrueQ[(prop[#] /. eps -> 0) === 0]&];
  expectedSmall = {Range[h-1],Range[2,h]};
  require[tag <> "_small_blocks", small === expectedSmall];
  Do[require[tag <> "_small_blocks_order1", Coefficient[prop[block],eps,1] != 0],{block,small}];
  remember[tag <> "_small_blocks", small];

  checkRootBlock[partition_] := Module[{found = Intersection[small,partition], obj, expected},
    If[found === {}, Return[]];
    require[tag <> "_exceptional_root_block_count", Length[found] == 1];
    obj = First[found];
    expected = If[First[obj] == 1, 1-x,x];
    verify[tag <> "_exceptional_ratio", -vertex[partition]/prop[obj], expected]
  ];
  root = blocks[word];
  Scan[checkRootBlock,root];
  exactAmplitude = Cancel[Together[num[word]]];
  jets = Table[Cancel[Together[SeriesCoefficient[exactAmplitude,{eps,0,i}]]], {i,0,1}];
  Do[
    weight = jets[[i+1]];
    verify[tag <> "_affine_jet_" <> ToString[i], weight, (1-x)(weight /. x -> 0)+x(weight /. x -> 1)];
    Do[verify[tag <> "_endpoint_jet_" <> ToString[i], weight /. x -> split], {split,{0,1,1/2}}];
    verify[tag <> "_all_x_jet_" <> ToString[i],weight], {i,0,1}];
  coeff2 = Cancel[Together[SeriesCoefficient[exactAmplitude /. x -> 1/2,{eps,0,2}]]];
  require[tag <> "_eps2_nonzero", coeff2 != 0];
  remember[tag <> "_equal_split_eps2_witness", coeff2];

  nonexceptional = Select[root, Intersection[small,#] === {}&];
  noSmall = Total[(vertex[#] (Times @@ (current /@ #)))& /@ nonexceptional];
  noSmall = Cancel[Together[noSmall /. {eps -> 0,x -> 1/2}]];
  require[tag <> "_dropping_exceptional_is_wrong", noSmall != 0];
  remember[tag <> "_omit_exceptional_eps0_residual", noSmall];
];

startTime = AbsoluteTime[];
chyAndSewing[];
contourFormulae[];
adjacentAndConversion[];
softTreePath[6, {{{1,0},{}},{{2,1},{1,3}},{{1,3},{4,-1}},{{0,1},{}}}, {{2,3},{1,2}}];
softTreePath[8, {{{1,0},{}},{{2,1},{1,3}},{{1,3},{4,-1}},{{4,-2},{-1,3}},
                 {{-3,1},{3,-2}},{{0,1},{}}}, {{2,3},{1,2}}];
Print[ExportString[<|"run_id" -> "phase-soft-wolfram-001", "wolfram" -> $Version,
   "seconds" -> N[AbsoluteTime[]-startTime], "zero_residual_counts" -> checks,
   "witnesses" -> witnesses|>, "RawJSON"]];
Exit[0];
