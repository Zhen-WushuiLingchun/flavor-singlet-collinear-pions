import YMEYM.QTDSSourceCoefficient272Block
import YMEYM.ChiralBridge
import YMEYM.CyclicMarkCoefficient103

/-!
# Component 272, module 3 (T3, T5, T4(b)): the three countings, each rooted tree counted once,
# and the free-field contact coefficient

Paper `manuscript/paper-v1.15.tex`: `eq:qtds-operator` (the `1/48` and `1/24` normalisations),
`prop:finite-source` / `eq:qtds-alln` (the right side counts every planar source-rooted tree once
with the `1/r` cyclic weight, as `eq:alln-action` does), `app:qtds-proof`.

* T3 `three_countings`: one chain, for the actual currents and either alternating assignment,
  `(1/48) * sum over all readings of (upper + lower Cayley block root)`
  `= (1/24) * sum over all readings of the quartic root entry (only one parity class is nonzero)`
  `= quarticSourceTreeSum (all starts, weight 1/r)`
  `= sum over canonical presentations of positions (each source-rooted partition once)`, and the
  chiral tree sum has the same canonical index set.
* T3 `parity_class_trap`: the deliberately wrong counting (restrict the starts of the `1/r` tree sum
  to one parity class) gives one half, for arbitrary currents.
* T5 `treeSum_map_eq_canon`: the chiral tree sum over the canonical presentations of the
  POSITION word (positions are the labels; repeated momenta allowed); `rooted_trees_counted_once`
  puts the chiral and the quartic canonical forms over the same index set.

T4(a), the abstract Cayley trace identity, is literally `ChiralAction.cayley_current`,
`ChiralAction.trace_cayley_pow_four`, `ChiralAction.trace_cayley_pow_four_smul` and
`ChiralAction.LM_eq`; no new theorem is stated for it here.

* T4(b) `contact_coefficient`: for the free one-letter table (`freeTable`, every interval
  current `1` on single letters and `0` otherwise; `wc_freeSeries_eq_single`: the free series is
  the one-letter part of the actual 129 current series) with the same source derivation, the
  `(1/48)`-normalised sum over all readings of the root entry of
  `((D^P F) (1 + F^2)^{-1})^4` is `ChiralAction.Vphi n t` with `t_i = 2 G(k_i, P)`
  (`freeRoot_sum_eq_Vphi`; the inverse is Mathlib's `Matrix` inverse, shown equal to the explicit
  right inverse by `wordMatrix_freeMap_RX`, so no totalised value enters); it is put
  next to the cited `ChiralBridge.normalized_half_weight_coefficient` (the normalised Cayley
  trace coefficient, same `t`), so both normalisations meet `V_{phi,n}`.
-/

set_option autoImplicit false

namespace YMEYM.QTDSSourceCoefficient272

open YMEYM.CayleyTrees YMEYM.QTDSLocalAlgebra119 YMEYM.QTDSWordDerivation121
  YMEYM.QTDSQuarticRecursion131 YMEYM.QTDSQuarticBridge131 YMEYM.QTDSCurrentMap129
  YMEYM.QTDSFourierMatrix YMEYM.QTDSWordPathBridge YMEYM.QTDSPolarizedRoot
  YMEYM.QTDSQuarticTreeSum237

/-! ## 1. Counting starts of one parity -/

section
variable {K : Type*} [Field K]

/-- Among `2 m` consecutive starts exactly `m` have a prescribed parity. -/
theorem sum_range_parity (c1 s : ℕ) (hs : s < 2) (m : ℕ) (x : K) :
    ∑ i ∈ Finset.range (2 * m), (if (c1 + i) % 2 = s then x else 0) = (m : K) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    by_cases h : (c1 + 2 * m) % 2 = s
    · rw [iteT h, iteF (show ¬ (c1 + (2 * m + 1)) % 2 = s by omega)]
      push_cast
      ring
    · rw [iteF h, iteT (show (c1 + (2 * m + 1)) % 2 = s by omega)]
      push_cast
      ring

end

/-! ## 2. T5: the chiral tree sum over canonical presentations of positions -/

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K) (P : V)

/-- **T5 (chiral side, positions as labels).** The literal chiral one-source tree sum
`eq:alln-action` of a relabelled word is the sum over the canonical presentations `c` of the
POSITION word (start = least boundary, `SourceCyclicTrees.canonSet`) of `V_{phi,r} * prod J_C`:
each planar source-rooted partition of the positions is counted once (its `r` presentations carry
`1/r` each). Any labels `k`; repeated momenta allowed. -/
theorem treeSum_map_eq_canon [CharZero K] {ι : Type*} [DecidableEq ι] (k : ι → V)
    (wp : List ι) :
    ChiralAction.treeSum G P (wp.map k) =
      ∑ c ∈ SourceCyclicTrees.canonSet wp,
        ChiralAction.Vlist (c.2.map fun b => ChiralAction.tBlock G P (b.map k)) *
          (c.2.map fun b => curr G (b.map k)).prod := by
  have hR : ChiralAction.treeSum G P (wp.map k) =
      ((List.range wp.length).map fun j => ((ChiralAction.srcSplits (wp.rotate j)).map fun p =>
        (1 / (p.length : K)) * ChiralAction.Vlist (p.map fun b => ChiralAction.tBlock G P (b.map k)) *
          (p.map fun b => curr G (b.map k)).prod).sum).sum := by
    unfold ChiralAction.treeSum
    rw [List.length_map]
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    rw [← List.map_rotate, ChiralAction.srcSplits_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_apply, List.length_map, List.map_map, Function.comp_def]
  rw [hR]
  refine (sum_presentations wp _).trans (Finset.sum_congr rfl fun c hc => ?_)
  obtain ⟨_, _, h4⟩ := canon_blocks hc
  have hne : (c.2.length : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i ∈ Finset.range c.2.length,
      (1 / ((c.2.rotate i).length : K)) *
          ChiralAction.Vlist ((c.2.rotate i).map fun b => ChiralAction.tBlock G P (b.map k)) *
        ((c.2.rotate i).map fun b => curr G (b.map k)).prod =
      (1 / (c.2.length : K)) *
        (ChiralAction.Vlist (c.2.map fun b => ChiralAction.tBlock G P (b.map k)) *
          (c.2.map fun b => curr G (b.map k)).prod) := by
    intro i _
    rw [List.length_rotate, List.map_rotate, List.map_rotate, SourceCyclicTrees.Vlist_rotate,
      (List.rotate_perm _ _).prod_eq]
    ring
  refine (Finset.sum_congr rfl hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hne,
    one_mul]

/-- **T5.** Both one-source tree sums of the same word are sums over the same index set, the
canonical presentations of the positions `0, ..., |w|-1`: every source-rooted planar tree is counted
once on the chiral side (`V_{phi,r} * prod J_C`) and once on the quartic side
(`W_r * prod` of the currents `A, M` on the alternating pattern of `s`). Any currents `A, M`.
The third conjunct is the frozen momentum-word form `SourceCyclicTrees.treeSum_eq_canonSum`
(cited, not re-proved: coefficient one on the canonical splits of each reading). -/
theorem rooted_trees_counted_once [CharZero K] (A M : List V → K) (w : List V) (s : ℕ)
    (hs : s < 2) :
    ChiralAction.treeSum G P w =
        ∑ c ∈ SourceCyclicTrees.canonSet (List.finRange w.length),
          ChiralAction.Vlist (c.2.map fun b => ChiralAction.tBlock G P (b.map w.get)) *
            (c.2.map fun b => curr G (b.map w.get)).prod ∧
      quarticSourceTreeSum G P A M s w =
        ∑ c ∈ SourceCyclicTrees.canonSet (List.finRange w.length),
          wVertex (c.2.map fun b => ChiralAction.tBlock G P (b.map w.get))
              (altPattern (decide (c.1 % 2 = s)) c.2.length) *
            polProd (fun b => A (b.map w.get)) (fun b => M (b.map w.get)) c.2
              (altPattern (decide (c.1 % 2 = s)) c.2.length) ∧
      ChiralAction.treeSum G P w = SourceCyclicTrees.canonSum G P w := by
  have hc := treeSum_map_eq_canon G P w.get (List.finRange w.length)
  have hq := quarticSourceTreeSum_map_eq_canon G w.get P A M (List.finRange w.length) s hs
  rw [List.map_get_finRange] at hc hq
  exact ⟨hc, hq, SourceCyclicTrees.treeSum_eq_canonSum G P w⟩

/-! ## 3. T3: the parity-class trap -/

/-- The trap, relabelled form. -/
theorem parity_class_trap_map [CharZero K] {ι : Type*} [DecidableEq ι] (A M : List V → K)
    (k : ι → V) (wp : List ι) (s : ℕ) (hs : s < 2) :
    ((List.range (wp.map k).length).map fun j => if j % 2 = s then
      ((ChiralAction.srcSplits ((wp.map k).rotate j)).map fun p =>
        (1 / (p.length : K)) *
          wVertex (p.map (ChiralAction.tBlock G P)) (altPattern (decide (j % 2 = s)) p.length) *
            polProd A M p (altPattern (decide (j % 2 = s)) p.length)).sum else 0).sum =
      (1 / 2 : K) * quarticSourceTreeSum G P A M s (wp.map k) := by
  rw [quarticSourceTreeSum_map_eq_canon G k P A M wp s hs, List.length_map]
  have hR : ∀ j ∈ List.range wp.length, (if j % 2 = s then
      ((ChiralAction.srcSplits ((wp.map k).rotate j)).map fun p =>
        (1 / (p.length : K)) *
          wVertex (p.map (ChiralAction.tBlock G P)) (altPattern (decide (j % 2 = s)) p.length) *
            polProd A M p (altPattern (decide (j % 2 = s)) p.length)).sum else 0) =
      ((ChiralAction.srcSplits (wp.rotate j)).map fun p => if j % 2 = s then
        (1 / (p.length : K)) * wVertex (p.map fun b => ChiralAction.tBlock G P (b.map k))
            (altPattern (decide (j % 2 = s)) p.length) *
          polProd (fun b => A (b.map k)) (fun b => M (b.map k)) p
            (altPattern (decide (j % 2 = s)) p.length) else 0).sum := by
    intro j _
    by_cases h : j % 2 = s
    · rw [iteT h, ← List.map_rotate, ChiralAction.srcSplits_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      rw [iteT h]
      simp only [Function.comp_apply, List.length_map, List.map_map, polProd_map,
        Function.comp_def]
    · rw [iteF h]
      exact (sum_map_eq_zero_of _ fun p _ => iteF h).symm
  refine (congrArg List.sum (List.map_congr_left hR)).trans ?_
  refine (sum_presentations wp _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hodd, heven, h4⟩ := canon_blocks hc
  have hterm : ∀ i ∈ Finset.range c.2.length,
      (if (c.1 + SourceCyclicTrees.off c.2 i) % 2 = s then
        (1 / ((c.2.rotate i).length : K)) *
          wVertex ((c.2.rotate i).map fun b => ChiralAction.tBlock G P (b.map k))
            (altPattern (decide ((c.1 + SourceCyclicTrees.off c.2 i) % 2 = s))
              (c.2.rotate i).length) *
          polProd (fun b => A (b.map k)) (fun b => M (b.map k)) (c.2.rotate i)
            (altPattern (decide ((c.1 + SourceCyclicTrees.off c.2 i) % 2 = s))
              (c.2.rotate i).length) else 0) =
      if (c.1 + i) % 2 = s then
        (1 / (c.2.length : K)) *
          (wVertex (c.2.map fun b => ChiralAction.tBlock G P (b.map k))
              (altPattern (decide (c.1 % 2 = s)) c.2.length) *
            polProd (fun b => A (b.map k)) (fun b => M (b.map k)) c.2
              (altPattern (decide (c.1 % 2 = s)) c.2.length)) else 0 := by
    intro i hi
    have hoff := off_mod_two c.2 hodd (Finset.mem_range.mp hi).le
    have hpar : decide ((c.1 + SourceCyclicTrees.off c.2 i) % 2 = s) =
        altBit (decide (c.1 % 2 = s)) i := by
      rw [show (c.1 + SourceCyclicTrees.off c.2 i) % 2 = (c.1 + i) % 2 by omega]
      exact decide_parity c.1 s hs i
    by_cases h : (c.1 + i) % 2 = s
    · rw [iteT (show (c.1 + SourceCyclicTrees.off c.2 i) % 2 = s by omega), iteT h, hpar,
        List.length_rotate, ← altPattern_rotate _ heven, List.map_rotate,
        wVertex_rotate _ _ (by rw [List.length_map, length_altPattern]),
        polProd_rotate _ _ _ _ (by rw [length_altPattern])]
      ring
    · rw [iteF (show ¬ (c.1 + SourceCyclicTrees.off c.2 i) % 2 = s by omega), iteF h]
  refine (Finset.sum_congr rfl hterm).trans ?_
  obtain ⟨m, hm⟩ : ∃ m, c.2.length = 2 * m := ⟨c.2.length / 2, by omega⟩
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hm, sum_range_parity c.1 s hs m]
  push_cast
  field_simp

/-- **T3 trap.** Restricting the starts of the `1/r` quartic tree sum to one parity class (the
classes of the operator side) gives exactly one half of it, for arbitrary currents `A, M`: the
operator's `1/24` on one class is NOT the tree sum's `1/r` on one class. -/
theorem parity_class_trap [CharZero K] (A M : List V → K) (w : List V) (s : ℕ) (hs : s < 2) :
    ((List.range w.length).map fun j => if j % 2 = s then
      ((ChiralAction.srcSplits (w.rotate j)).map fun p =>
        (1 / (p.length : K)) *
          wVertex (p.map (ChiralAction.tBlock G P)) (altPattern (decide (j % 2 = s)) p.length) *
            polProd A M p (altPattern (decide (j % 2 = s)) p.length)).sum else 0).sum =
      (1 / 2 : K) * quarticSourceTreeSum G P A M s w := by
  have h := parity_class_trap_map G P A M w.get (List.finRange w.length) s hs
  rw [List.map_get_finRange] at h
  exact h

/-- The trap with the actual currents: one half of the chiral tree sum. -/
theorem parity_class_trap_actual [CharZero K] (w : List V) (s : ℕ) (hs : s < 2) :
    ((List.range w.length).map fun j => if j % 2 = s then
      ((ChiralAction.srcSplits (w.rotate j)).map fun p =>
        (1 / (p.length : K)) *
          wVertex (p.map (ChiralAction.tBlock G P)) (altPattern (decide (j % 2 = s)) p.length) *
            polProd (curr G) (negCurrent G) p (altPattern (decide (j % 2 = s)) p.length)).sum
        else 0).sum =
      (1 / 2 : K) * ChiralAction.treeSum G P w := by
  rw [parity_class_trap G P (curr G) (negCurrent G) w s hs,
    ← finite_source_words G P w s hs]

end

/-! ## 4. T3: the three countings in one chain -/

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]

/-- **T3 headline.** For the actual currents and either alternating assignment `s`:
(i) `(1/48)` x all readings of the upper + lower Cayley block root entries
`= (1/24)` x all readings of the quartic root entry (of which only the `s`-parity readings are
nonzero, `quarticRoot_eq`);
(ii) that `= ` the quartic tree sum (all starts, weight `1/r`);
(iii) the quartic tree sum `=` its canonical form over the presentations of the positions;
(iv) the chiral tree sum `=` its canonical form over the SAME index set;
(v) the two tree sums agree (237 `finite_source_words`). Hypotheses: `im ^ 2 = -1`, `s < 2`. -/
theorem three_countings [CharZero K] (g : Matrix q q K) {im : K} (him : im ^ 2 = -1)
    (P : q → K) (w : List (q → K)) (s : ℕ) (hs : s < 2) :
    (1 / 48 : K) * ((List.range w.length).map fun j =>
        cayleyUpperRoot g im P s w j + cayleyLowerRoot g im P s w j).sum =
      (1 / 24 : K) * ((List.range w.length).map fun j =>
        quarticRoot g im P (curr (Matrix.toBilin' g)) (negCurrent (Matrix.toBilin' g)) s w j).sum ∧
    (1 / 24 : K) * ((List.range w.length).map fun j =>
        quarticRoot g im P (curr (Matrix.toBilin' g)) (negCurrent (Matrix.toBilin' g)) s w j).sum =
      quarticSourceTreeSum (Matrix.toBilin' g) P (curr (Matrix.toBilin' g))
        (negCurrent (Matrix.toBilin' g)) s w ∧
    quarticSourceTreeSum (Matrix.toBilin' g) P (curr (Matrix.toBilin' g))
        (negCurrent (Matrix.toBilin' g)) s w =
      ∑ c ∈ SourceCyclicTrees.canonSet (List.finRange w.length),
        wVertex (c.2.map fun b => ChiralAction.tBlock (Matrix.toBilin' g) P (b.map w.get))
            (altPattern (decide (c.1 % 2 = s)) c.2.length) *
          polProd (fun b => curr (Matrix.toBilin' g) (b.map w.get))
            (fun b => negCurrent (Matrix.toBilin' g) (b.map w.get)) c.2
            (altPattern (decide (c.1 % 2 = s)) c.2.length) ∧
    ChiralAction.treeSum (Matrix.toBilin' g) P w =
      ∑ c ∈ SourceCyclicTrees.canonSet (List.finRange w.length),
        ChiralAction.Vlist (c.2.map fun b => ChiralAction.tBlock (Matrix.toBilin' g) P (b.map w.get)) *
          (c.2.map fun b => curr (Matrix.toBilin' g) (b.map w.get)).prod ∧
    quarticSourceTreeSum (Matrix.toBilin' g) P (curr (Matrix.toBilin' g))
        (negCurrent (Matrix.toBilin' g)) s w = ChiralAction.treeSum (Matrix.toBilin' g) P w := by
  obtain ⟨h48, _, _⟩ := cayley_alt_trace_eq_treeSum g him P w s hs
  have hT1 := quartic_root_sum_eq_W g him P w s hs
  have hfs := finite_source_words (Matrix.toBilin' g) P w s hs
  obtain ⟨hc, hq, _⟩ := rooted_trees_counted_once (Matrix.toBilin' g) P (curr (Matrix.toBilin' g))
    (negCurrent (Matrix.toBilin' g)) w s hs
  exact ⟨by rw [h48, hT1, hfs], hT1, hq, hc, hfs.symm⟩

end

/-! ## 5. T4(b): the contact coefficient of the operator (free field) -/

section
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- The free (linear) field: every one-letter word with coefficient one (121 `letterField`). -/
noncomputable def freeSeries : WordSeries K ι := ∑ a : ι, letterField a

theorem coeff_freeSeries (n : ℕ) (w : List ι) :
    (PowerSeries.coeff n (freeSeries (K := K) (ι := ι))).coeff (FreeMonoid.ofList w) =
      if n = 1 ∧ w.length = 1 then 1 else 0 := by
  classical
  unfold freeSeries letterField
  rw [map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [PowerSeries.coeff_mk]
  by_cases hn : n = 1
  · have hs : ∀ a : ι, (if n = 1 then MonoidAlgebra.single (FreeMonoid.of a) (1 : K)
        else 0).coeff (FreeMonoid.ofList w) = if w = [a] then 1 else 0 := by
      intro a
      rw [iteT hn, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hw : w = [a]
      · rw [iteT (by rw [hw, FreeMonoid.ofList_singleton]), iteT hw]
      · refine (iteF (fun h => hw ?_)).trans (iteF hw).symm
        have h' := congrArg FreeMonoid.toList h
        rw [FreeMonoid.toList_of, FreeMonoid.toList_ofList] at h'
        exact h'.symm
    rw [Finset.sum_congr rfl fun a _ => hs a]
    rcases w with _ | ⟨b, _ | ⟨c, w⟩⟩
    · simp
    · simp [hn]
    · simp
  · simp [hn]

theorem constant_freeSeries : PowerSeries.constantCoeff (freeSeries (K := K) (ι := ι)) = 0 := by
  unfold freeSeries
  rw [map_sum]
  exact Finset.sum_eq_zero fun a _ => letterField_constant a

theorem graded_freeSeries : Graded (freeSeries (K := K) (ι := ι)) := fun n w hn => by
  rw [coeff_freeSeries, iteF]
  rintro ⟨h1, h2⟩
  exact hn (by omega)

theorem wc_freeSeries (u : List ι) :
    wc (freeSeries (K := K) (ι := ι)) u = if u.length = 1 then 1 else 0 := by
  unfold wc
  rw [coeff_freeSeries]
  by_cases h : u.length = 1
  · rw [iteT ⟨h, h⟩, iteT h]
  · rw [iteF (fun h' => h h'.2), iteF h]

/-- The free local map `X = Y = freeSeries` (frozen 120 `seriesLocalMap`). -/
noncomputable def freeMap : LocalMap (WordSeries K ι) :=
  QTDSFormalSeries120.seriesLocalMap freeSeries freeSeries constant_freeSeries constant_freeSeries

theorem wc_freeSeries_pow (m : ℕ) (u : List ι) :
    wc (freeSeries (K := K) (ι := ι) ^ m) u = if u.length = m then 1 else 0 := by
  induction m generalizing u with
  | zero =>
    rw [pow_zero, QTDSChiralDictionary236.wc_one]
    cases u <;> simp
  | succ m ih =>
    rw [pow_succ, wc_mul (QTDSChiralDictionary236.graded_pow graded_freeSeries m)
      graded_freeSeries]
    have h := QTDSChiralDictionary236.sum_cuts2_lengths u m 1 (fun _ => (1 : K))
    refine Eq.trans ?_ h
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [ih, wc_freeSeries]
    by_cases h1 : t.1.length = m <;> by_cases h2 : t.2.length = 1 <;> simp [h1, h2]

theorem wc_negSq_pow (r : ℕ) (u : List ι) :
    wc ((-freeSeries * freeSeries : WordSeries K ι) ^ r) u =
      if u.length = 2 * r then (-1 : K) ^ r else 0 := by
  rw [neg_mul, ← sq, neg_pow, ← pow_mul]
  rcases Nat.even_or_odd r with h | h
  · simp only [h.neg_one_pow, one_mul]
    rw [wc_freeSeries_pow]
  · simp only [h.neg_one_pow, neg_one_mul]
    rw [wc_neg, wc_freeSeries_pow]
    split_ifs <;> simp

theorem graded_freeMap_RX : Graded (freeMap (K := K) (ι := ι)).RX := by
  intro n w hn
  have h := QTDSChiralDictionary236.coeff_mul_seriesLocalMap_RX (freeSeries (K := K) (ι := ι))
    freeSeries constant_freeSeries constant_freeSeries 1 n
  rw [one_mul] at h
  unfold freeMap
  rw [h, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun r _ => graded_mul QTDSChiralDictionary236.graded_one
    (QTDSChiralDictionary236.graded_pow (graded_mul (graded_neg graded_freeSeries)
      graded_freeSeries) r) n w hn

/-- `R_X = (1 + Pi^2)^{-1}` of the free field: `(-1)^{|u|/2}` on even words, `0` on odd ones. -/
theorem wc_freeMap_RX (u : List ι) :
    wc (freeMap (K := K) (ι := ι)).RX u =
      if u.length % 2 = 0 then (-1 : K) ^ (u.length / 2) else 0 := by
  have h := QTDSChiralDictionary236.coeff_mul_seriesLocalMap_RX (freeSeries (K := K) (ι := ι))
    freeSeries constant_freeSeries constant_freeSeries 1 u.length
  rw [one_mul] at h
  unfold wc freeMap
  rw [h, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hr : ∀ r ∈ Finset.range (u.length + 1),
      (PowerSeries.coeff u.length (1 * (-freeSeries * freeSeries : WordSeries K ι) ^ r)).coeff
        (FreeMonoid.ofList u) = if u.length = 2 * r then (-1 : K) ^ r else 0 := by
    intro r _
    rw [one_mul]
    exact wc_negSq_pow r u
  rw [Finset.sum_congr rfl hr]
  by_cases he : u.length % 2 = 0
  · rw [iteT he, Finset.sum_eq_single (u.length / 2)]
    · rw [iteT (by omega)]
    · intro b _ hb
      rw [iteF (by omega)]
    · intro hb
      exact absurd (Finset.mem_range.mpr (by omega)) hb
  · rw [iteF he]
    exact Finset.sum_eq_zero fun r _ => iteF (by omega)

theorem wc_deriv_freeSeries (t : ι → K) (s : List ι) :
    wc ((seriesDeriv t).apply (freeSeries (K := K) (ι := ι))) s =
      if s.length = 1 then wordWeight t (FreeMonoid.ofList s) else 0 := by
  unfold wc
  rw [coeff_word_seriesDeriv, coeff_freeSeries]
  by_cases h : s.length = 1
  · rw [iteT ⟨h, h⟩, iteT h, mul_one]
  · rw [iteF (fun h' => h h'.1), iteF h, mul_zero]

theorem graded_freeK (t : ι → K) :
    Graded ((seriesDeriv t).apply (freeSeries (K := K) (ι := ι)) *
      (freeMap (K := K) (ι := ι)).RX) :=
  graded_mul (graded_deriv t graded_freeSeries) graded_freeMap_RX

theorem wc_freeK_nil (t : ι → K) :
    wc ((seriesDeriv t).apply (freeSeries (K := K) (ι := ι)) * (freeMap (K := K) (ι := ι)).RX)
      [] = 0 := by
  rw [wc_mul (graded_deriv t graded_freeSeries) graded_freeMap_RX]
  simp [cuts2, wc_deriv_freeSeries]

/-- The free source-current coefficient `K = (D^ Pi) R`: first letter weighted, sign by length. -/
theorem wc_freeK_cons (t : ι → K) (x : ι) (rest : List ι) :
    wc ((seriesDeriv t).apply (freeSeries (K := K) (ι := ι)) * (freeMap (K := K) (ι := ι)).RX)
      (x :: rest) = t x * (if rest.length % 2 = 0 then (-1 : K) ^ (rest.length / 2) else 0) := by
  rw [wc_mul (graded_deriv t graded_freeSeries) graded_freeMap_RX]
  have h := QTDSChiralDictionary236.sum_cuts2_lengths (x :: rest) 1 rest.length
    (fun s => wordWeight t (FreeMonoid.ofList s.1) * wc (freeMap (K := K) (ι := ι)).RX s.2)
  rw [iteT (by simp only [List.length_cons]; omega)] at h
  have hF : wordWeight t (FreeMonoid.ofList ((x :: rest).take 1)) *
      wc (freeMap (K := K) (ι := ι)).RX ((x :: rest).drop 1) =
      t x * (if rest.length % 2 = 0 then (-1 : K) ^ (rest.length / 2) else 0) := by
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      wc_freeMap_RX]
    simp [wordWeight]
  rw [← hF, ← h]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  have hl := congrArg List.length (mem_cuts2.mp hs)
  rw [List.length_append, List.length_cons] at hl
  rw [wc_deriv_freeSeries]
  by_cases h1 : s.1.length = 1
  · rw [iteT h1, iteT ⟨h1, by omega⟩]
  · rw [iteF h1, iteF (fun h' => h1 h'.1), zero_mul]

end

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K) (P : V)

omit P in
/-- The free field is the one-letter (all-singleton-block) part of the actual 129 current series:
its word coefficients agree with those of `currentSeries G k` on single letters
(`CayleyTrees.curr_singleton`) and vanish on all other words. -/
theorem wc_freeSeries_eq_single {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → V)
    (u : List ι) :
    wc (freeSeries (K := K) (ι := ι)) u =
      if u.length = 1 then wc (QTDSCurrentMap129.currentSeries G k) u else 0 := by
  rw [wc_freeSeries]
  by_cases h : u.length = 1
  · rw [iteT h, iteT h, wc_currentSeries]
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h
    rw [List.map_singleton, curr_singleton]
  · rw [iteF h, iteF h]

/-- The free `K` coefficient on a momentum word: `2 G(x, P) (-1)^{|rest|/2}` on odd words. -/
noncomputable def freeKCoeff : List V → K
  | [] => 0
  | x :: rest => 2 * G x P * (if rest.length % 2 = 0 then (-1 : K) ^ (rest.length / 2) else 0)

theorem wc_freeK_map {ι : Type*} [Fintype ι] (k : ι → V) (b : List ι) :
    wc ((seriesDeriv (fun a => 2 * G (k a) P)).apply (freeSeries (K := K) (ι := ι)) *
      (freeMap (K := K) (ι := ι)).RX) b = freeKCoeff G P (b.map k) := by
  cases b with
  | nil => rw [wc_freeK_nil]; rfl
  | cons x rest =>
    rw [wc_freeK_cons, List.map_cons]
    simp only [freeKCoeff, List.length_map]

theorem freeKCoeff_markSegment (w : List V) [NeZero w.length] (a b : Fin w.length)
    (hg : 0 < ChiralAction.gap w.length a b) :
    freeKCoeff G P (CyclicGradient103.markSegment w a b) =
      2 * G (w.get a) P * (if (ChiralAction.gap w.length a b - 1) % 2 = 0 then
        (-1 : K) ^ ((ChiralAction.gap w.length a b - 1) / 2) else 0) := by
  have hglt : ChiralAction.gap w.length a b < w.length := (b - a).isLt
  have ha : a.val < w.length := a.isLt
  obtain ⟨g', hg'⟩ : ∃ g', ChiralAction.gap w.length a b = g' + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hg).symm⟩
  unfold CyclicGradient103.markSegment
  rw [hg', List.rotate_eq_drop_append_take ha.le, List.drop_eq_getElem_cons ha, List.cons_append,
    List.take_succ_cons]
  simp only [freeKCoeff, List.length_take, List.length_append, List.length_drop,
    List.get_eq_getElem, Nat.add_sub_cancel]
  rw [show min g' (w.length - (a.val + 1) + min a.val w.length) = g' by omega]

/-- The cyclic sum of the free `K^4` word coefficients is the 103 positive-mark sum. -/
theorem free_operator_cyclic (w : List V) [NeZero w.length] :
    ((List.range w.length).map fun j =>
      wc (((seriesDeriv (fun a => 2 * G (w.get a) P)).apply
          (freeSeries (K := K) (ι := Fin w.length)) *
        (freeMap (K := K) (ι := Fin w.length)).RX) ^ 4) ((List.finRange w.length).rotate j)).sum =
      ∑ p ∈ CyclicGradient103.positiveMarks w.length,
        CyclicGradient103.markedWeight w (freeKCoeff G P) p := by
  rw [← CyclicGradient103.cyclicCoeff_four_eq_marks w (freeKCoeff G P)]
  unfold CyclicGradient103.cyclicCoeff
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  rw [QTDSChiralDictionary236.wc_pow_eq_cauchyCoeff (graded_freeK _) (wc_freeK_nil _)]
  have hw : w.rotate j = ((List.finRange w.length).rotate j).map w.get := by
    rw [List.map_rotate, List.map_get_finRange]
  rw [hw, QTDSChiralDictionary236.cauchyCoeff_map]
  exact congrArg (fun L => CyclicGradient103.cauchyCoeff 4 L _)
    (funext fun u => wc_freeK_map G P w.get u)

/-- On the positive marks only the odd-gap (`cyc4`) marks survive, each with the sign
`(-1)^{n/2-2}`. -/
theorem positiveMarks_free_sum (w : List V) [NeZero w.length] :
    ∑ p ∈ CyclicGradient103.positiveMarks w.length,
        CyclicGradient103.markedWeight w (freeKCoeff G P) p =
      (-1 : K) ^ (w.length / 2 - 2) *
        ∑ p ∈ ChiralAction.cyc4 w.length, ChiralAction.quad (fun i => 2 * G (w.get i) P) p := by
  rw [Finset.mul_sum]
  unfold CyclicGradient103.positiveMarks ChiralAction.cyc4
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨a, b, c, d⟩ := p
  simp only
  by_cases hpos : ChiralAction.gap w.length a b + ChiralAction.gap w.length b c +
      ChiralAction.gap w.length c d + ChiralAction.gap w.length d a = w.length ∧
      0 < ChiralAction.gap w.length a b ∧ 0 < ChiralAction.gap w.length b c ∧
      0 < ChiralAction.gap w.length c d ∧ 0 < ChiralAction.gap w.length d a
  · rw [iteT hpos]
    obtain ⟨hs, h1, h2, h3, h4⟩ := hpos
    unfold CyclicGradient103.markedWeight
    rw [freeKCoeff_markSegment G P w a b h1, freeKCoeff_markSegment G P w b c h2,
      freeKCoeff_markSegment G P w c d h3, freeKCoeff_markSegment G P w d a h4]
    by_cases hodd : ChiralAction.gap w.length a b + ChiralAction.gap w.length b c +
        ChiralAction.gap w.length c d + ChiralAction.gap w.length d a = w.length ∧
        Odd (ChiralAction.gap w.length a b) ∧ Odd (ChiralAction.gap w.length b c) ∧
        Odd (ChiralAction.gap w.length c d) ∧ Odd (ChiralAction.gap w.length d a)
    · rw [iteT hodd]
      obtain ⟨_, ⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩, ⟨k4, hk4⟩⟩ := hodd
      rw [iteT (by omega), iteT (by omega), iteT (by omega), iteT (by omega),
        show (ChiralAction.gap w.length a b - 1) / 2 = k1 by omega,
        show (ChiralAction.gap w.length b c - 1) / 2 = k2 by omega,
        show (ChiralAction.gap w.length c d - 1) / 2 = k3 by omega,
        show (ChiralAction.gap w.length d a - 1) / 2 = k4 by omega,
        show w.length / 2 - 2 = k1 + k2 + k3 + k4 by omega]
      dsimp only [ChiralAction.quad]
      rw [pow_add, pow_add, pow_add]
      ring
    · rw [iteF hodd]
      have hev : ¬ Odd (ChiralAction.gap w.length a b) ∨ ¬ Odd (ChiralAction.gap w.length b c) ∨
          ¬ Odd (ChiralAction.gap w.length c d) ∨ ¬ Odd (ChiralAction.gap w.length d a) := by
        have h' := not_and.mp hodd hs
        simp only [not_and_or] at h'
        exact h'
      rcases hev with he | he | he | he <;>
        obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp he
      · rw [iteF (show ¬ (ChiralAction.gap w.length a b - 1) % 2 = 0 by omega)]
        ring
      · rw [iteF (show ¬ (ChiralAction.gap w.length b c - 1) % 2 = 0 by omega)]
        ring
      · rw [iteF (show ¬ (ChiralAction.gap w.length c d - 1) % 2 = 0 by omega)]
        ring
      · rw [iteF (show ¬ (ChiralAction.gap w.length d a - 1) % 2 = 0 by omega)]
        ring
  · have hno : ¬ (ChiralAction.gap w.length a b + ChiralAction.gap w.length b c +
        ChiralAction.gap w.length c d + ChiralAction.gap w.length d a = w.length ∧
        Odd (ChiralAction.gap w.length a b) ∧ Odd (ChiralAction.gap w.length b c) ∧
        Odd (ChiralAction.gap w.length c d) ∧ Odd (ChiralAction.gap w.length d a)) := by
      rintro ⟨hs, ⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩, ⟨k4, hk4⟩⟩
      exact hpos ⟨hs, by omega, by omega, by omega, by omega⟩
    rw [iteF hpos, iteF hno]

/-- **Contact coefficient, word-series form.** `(1/48)` times the cyclic sum of the free-field
`((D^ Pi) R)^4` word coefficients is the literal chiral contact vertex `V_{phi,n}(t)`,
`t_i = 2 G(k_i, P)`. -/
theorem free_contact_sum [CharZero K] (w : List V) [NeZero w.length] :
    (1 / 48 : K) * ((List.range w.length).map fun j =>
      wc (((seriesDeriv (fun a => 2 * G (w.get a) P)).apply
          (freeSeries (K := K) (ι := Fin w.length)) *
        (freeMap (K := K) (ι := Fin w.length)).RX) ^ 4) ((List.finRange w.length).rotate j)).sum =
      ChiralAction.Vphi w.length (fun i => 2 * G (w.get i) P) := by
  rw [free_operator_cyclic, positiveMarks_free_sum,
    ChiralAction.sum_cyc4_eq_four_mul w.length _ (ChiralAction.quad_rot _),
    ← ChiralAction.oddGapSum_eq]
  unfold ChiralAction.Vphi
  ring

end

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]

/-- The free (one-letter) coefficient table on the positions of `u`. -/
noncomputable def freeTable (u : List (q → K)) :
    Matrix (Fin (u.length + 1)) (Fin (u.length + 1)) K :=
  tableField u (fun x => if x.length = 1 then 1 else 0)

theorem wordMatrix_freeSeries {ι : Type*} [Fintype ι] {u : List (q → K)}
    {v : List ι} {k : ι → q → K} (hk : v.map k = u) :
    wordMatrix u v (freeSeries (K := K) (ι := ι)) = freeTable u := by
  have hv : v.length = u.length := by rw [← hk, List.length_map]
  ext i j
  have hj := j.isLt
  simp only [wordMatrix, freeTable, tableField]
  by_cases hlt : i.val < j.val
  · rw [iteT hlt.le, iteT hlt, wc_freeSeries, posInterval_length v hlt.le (by omega),
      QTDSPolarizedRoot.intervalWord_length u i j hlt.le]
  · rw [iteF hlt]
    split_ifs with hle
    · rw [show j.val = i.val by omega, posInterval_self, wc_freeSeries]
      simp
    · rfl

theorem wordMatrix_freeMap_RX {ι : Type*} [Fintype ι] {u : List (q → K)}
    {v : List ι} {k : ι → q → K} (hk : v.map k = u) :
    wordMatrix u v (freeMap (K := K) (ι := ι)).RX = (1 + freeTable u * freeTable u)⁻¹ := by
  have hv : v.length = u.length := by rw [← hk, List.length_map]
  refine (Matrix.inv_eq_right_inv ?_).symm
  have h := congrArg (wordMatrix (K := K) u v) (freeMap (K := K) (ι := ι)).one_add_XY_mul_RX
  change wordMatrix u v ((1 + freeSeries * freeSeries) * (freeMap (K := K) (ι := ι)).RX) =
    wordMatrix u v 1 at h
  rw [wordMatrix_mul hv (graded_add QTDSChiralDictionary236.graded_one
      (graded_mul graded_freeSeries graded_freeSeries)) graded_freeMap_RX,
    wordMatrix_add, wordMatrix_one hv, wordMatrix_mul hv graded_freeSeries graded_freeSeries,
    wordMatrix_freeSeries hk] at h
  exact h

/-- Root entry on the `j`-th open reading of the free-field chiral operator
`((D^_P Pi) (1 + Pi^2)^{-1})^4` (unpolarised, `Pi` = the free one-letter table). -/
noncomputable def freeRoot (g : Matrix q q K) (im : K) (P : q → K) (w : List (q → K))
    (j : ℕ) : K :=
  (((sourceDeriv g im (wordPotential (w.rotate j)) P).apply (freeTable (w.rotate j)) *
      (1 + freeTable (w.rotate j) * freeTable (w.rotate j))⁻¹) ^ 4)
    (firstPosition (w.rotate j)) (lastPosition (w.rotate j))

theorem freeRoot_eq (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    (w : List (q → K)) (j : ℕ) :
    freeRoot g im P w j =
      wc (((seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P)).apply
          (freeSeries (K := K) (ι := Fin w.length)) *
        (freeMap (K := K) (ι := Fin w.length)).RX) ^ 4) ((List.finRange w.length).rotate j) := by
  have hk : ((List.finRange w.length).rotate j).map w.get = w.rotate j := by
    rw [List.map_rotate, List.map_get_finRange]
  have hv : ((List.finRange w.length).rotate j).length = (w.rotate j).length := by
    rw [← hk, List.length_map]
  unfold freeRoot
  rw [← wordMatrix_freeMap_RX hk, ← wordMatrix_freeSeries hk, ← wordMatrix_deriv g him P hk,
    ← wordMatrix_mul hv (graded_deriv _ graded_freeSeries) graded_freeMap_RX,
    ← wordMatrix_pow hv (graded_freeK _)]
  exact wordMatrix_root hv _

/-- **T4(b), matrix side alone** (no parity or Cayley-parameter hypothesis): `(1/48)` times the
rotation sum of the free-field root entries is `V_{phi,n}(t)`, `t_i = 2 G(k_i, P)`. -/
theorem freeRoot_sum_eq_Vphi [CharZero K] (g : Matrix q q K) {im : K} (him : im ^ 2 = -1)
    (P : q → K) (w : List (q → K)) [NeZero w.length] :
    (1 / 48 : K) * ((List.range w.length).map fun j => freeRoot g im P w j).sum =
      ChiralAction.Vphi w.length (fun i => 2 * Matrix.toBilin' g (w.get i) P) := by
  rw [← free_contact_sum (Matrix.toBilin' g) P w]
  exact congrArg (fun x => (1 / 48 : K) * x) (congrArg List.sum
    (List.map_congr_left fun j _ => freeRoot_eq g him P w j))

/-- **T4(b) headline.** For the free (one-letter) field on the position matrices, `(1/48)` times the
rotation sum of the root entries of `((D^_P Pi)(1 + Pi^2)^{-1})^4` is the chiral contact vertex
`V_{phi,n}(t)`, `t_i = 2 G(k_i, P)`; the second conjunct is the frozen `ChiralBridge` normalised
squarefree coefficient of `ChiralAction.LM` (cited, with its own hypotheses `c^2 = -a^2`,
`a != 0`, `n` even, `4 <= n`). -/
theorem contact_coefficient [CharZero K] (g : Matrix q q K) {im : K} (him : im ^ 2 = -1)
    (P : q → K) (w : List (q → K)) [NeZero w.length] (hn : Even w.length) (h4 : 4 ≤ w.length)
    (c a : K) (hca : c ^ 2 = -a ^ 2) (ha : a ≠ 0) :
    (1 / 48 : K) * ((List.range w.length).map fun j => freeRoot g im P w j).sum =
      ChiralAction.Vphi w.length (fun i => 2 * Matrix.toBilin' g (w.get i) P) ∧
    MvPowerSeries.coeff (ChiralAction.sqf w.length)
        (Matrix.trace (ChiralAction.LM (fun i => 2 * Matrix.toBilin' g (w.get i) P / 2) c hn ^ 4)) /
        (48 * a ^ w.length) =
      ChiralAction.Vphi w.length (fun i => 2 * Matrix.toBilin' g (w.get i) P) := by
  exact ⟨freeRoot_sum_eq_Vphi g him P w,
    ChiralBridge.normalized_half_weight_coefficient _ c a hca ha hn h4⟩

end

end YMEYM.QTDSSourceCoefficient272
