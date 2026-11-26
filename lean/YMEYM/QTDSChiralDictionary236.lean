import YMEYM.QTDSQuarticBridge131
import YMEYM.QTDSBlockTrace119
import YMEYM.CyclicGradientAction103

/-!
# Component 236: word-series coefficient calculus and the chiral source dictionary (QTDS Q-A)

Objects (all frozen, reused by name).
* `J := QTDSCurrentMap129.currentSeries G k`, the actual ordered Cayley current series; its word
  coefficient at degree `|w|` is `CayleyTrees.curr G (w.map k)`.
* `m := QTDSCurrentMap129.currentMap G k = seriesLocalMap J J _ _` (both off-diagonal blocks equal `J`;
  no polarity); `m.RX = (1 + J J)⁻¹`, `m.RY = 1 - m.B J`, `m.B = J m.RX` (component 119).
* `D := QTDSWordDerivation121.seriesDeriv (fun i => 2 * G (k i) P)`: the word derivation multiplying a word
  by `Σ_{i ∈ w} 2 G(k_i, P)`; this equals `ChiralAction.tBlock G P (w.map k) = 2 G(total, P)`
  (`wordWeight_ofList_eq_tBlock`, proved by linearity).
* `QTDSQuarticBridge131.Graded`, `wc` (word coefficient at degree equal to the word length).
* `CyclicK4Direct.Kcoeff`, `CyclicGradient103.cauchyCoeff`/`cyclicCoeff`,
  `CyclicCauchyData094.cyclicUnflattenedK4`, `ChiralAction.treeSum` (literal `eq:alln-action`).

Main results.
* V1: gradedness of `m.RX`, `m.RY`, `m.B`, `D.apply J`, `D.apply J * m.RX`; `m.RY = m.RX`;
  `wc (f ^ r) u = cauchyCoeff r (wc f) u` for graded `f` with `wc f [] = 0`.
* V2 `wc_sourceK`: `wc (D.apply J * m.RX) u = Kcoeff G P (u.map k)`.
* V3 `chiral_operator_eq_treeSum`: `(1/48) Σ_{j<|w|} wc ((D.apply J * m.RX)^4) (w.rotate j)
  = treeSum G P (w.map k)`.
* V4: `U m D + V m D = (D.apply J * m.RX)^2`, hence `(U + V)^2 = (D.apply J * m.RX)^4` as series.

Scope. These are exact identities of formal word series and finite sums; no kinematic hypothesis is
used. Nothing here is the block trace `|_alt` of paper `eq:qtds-operator`, the quartic `W` side, or
`prop:finite-source`; no paper statement is proved, and Theorem 1 is not addressed.
-/

set_option autoImplicit false

namespace YMEYM.QTDSChiralDictionary236

open YMEYM.CayleyTrees YMEYM.QTDSLocalAlgebra119 YMEYM.QTDSFormalSeries120
  YMEYM.QTDSWordDerivation121 YMEYM.QTDSCurrentMap129 YMEYM.QTDSQuarticRecursion131
  YMEYM.QTDSQuarticBridge131

/-! ## 1. Two-piece cut lemma -/

section
variable {α β : Type*}

/-- Enumeration of pairs of block lists obtained by cutting `u` in two and splitting each part. -/
def splitPairs (u : List α) : List (List (List α) × List (List α)) :=
  (cuts2 u).flatMap fun t => (splits t.1).flatMap fun a => (splits t.2).map fun c => (a, c)

theorem mem_splitPairs {u : List α} {s : List (List α) × List (List α)} :
    s ∈ splitPairs u ↔ s.1 ++ s.2 ∈ splits u := by
  obtain ⟨a, c⟩ := s
  simp only [splitPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_cuts2,
    mem_splits_iff, List.flatten_append, List.mem_append]
  constructor
  · rintro ⟨⟨x, z⟩, hxz, a', ⟨ha1, ha2⟩, c', ⟨hc1, hc2⟩, rfl, rfl⟩
    simp only at hxz ha1 hc1
    refine ⟨by rw [ha1, hc1, hxz], ?_⟩
    rintro d (hd | hd)
    · exact ha2 d hd
    · exact hc2 d hd
  · rintro ⟨hf, hne⟩
    exact ⟨(a.flatten, c.flatten), hf, a, ⟨rfl, fun d hd => hne d (Or.inl hd)⟩,
      c, ⟨rfl, fun d hd => hne d (Or.inr hd)⟩, rfl, rfl⟩

theorem nodup_splitPairs (u : List α) : (splitPairs u).Nodup := by
  refine nodup_flatMap_of_inv (fun s => (s.1.flatten, s.2.flatten)) (nodup_cuts2 u) ?_ ?_
  · intro t _
    refine nodup_flatMap_of_inv (fun s => s.1) (nodup_splits _) ?_ ?_
    · intro a _
      refine (nodup_splits _).map ?_
      intro c c' h
      simp only [Prod.mk.injEq, true_and] at h
      exact h
    · intro a _ s hs
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs
      rfl
  · intro t _ s hs
    obtain ⟨a, ha, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    rw [mem_splits_iff] at ha hc
    simp only [ha.1, hc.1]

/-- **Two-piece cut lemma.** Summing over the splits `p` of `u` and the cuts `p = a ++ c` equals
cutting `u = x ++ z` and splitting each part independently (analogue of 131 `sum_splits_cuts3`). -/
theorem sum_splits_cuts2 [AddCommMonoid β] (u : List α)
    (F : List (List α) × List (List α) → β) :
    ((splits u).map fun p => ((cuts2 p).map F).sum).sum =
      ((cuts2 u).map fun t => ((splits t.1).map fun a =>
        ((splits t.2).map fun c => F (a, c)).sum).sum).sum := by
  have hL : ((splits u).map fun p => ((cuts2 p).map F).sum).sum =
      (((splits u).flatMap cuts2).map F).sum :=
    (sum_map_flatMap _ _ _).symm
  have hR : ((cuts2 u).map fun t => ((splits t.1).map fun a =>
        ((splits t.2).map fun c => F (a, c)).sum).sum).sum =
      ((splitPairs u).map F).sum := by
    rw [splitPairs, sum_map_flatMap]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [sum_map_flatMap]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [List.map_map]
    rfl
  rw [hL, hR]
  refine sum_map_congr_nodup ?_ (nodup_splitPairs u) ?_ _
  · exact nodup_flatMap_of_inv (fun s => s.1 ++ s.2) (nodup_splits u)
      (fun p _ => nodup_cuts2 p) (fun p _ s hs => mem_cuts2.mp hs)
  · intro s
    rw [mem_splitPairs, List.mem_flatMap]
    constructor
    · rintro ⟨p, hp, hs⟩
      rw [mem_cuts2] at hs
      rwa [hs]
    · intro hs
      exact ⟨_, hs, mem_cuts2.mpr rfl⟩

/-- Selecting the two-piece cut of prescribed lengths. -/
theorem sum_cuts2_lengths [AddCommMonoid β] (p : List α) (i j : ℕ)
    (F : List α × List α → β) :
    ((cuts2 p).map fun t => if t.1.length = i ∧ t.2.length = j then F t else 0).sum =
      if p.length = i + j then F (p.take i, p.drop i) else 0 := by
  split_ifs with hp
  · have hmem : (p.take i, p.drop i) ∈ cuts2 p := by
      rw [mem_cuts2]
      exact List.take_append_drop i p
    rw [sum_map_eq_single (nodup_cuts2 p) hmem]
    · rw [iteT (by simp only [List.length_take, List.length_drop]; omega)]
    · intro t ht hne
      rw [iteF]
      rintro ⟨h1, h2⟩
      apply hne
      obtain ⟨a, c⟩ := t
      simp only at h1 h2
      have ht' := mem_cuts2.mp ht
      simp only at ht'
      subst ht'
      rw [List.take_left' h1, List.drop_left' h1]
  · refine sum_map_eq_zero_of _ fun t ht => iteF ?_
    rintro ⟨h1, h2⟩
    have hl := congrArg List.length (mem_cuts2.mp ht)
    simp only [List.length_append] at hl
    omega

end

/-! ## 2. The nonempty consecutive Cauchy coefficient of 103 -/

section
variable {α K : Type*} [CommSemiring K]

theorem cauchyCoeff_eq_sum_ite (r : ℕ) (L : List α → K) (w : List α) :
    CyclicGradient103.cauchyCoeff r L w =
      ((splits w).map fun q => if q.length = r then (q.map L).prod else 0).sum := by
  unfold CyclicGradient103.cauchyCoeff CyclicGradient103.cutWords
  rw [sum_filter_eq_sum_ite]
  simp only [decide_eq_true_eq]

theorem cauchyCoeff_zero (L : List α → K) (w : List α) :
    CyclicGradient103.cauchyCoeff 0 L w = if w = [] then 1 else 0 := by
  rw [cauchyCoeff_eq_sum_ite]
  cases w with
  | nil => simp [splits_nil]
  | cons a w =>
    rw [iteF (List.cons_ne_nil a w)]
    refine sum_map_eq_zero_of _ fun q hq => iteF ?_
    intro h0
    have hf := (mem_splits_iff.mp hq).1
    rw [List.eq_nil_of_length_eq_zero h0] at hf
    simp at hf

/-- Peeling the last factor of the `(r+1)`-fold nonempty Cauchy coefficient. The condition
`L [] = 0` is needed: the last cut piece may a priori be empty. -/
theorem cauchyCoeff_succ (L : List α → K) (hL : L [] = 0) (r : ℕ) (w : List α) :
    CyclicGradient103.cauchyCoeff (r + 1) L w =
      ((cuts2 w).map fun t => CyclicGradient103.cauchyCoeff r L t.1 * L t.2).sum := by
  set Q : List (List α) → K := fun q => (q.map L).prod with hQ
  have h1 : ∀ p ∈ splits w, (if p.length = r + 1 then Q p else 0) =
      ((cuts2 p).map fun t => if t.1.length = r ∧ t.2.length = 1 then
        Q (t.1 ++ t.2) else 0).sum := by
    intro p _
    rw [sum_cuts2_lengths p r 1 (fun t => Q (t.1 ++ t.2))]
    simp only [List.take_append_drop]
  have hf : ∀ a c : List (List α),
      (if a.length = r ∧ c.length = 1 then Q (a ++ c) else 0) =
        (if a.length = r then Q a else 0) * (if c.length = 1 then Q c else 0) := by
    intro a c
    by_cases ha : a.length = r <;> by_cases hc : c.length = 1 <;>
      simp [ha, hc, hQ, List.map_append, List.prod_append]
  rw [cauchyCoeff_eq_sum_ite, List.map_congr_left h1, sum_splits_cuts2]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [hf]
  have hc : ((splits t.2).map fun c => if c.length = 1 then Q c else 0).sum = L t.2 := by
    rw [sum_splits_length_one t.2 Q (by simp [hQ, hL])]
    simp [hQ]
  rw [cauchyCoeff_eq_sum_ite, ← hc, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [← List.sum_map_mul_left]

/-- Relabelling the letters commutes with the nonempty Cauchy coefficient. -/
theorem cauchyCoeff_map {γ : Type*} (r : ℕ) (L : List γ → K) (f : α → γ) (w : List α) :
    CyclicGradient103.cauchyCoeff r L (w.map f) =
      CyclicGradient103.cauchyCoeff r (fun u => L (u.map f)) w := by
  rw [cauchyCoeff_eq_sum_ite, cauchyCoeff_eq_sum_ite, splits_map, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, List.length_map, List.map_map, Function.comp_def]

end

/-! ## 3. The resolvent `RX` of a formal local map as a truncated geometric series -/

section
variable {R : Type*} [Ring R]

/-- `RX = Σ_{r<N} (-XY)^r + RX (-XY)^N`, from `RX (1 + XY) = 1` (component 119). -/
theorem seriesLocalMap_RX_geometric_remainder (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0) (hY : PowerSeries.constantCoeff Y = 0) (N : ℕ) :
    (seriesLocalMap X Y hX hY).RX =
      (∑ r ∈ Finset.range N, (-X * Y) ^ r) + (seriesLocalMap X Y hX hY).RX * (-X * Y) ^ N := by
  let m := seriesLocalMap X Y hX hY
  have hi : m.RX * (1 + X * Y) = 1 := m.RX_mul_one_add_XY
  have hs : m.RX = 1 + m.RX * (-X * Y) := by
    calc
      m.RX = m.RX * (1 + X * Y) + m.RX * (-X * Y) := by noncomm_ring
      _ = 1 + m.RX * (-X * Y) := by rw [hi]
  change m.RX = _ + m.RX * _
  induction N with
  | zero => simp
  | succ N ih =>
    calc
      m.RX = (∑ r ∈ Finset.range N, (-X * Y) ^ r) + m.RX * (-X * Y) ^ N := ih
      _ = (∑ r ∈ Finset.range N, (-X * Y) ^ r) + (1 + m.RX * (-X * Y)) * (-X * Y) ^ N := by
            conv_rhs => arg 2; arg 1; rw [← hs]
      _ = _ := by rw [Finset.sum_range_succ, pow_succ']; noncomm_ring

/-- Each coefficient of `f * RX` is a finite sum; no convergence argument. -/
theorem coeff_mul_seriesLocalMap_RX (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0) (hY : PowerSeries.constantCoeff Y = 0)
    (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * (seriesLocalMap X Y hX hY).RX) =
      ∑ r ∈ Finset.range (n + 1), PowerSeries.coeff n (f * (-X * Y) ^ r) := by
  have hz : PowerSeries.constantCoeff (-X * Y) = 0 := by simp [hX]
  have ho := PowerSeries.le_order_pow_of_constantCoeff_eq_zero (n + 1) hz
  have hr : PowerSeries.coeff n
      ((f * (seriesLocalMap X Y hX hY).RX) * (-X * Y) ^ (n + 1)) = 0 := by
    apply PowerSeries.coeff_mul_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) ho
  have h := congrArg (fun g => PowerSeries.coeff n (f * g))
    (seriesLocalMap_RX_geometric_remainder X Y hX hY (n + 1))
  simp only [mul_add, Finset.mul_sum, map_add, map_sum] at h
  rw [h, ← mul_assoc, hr, add_zero]

end

/-! ## 4. Generic graded word-series facts -/

section
variable {K ι : Type*} [Field K]

theorem graded_one : Graded (1 : WordSeries K ι) := by
  classical
  intro n w hn
  rw [PowerSeries.coeff_one]
  split_ifs with h0
  · subst h0
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exfalso
      apply hn
      have hl := congrArg (fun u : FreeMonoid ι => u.toList.length) h
      simpa using hl.symm
    · rfl
  · simp

theorem graded_pow {f : WordSeries K ι} (hf : Graded f) (r : ℕ) : Graded (f ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact graded_one
  | succ r ih => rw [pow_succ]; exact graded_mul ih hf

theorem wc_one (u : List ι) : wc (1 : WordSeries K ι) u = if u = [] then 1 else 0 := by
  unfold wc
  cases u with
  | nil => simp [PowerSeries.coeff_one]
  | cons a u => simp [PowerSeries.coeff_one]

/-- **V1 (Cauchy form).** For a graded word series with no empty-word coefficient, the word
coefficient of `f ^ r` is the literal 103 `r`-fold nonempty consecutive Cauchy coefficient. -/
theorem wc_pow_eq_cauchyCoeff {f : WordSeries K ι} (hf : Graded f) (h0 : wc f [] = 0)
    (r : ℕ) (u : List ι) :
    wc (f ^ r) u = CyclicGradient103.cauchyCoeff r (wc f) u := by
  induction r generalizing u with
  | zero => rw [pow_zero, wc_one, cauchyCoeff_zero]
  | succ r ih =>
    rw [pow_succ, wc_mul (graded_pow hf r) hf, cauchyCoeff_succ (wc f) h0]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [ih]

end

/-! ## 5. The actual current map, its resolvent and the source derivative -/

section
variable {K ι V : Type*} [Field K] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V) (P : V)

omit [Fintype ι] [DecidableEq ι] in
/-- The word weight of `D = seriesDeriv (fun i => 2 G(k_i,P))` is the chiral block tag
`t_B = ChiralAction.tBlock G P B = 2 G(total B, P)`. -/
theorem wordWeight_ofList_eq_tBlock (u : List ι) :
    wordWeight (fun i => 2 * G (k i) P) (FreeMonoid.ofList u) =
      ChiralAction.tBlock G P (u.map k) := by
  unfold wordWeight ChiralAction.tBlock CayleyTrees.total
  rw [FreeMonoid.toList_ofList]
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.map_cons, List.sum_cons, ih, map_add, LinearMap.add_apply]
    ring

theorem graded_negSq :
    Graded (-currentSeries G k * currentSeries G k) :=
  graded_mul (graded_neg (graded_currentSeries G k)) (graded_currentSeries G k)

theorem coeff_mul_currentMap_RX (f : WordSeries K ι) (n : ℕ) :
    PowerSeries.coeff n (f * (currentMap G k).RX) =
      ∑ r ∈ Finset.range (n + 1),
        PowerSeries.coeff n (f * (-currentSeries G k * currentSeries G k) ^ r) :=
  coeff_mul_seriesLocalMap_RX _ _ _ _ f n

theorem graded_mul_currentMap_RX {f : WordSeries K ι} (hf : Graded f) :
    Graded (f * (currentMap G k).RX) := by
  intro n w hn
  rw [coeff_mul_currentMap_RX, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun r _ =>
    graded_mul hf (graded_pow (graded_negSq G k) r) n w hn

theorem wc_mul_currentMap_RX (f : WordSeries K ι) (u : List ι) :
    wc (f * (currentMap G k).RX) u =
      ∑ r ∈ Finset.range (u.length + 1),
        wc (f * (-currentSeries G k * currentSeries G k) ^ r) u := by
  unfold wc
  rw [coeff_mul_currentMap_RX, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

/-- **V1.** The resolvent `RX = (1 + J J)⁻¹` of the actual current map is graded. -/
theorem graded_currentMap_RX : Graded (currentMap G k).RX := by
  have h := graded_mul_currentMap_RX G k (graded_one (K := K) (ι := ι))
  rwa [one_mul] at h

/-- **V1.** With `X = Y = J` the two resolvents coincide: `RY = (1 + J J)⁻¹ = RX`. -/
theorem currentMap_RY_eq_RX : (currentMap G k).RY = (currentMap G k).RX := by
  let m := currentMap G k
  have hXY : m.Y * m.X = m.X * m.Y := rfl
  calc
    m.RY = (m.RX * (1 + m.X * m.Y)) * m.RY := by rw [m.RX_mul_one_add_XY, one_mul]
    _ = m.RX * ((1 + m.Y * m.X) * m.RY) := by rw [hXY, mul_assoc]
    _ = m.RX := by rw [m.one_add_YX_mul_RY, mul_one]

theorem graded_currentMap_RY : Graded (currentMap G k).RY := by
  rw [currentMap_RY_eq_RX]
  exact graded_currentMap_RX G k

/-- **V1.** The local-coordinate image `B = J RX` is graded. -/
theorem graded_currentMap_B : Graded (currentMap G k).B :=
  graded_mul_currentMap_RX G k (graded_currentSeries G k)

/-- **V1.** The source derivative of the current series is graded. -/
theorem graded_derivCurrent :
    Graded ((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k)) := by
  intro n w hn
  rw [coeff_word_seriesDeriv, graded_currentSeries G k n w hn, mul_zero]

theorem wc_derivCurrent (u : List ι) :
    wc ((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k)) u =
      ChiralAction.tBlock G P (u.map k) * curr G (u.map k) := by
  unfold wc
  rw [coeff_word_seriesDeriv, wordWeight_ofList_eq_tBlock]
  congr 1
  exact wc_currentSeries G k u

/-- **V1.** The source-current series `K = (D J) RX` is graded. -/
theorem graded_sourceK :
    Graded ((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
      (currentMap G k).RX) :=
  graded_mul_currentMap_RX G k (graded_derivCurrent G k P)

theorem graded_deriv_geometric (r : ℕ) :
    Graded ((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
      (-currentSeries G k * currentSeries G k) ^ r) :=
  graded_mul (graded_derivCurrent G k P) (graded_pow (graded_negSq G k) r)

/-! ## 6. V2: the word coefficient of `(D J) RX` is the finite 089 `Kcoeff` -/

/-- Auxiliary finite sum: splits of `w` into exactly `n` nonempty blocks, the first block carrying its
chiral tag, all blocks carrying their actual Cayley currents (a head-weighted 131 `blockConv`). -/
noncomputable def headConv (n : ℕ) (w : List ι) : K :=
  ((splits w).map fun p => if p.length = n then
    ChiralAction.tBlock G P ((p.headD []).map k) * (p.map fun b => curr G (b.map k)).prod
    else 0).sum

omit [Fintype ι] [DecidableEq ι] in
theorem headConv_one (w : List ι) :
    headConv G k P 1 w = ChiralAction.tBlock G P (w.map k) * curr G (w.map k) := by
  unfold headConv
  rw [sum_splits_length_one w (fun p => ChiralAction.tBlock G P ((p.headD []).map k) *
    (p.map fun b => curr G (b.map k)).prod) (by simp [curr_nil])]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem headConv_add_three (n : ℕ) (w : List ι) :
    headConv G k P (n + 3) w = ((cuts2 w).map fun t => headConv G k P (n + 1) t.1 *
      ((cuts2 t.2).map fun s => curr G (s.1.map k) * curr G (s.2.map k)).sum).sum := by
  set Q : List (List ι) → K := fun p => (p.map fun b => curr G (b.map k)).prod with hQ
  set H : List (List ι) → K := fun p => ChiralAction.tBlock G P ((p.headD []).map k) * Q p
    with hH
  have hHapp : ∀ a b c : List (List ι), a ≠ [] → H (a ++ b ++ c) = H a * Q b * Q c := by
    intro a b c ha
    obtain ⟨x, a', rfl⟩ := List.exists_cons_of_ne_nil ha
    simp only [hH, hQ, List.cons_append, List.headD_cons, List.map_append, List.map_cons,
      List.prod_append, List.prod_cons]
    ring
  have h1 : ∀ p ∈ splits w, (if p.length = n + 3 then H p else 0) =
      ((cuts3 p).map fun t => if t.1.length = n + 1 ∧ t.2.1.length = 1 ∧ t.2.2.length = 1 then
        H (t.1 ++ t.2.1 ++ t.2.2) else 0).sum := by
    intro p _
    rw [sum_cuts3_lengths p (n + 1) 1 1 (fun t => H (t.1 ++ t.2.1 ++ t.2.2))]
    have e : p.take (n + 1) ++ (p.drop (n + 1)).take 1 ++ p.drop (n + 1 + 1) = p := by
      have e' : p.drop (n + 1 + 1) = (p.drop (n + 1)).drop 1 := by rw [List.drop_drop]
      rw [e', List.append_assoc, List.take_append_drop, List.take_append_drop]
    simp only [e]
  have hf : ∀ a b c : List (List ι),
      (if a.length = n + 1 ∧ b.length = 1 ∧ c.length = 1 then H (a ++ b ++ c) else 0) =
        1 * (if a.length = n + 1 then H a else 0) * (if b.length = 1 then Q b else 0) *
          (if c.length = 1 then Q c else 0) := by
    intro a b c
    by_cases ha : a.length = n + 1
    · have ha0 : a ≠ [] := by
        rintro rfl
        simp at ha
      by_cases hb : b.length = 1
      · by_cases hc : c.length = 1
        · rw [iteT ⟨ha, hb, hc⟩, hHapp a b c ha0, iteT ha, iteT hb, iteT hc, one_mul]
        · rw [iteF (fun h => hc h.2.2), iteF hc, mul_zero]
      · rw [iteF (fun h => hb h.2.1), iteF hb, mul_zero, zero_mul]
    · rw [iteF (fun h => ha h.1), iteF ha, mul_zero, zero_mul, zero_mul]
  unfold headConv
  rw [List.map_congr_left h1, sum_splits_cuts3 w _, sum_cuts3_eq_cuts2_cuts2]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [hf]
  rw [sum_triple_mul]
  rw [sum_splits_length_one s.1 Q (by simp [hQ, curr_nil]),
    sum_splits_length_one s.2 Q (by simp [hQ, curr_nil])]
  simp only [hH, hQ, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

/-- The degree-`|w|` word coefficient of `(D J)(−J²)^r` is the signed head-weighted sum over the
decompositions of `w` into `2r+1` nonempty consecutive blocks. -/
theorem wc_deriv_geometric (r : ℕ) (w : List ι) :
    wc ((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
      (-currentSeries G k * currentSeries G k) ^ r) w =
      (-1 : K) ^ r * headConv G k P (2 * r + 1) w := by
  induction r generalizing w with
  | zero =>
    rw [pow_zero, mul_one, wc_derivCurrent, headConv_one]
    simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, wc_mul (graded_deriv_geometric G k P r) (graded_negSq G k)]
    have e : 2 * (r + 1) + 1 = 2 * r + 3 := by ring
    rw [e, headConv_add_three, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [ih, wc_mul (graded_neg (graded_currentSeries G k)) (graded_currentSeries G k)]
    have hs : ((cuts2 t.2).map fun s => wc (-currentSeries G k) s.1 *
        wc (currentSeries G k) s.2).sum =
        -((cuts2 t.2).map fun s => curr G (s.1.map k) * curr G (s.2.map k)).sum := by
      rw [← sum_map_neg_aux]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      rw [wc_neg, wc_currentSeries, wc_currentSeries]
      ring
    rw [hs, pow_succ]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- One summand of `Kcoeff` on a relabelled split. -/
theorem KwordTerm_map (p : List (List ι)) :
    CyclicK4Direct.KwordTerm G P (p.map (List.map k)) =
      (-1 : K) ^ ((p.length - 1) / 2) *
        (ChiralAction.tBlock G P ((p.headD []).map k) *
          (p.map fun b => curr G (b.map k)).prod) := by
  cases p with
  | nil => simp [CyclicK4Direct.KwordTerm, CyclicK4Rooted.currentProd]
  | cons b p =>
    simp only [CyclicK4Direct.KwordTerm, CyclicK4Rooted.currentProd, List.map_cons,
      List.length_cons, List.length_map, List.headD_cons, List.map_map, Function.comp_def, List.prod_cons]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- The 089 finite coefficient on a relabelled word, with the all-blocks-odd filter removed
(an even block carries `curr = 0`). -/
theorem Kcoeff_map_eq (u : List ι) :
    CyclicK4Direct.Kcoeff G P (u.map k) = ((splits u).map fun p =>
      if p.length % 2 = 1 then (-1 : K) ^ ((p.length - 1) / 2) *
        (ChiralAction.tBlock G P ((p.headD []).map k) *
          (p.map fun b => curr G (b.map k)).prod) else 0).sum := by
  unfold CyclicK4Direct.Kcoeff
  rw [splits_map, List.filter_map, List.map_map, sum_filter_eq_sum_ite]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, List.length_map, List.all_map, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  rw [KwordTerm_map]
  by_cases ho : p.length % 2 = 1
  · rw [iteT ho]
    by_cases hall : ∀ b ∈ p, b.length % 2 = 1
    · rw [iteT ⟨ho, by simpa using hall⟩]
    · rw [iteF (fun h => hall (by simpa using h.2))]
      push Not at hall
      obtain ⟨b, hb, hbe⟩ := hall
      have h0 : curr G (b.map k) = 0 := curr_of_even G (by simp only [List.length_map]; omega)
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨b, hb, h0⟩), mul_zero, mul_zero]
  · rw [iteF ho, iteF (fun h => ho h.1)]

/-- **V2 (`wc_sourceK`).** The word coefficient of the actual source-current series
`(D J)(1 + J J)⁻¹` is the finite 089 coefficient `Kcoeff G P` of the relabelled word. -/
theorem wc_sourceK (u : List ι) :
    wc ((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
      (currentMap G k).RX) u = CyclicK4Direct.Kcoeff G P (u.map k) := by
  rw [wc_mul_currentMap_RX]
  simp only [wc_deriv_geometric]
  unfold headConv
  rw [Kcoeff_map_eq]
  simp only [← List.sum_map_mul_left]
  rw [finset_sum_list_sum]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hpl := length_le_of_mem_splits hp
  by_cases ho : p.length % 2 = 1
  · rw [iteT ho, Finset.sum_eq_single ((p.length - 1) / 2)]
    · rw [iteT (by omega)]
    · intro r _ hr
      rw [iteF (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [iteF ho]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [iteF (by omega), mul_zero]

theorem wc_sourceK_nil :
    wc ((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
      (currentMap G k).RX) [] = 0 := by
  rw [wc_sourceK]
  simp [CyclicK4Direct.Kcoeff, splits_nil]

/-! ## 7. V3: the 1/48 chiral dictionary -/

/-- The word coefficient of `((D J) RX)^r` is the `r`-fold nonempty Cauchy coefficient of `Kcoeff`. -/
theorem wc_sourceK_pow (r : ℕ) (u : List ι) :
    wc (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
      (currentMap G k).RX) ^ r) u =
      CyclicGradient103.cauchyCoeff r (CyclicK4Direct.Kcoeff G P) (u.map k) := by
  rw [wc_pow_eq_cauchyCoeff (graded_sourceK G k P) (wc_sourceK_nil G k P), cauchyCoeff_map]
  congr 1
  funext v
  exact wc_sourceK G k P v

/-- The rotation sum of the quartic word coefficients is the 094 unflattened cyclic quartic. -/
theorem rotation_sum_eq_cyclicUnflattenedK4 (w : List ι) :
    ((List.range w.length).map fun j =>
      wc (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
        (currentMap G k).RX) ^ 4) (w.rotate j)).sum =
      CyclicCauchyData094.cyclicUnflattenedK4 G P (w.map k) := by
  rw [CyclicGradientAction103.cyclicUnflattenedK4_eq_cyclicCoeff]
  unfold CyclicGradient103.cyclicCoeff
  rw [List.length_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [wc_sourceK_pow, List.map_rotate]

/-- **V3 (`chiral_operator_eq_treeSum`).** The `1/48`-normalised quartic source operator on the
actual current series, summed over all positional rotations, is the literal chiral one-source tree
sum `eq:alln-action` (`ChiralAction.treeSum`). -/
theorem chiral_operator_eq_treeSum [CharZero K] (w : List ι) :
    (1 / 48 : K) * ((List.range w.length).map fun j =>
      wc (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
        (currentMap G k).RX) ^ 4) (w.rotate j)).sum = ChiralAction.treeSum G P (w.map k) := by
  rw [rotation_sum_eq_cyclicUnflattenedK4,
    CyclicCauchyActual094.cyclicUnflattenedK4_eq_48_treeSum, ← mul_assoc, one_div,
    inv_mul_cancel₀ (by norm_num : (48 : K) ≠ 0), one_mul]

/-- **V3 on a momentum word.** Every momentum word `ws` (repeated momenta allowed) is realised with the
positions `Fin ws.length` and `k = ws.get`; the dictionary then reads off `treeSum G P ws` itself. -/
theorem chiral_operator_eq_treeSum_word [CharZero K] (ws : List V) :
    (1 / 48 : K) * ((List.range ws.length).map fun j =>
      wc (((seriesDeriv (fun i => 2 * G (ws.get i) P)).apply (currentSeries G ws.get) *
        (currentMap G ws.get).RX) ^ 4) ((List.finRange ws.length).rotate j)).sum =
      ChiralAction.treeSum G P ws := by
  have h := chiral_operator_eq_treeSum G ws.get P (List.finRange ws.length)
  rwa [List.length_finRange, List.map_get_finRange] at h

/-! ## 8. V4: the block form `(U + V)^2` -/

/-- **V4.** `U + V = ((D J) RX)^2` on the actual current map (119 `current_pair_eq_UV` and `RY = RX`). -/
theorem current_pair_eq_sourceK_sq :
    QTDSBlockTrace119.U (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P)) +
      QTDSBlockTrace119.V (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P)) =
      ((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
        (currentMap G k).RX) ^ 2 := by
  rw [← QTDSBlockTrace119.current_pair_eq_UV, currentMap_RY_eq_RX, pow_two]
  rfl

/-- **V4.** `(U + V)^2 = ((D J) RX)^4` as formal word series. -/
theorem UV_sq_eq_sourceK_pow_four :
    (QTDSBlockTrace119.U (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P)) +
      QTDSBlockTrace119.V (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P))) ^ 2 =
      ((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
        (currentMap G k).RX) ^ 4 := by
  rw [current_pair_eq_sourceK_sq, ← pow_mul]

/-- **V4 (rotation-sum form).** Termwise equal, hence equal after summing over all rotations. -/
theorem UV_rotation_sum_eq (w : List ι) :
    ((List.range w.length).map fun j =>
      wc ((QTDSBlockTrace119.U (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P)) +
        QTDSBlockTrace119.V (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P))) ^ 2)
          (w.rotate j)).sum =
      ((List.range w.length).map fun j =>
        wc (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
          (currentMap G k).RX) ^ 4) (w.rotate j)).sum := by
  rw [UV_sq_eq_sourceK_pow_four]

/-- **V4 + V3.** The block form, `1/48` and all rotations, is the chiral tree sum. -/
theorem block_operator_eq_treeSum [CharZero K] (w : List ι) :
    (1 / 48 : K) * ((List.range w.length).map fun j =>
      wc ((QTDSBlockTrace119.U (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P)) +
        QTDSBlockTrace119.V (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P))) ^ 2)
          (w.rotate j)).sum = ChiralAction.treeSum G P (w.map k) := by
  rw [UV_rotation_sum_eq, chiral_operator_eq_treeSum]

end

end YMEYM.QTDSChiralDictionary236
