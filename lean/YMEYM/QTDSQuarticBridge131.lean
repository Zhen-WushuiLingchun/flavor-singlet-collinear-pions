import YMEYM.QTDSQuarticRecursion131
import YMEYM.QTDSCurrentMap129

/-!
# Component 131, B0: the accepted 129 coefficient is the literal finite `negCurrent`

`QTDSCurrentMap129.mappedCurrent G k w` is the word coefficient, at degree `|w|`, of the local
coordinate image `B_C = C (1 + C²)⁻¹` of the actual Cayley current series `C` (component 129).
Here it is identified with the literal finite formula `negCurrent G (w.map k)` of the second
line of paper `eq:qtds-current-dictionary` (defined in `QTDSQuarticRecursion131`), by
iterating the ordered word convolution of the Cauchy product:
the degree-`|w|` word coefficient of `C (−C²)^r` is `(−1)^r Σ_{w = w₁⋯w_{2r+1}} Π J_C(w_j)`.

No hypothesis on `G`, `k` or `w`: the identity is purely algebraic. Positions `ι` are kept
distinct even when `k` repeats momenta.
-/

set_option autoImplicit false

namespace YMEYM.QTDSQuarticBridge131

open YMEYM.CayleyTrees YMEYM.QTDSQuarticRecursion131 YMEYM.QTDSWordDerivation121

/-! ## 1. Cut combinatorics -/

section

variable {α β : Type*}

theorem sum_cuts3_eq_cuts2_cuts2 [AddCommMonoid β] (l : List α)
    (F : List α × List α × List α → β) :
    ((cuts3 l).map F).sum =
      ((cuts2 l).map fun t => ((cuts2 t.2).map fun s => F (t.1, s.1, s.2)).sum).sum := by
  induction l generalizing F with
  | nil => simp [cuts3, cuts2]
  | cons x l ih =>
    simp only [sum_cuts3_cons, sum_cuts2_cons, ih, add_assoc]

theorem sum_cuts3_lengths [AddCommMonoid β] (p : List α) (i j k : ℕ)
    (F : List α × List α × List α → β) :
    ((cuts3 p).map fun t =>
      if t.1.length = i ∧ t.2.1.length = j ∧ t.2.2.length = k then F t else 0).sum =
      if p.length = i + j + k then F (p.take i, (p.drop i).take j, p.drop (i + j)) else 0 := by
  split_ifs with hp
  · have hmem : (p.take i, (p.drop i).take j, p.drop (i + j)) ∈ cuts3 p := by
      rw [mem_cuts3]
      have e : p.drop (i + j) = (p.drop i).drop j := by
        rw [List.drop_drop]
      simp only
      rw [e, List.append_assoc, List.take_append_drop, List.take_append_drop]
    rw [sum_map_eq_single (nodup_cuts3 p) hmem]
    · rw [iteT (by simp only [List.length_take, List.length_drop]; omega)]
    · intro t ht hne
      rw [iteF]
      rintro ⟨h1, h2, h3⟩
      apply hne
      obtain ⟨a, b, c⟩ := t
      simp only at h1 h2 h3
      have ht' := mem_cuts3.mp ht
      simp only at ht'
      subst ht'
      have e1 : (a ++ b ++ c).take i = a := by
        rw [List.append_assoc, List.take_left' h1]
      have e2 : ((a ++ b ++ c).drop i).take j = b := by
        rw [List.append_assoc, List.drop_left' h1, List.take_left' h2]
      have e3 : (a ++ b ++ c).drop (i + j) = c := by
        apply List.drop_left'
        simp only [List.length_append]
        omega
      rw [e1, e2, e3]
  · refine sum_map_eq_zero_of _ fun t ht => iteF ?_
    rintro ⟨h1, h2, h3⟩
    have hl := congrArg List.length (mem_cuts3.mp ht)
    simp only [List.length_append] at hl
    omega

theorem length_le_of_mem_splits {w : List α} {p : List (List α)} (hp : p ∈ splits w) :
    p.length ≤ w.length := by
  obtain ⟨hf, hne⟩ := mem_splits_iff.mp hp
  rw [← hf, List.length_flatten]
  have h := List.length_le_sum_of_one_le (p.map List.length) (fun n hn => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    exact List.length_pos_of_ne_nil (hne c hc))
  simpa using h

theorem cuts2_map {γ : Type*} (f : α → γ) (l : List α) :
    cuts2 (l.map f) = (cuts2 l).map fun t => (t.1.map f, t.2.map f) := by
  induction l with
  | nil => simp [cuts2]
  | cons x l ih => simp [cuts2, ih, Function.comp_def]

theorem cuts3_map {γ : Type*} (f : α → γ) (l : List α) :
    cuts3 (l.map f) = (cuts3 l).map fun t => (t.1.map f, t.2.1.map f, t.2.2.map f) := by
  induction l with
  | nil => simp [cuts3]
  | cons x l ih => simp [cuts3, ih, cuts2_map, Function.comp_def]

theorem triples_map {γ : Type*} (f : α → γ) (l : List α) :
    triples (l.map f) = (triples l).map fun t => (t.1.map f, t.2.1.map f, t.2.2.map f) := by
  rw [triples, triples, cuts3_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro t _
  simp

theorem finset_sum_list_sum {γ δ R : Type*} [AddCommMonoid R] (s : Finset γ) (l : List δ)
    (F : γ → δ → R) :
    ∑ p ∈ s, (l.map (F p)).sum = (l.map fun t => ∑ p ∈ s, F p t).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

end

/-! ## 2. Ordered word coefficients of graded word series -/

section

variable {K ι : Type*} [Field K]

/-- Ordered coefficient of a product of finite word polynomials at a word, as a sum over the
positional cuts of the word. -/
theorem poly_coeff_mul_ofList (x y : WordPoly K ι) (w : List ι) :
    (x * y).coeff (FreeMonoid.ofList w) =
      ((cuts2 w).map fun t =>
        x.coeff (FreeMonoid.ofList t.1) * y.coeff (FreeMonoid.ofList t.2)).sum := by
  classical
  have hnd : ((cuts2 w).map fun t => (FreeMonoid.ofList t.1, FreeMonoid.ofList t.2)).Nodup := by
    refine (nodup_cuts2 w).map ?_
    intro s t h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (FreeMonoid.ofList.injective h.1) (FreeMonoid.ofList.injective h.2)
  rw [MonoidAlgebra.coeff_mul_antidiag x y (FreeMonoid.ofList w)
    ((cuts2 w).map fun t => (FreeMonoid.ofList t.1, FreeMonoid.ofList t.2)).toFinset]
  · rw [List.sum_toFinset _ hnd, List.map_map]
    rfl
  · intro p
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [mem_cuts2] at ht
      simp only
      rw [← FreeMonoid.ofList_append, ht]
    · intro h
      refine ⟨(FreeMonoid.toList p.1, FreeMonoid.toList p.2), ?_, rfl⟩
      rw [mem_cuts2]
      simp only
      rw [← FreeMonoid.toList_mul, h, FreeMonoid.toList_ofList]

theorem coeff_mul_ofList (f g : WordSeries K ι) (n : ℕ) (w : List ι) :
    (PowerSeries.coeff n (f * g)).coeff (FreeMonoid.ofList w) =
      ∑ p ∈ Finset.antidiagonal n, ((cuts2 w).map fun t =>
        (PowerSeries.coeff p.1 f).coeff (FreeMonoid.ofList t.1) *
          (PowerSeries.coeff p.2 g).coeff (FreeMonoid.ofList t.2)).sum := by
  rw [PowerSeries.coeff_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact poly_coeff_mul_ofList _ _ w

/-- A word series whose degree-`n` part is supported on words of length `n`. -/
def Graded (f : WordSeries K ι) : Prop :=
  ∀ (n : ℕ) (w : List ι), w.length ≠ n →
    (PowerSeries.coeff n f).coeff (FreeMonoid.ofList w) = 0

/-- The word coefficient at the degree equal to the word length. -/
noncomputable def wc (f : WordSeries K ι) (w : List ι) : K :=
  (PowerSeries.coeff w.length f).coeff (FreeMonoid.ofList w)

theorem coeff_mul_graded {f g : WordSeries K ι} (hf : Graded f) (hg : Graded g) (n : ℕ)
    (w : List ι) :
    (PowerSeries.coeff n (f * g)).coeff (FreeMonoid.ofList w) =
      if w.length = n then ((cuts2 w).map fun t => wc f t.1 * wc g t.2).sum else 0 := by
  rw [coeff_mul_ofList, finset_sum_list_sum]
  split_ifs with hn
  · congr 1
    refine List.map_congr_left fun t ht => ?_
    have hl : t.1.length + t.2.length = n := by
      rw [← hn, ← List.length_append, mem_cuts2.mp ht]
    rw [Finset.sum_eq_single (t.1.length, t.2.length)]
    · rfl
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : t.1.length = p.1
      · have h2 : t.2.length ≠ p.2 := by
          intro h2
          exact hne (Prod.ext h1.symm h2.symm)
        rw [hg p.2 t.2 h2, mul_zero]
      · rw [hf p.1 t.1 h1, zero_mul]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr hl) h
  · refine sum_map_eq_zero_of _ fun t ht => ?_
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have hl : t.1.length + t.2.length = w.length := by
      rw [← List.length_append, mem_cuts2.mp ht]
    by_cases h1 : t.1.length = p.1
    · have h2 : t.2.length ≠ p.2 := by omega
      rw [hg p.2 t.2 h2, mul_zero]
    · rw [hf p.1 t.1 h1, zero_mul]

theorem graded_mul {f g : WordSeries K ι} (hf : Graded f) (hg : Graded g) : Graded (f * g) :=
  fun n w hn => by rw [coeff_mul_graded hf hg, iteF hn]

theorem wc_mul {f g : WordSeries K ι} (hf : Graded f) (hg : Graded g) (w : List ι) :
    wc (f * g) w = ((cuts2 w).map fun t => wc f t.1 * wc g t.2).sum := by
  unfold wc
  rw [coeff_mul_graded hf hg, iteT rfl]
  rfl

theorem graded_neg {f : WordSeries K ι} (hf : Graded f) : Graded (-f) := fun n w hn => by
  rw [map_neg, MonoidAlgebra.coeff_neg, Finsupp.neg_apply, hf n w hn, neg_zero]

theorem wc_neg (f : WordSeries K ι) (w : List ι) : wc (-f) w = -wc f w := by
  unfold wc
  rw [map_neg, MonoidAlgebra.coeff_neg, Finsupp.neg_apply]

end

/-! ## 3. The geometric coefficients of the actual current series -/

section

variable {K ι V : Type*} [Field K] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V)

theorem graded_currentSeries : Graded (QTDSCurrentMap129.currentSeries G k) := fun n w hn => by
  rw [QTDSCurrentMap129.coeff_currentSeries, iteF hn]

theorem wc_currentSeries (w : List ι) :
    wc (QTDSCurrentMap129.currentSeries G k) w = curr G (w.map k) := by
  unfold wc
  rw [QTDSCurrentMap129.coeff_currentSeries, iteT rfl]

/-- Sum over the splits of a position word into exactly `m` nonempty blocks of the product of
the actual Cayley currents of the blocks. -/
noncomputable def blockConv (m : ℕ) (w : List ι) : K :=
  ((splits w).map fun p => if p.length = m then (p.map fun b => curr G (b.map k)).prod else 0).sum

omit [Fintype ι] [DecidableEq ι] in
theorem blockConv_one (w : List ι) : blockConv G k 1 w = curr G (w.map k) := by
  unfold blockConv
  rw [sum_splits_length_one w (fun p => (p.map fun b => curr G (b.map k)).prod)
    (by simp [curr_nil])]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem blockConv_add_two (m : ℕ) (w : List ι) :
    blockConv G k (m + 2) w = ((cuts2 w).map fun t => blockConv G k m t.1 *
      ((cuts2 t.2).map fun s => curr G (s.1.map k) * curr G (s.2.map k)).sum).sum := by
  set P : List (List ι) → K := fun p => (p.map fun b => curr G (b.map k)).prod with hP
  have hPapp : ∀ a b c : List (List ι), P (a ++ b ++ c) = P a * P b * P c := by
    intro a b c
    simp only [hP, List.map_append, List.prod_append]
  have h1 : ∀ p ∈ splits w, (if p.length = m + 2 then P p else 0) =
      ((cuts3 p).map fun t => if t.1.length = m ∧ t.2.1.length = 1 ∧ t.2.2.length = 1 then
        P (t.1 ++ t.2.1 ++ t.2.2) else 0).sum := by
    intro p _
    rw [sum_cuts3_lengths p m 1 1 (fun t => P (t.1 ++ t.2.1 ++ t.2.2))]
    have e : p.take m ++ (p.drop m).take 1 ++ p.drop (m + 1) = p := by
      have e' : p.drop (m + 1) = (p.drop m).drop 1 := by rw [List.drop_drop]
      rw [e', List.append_assoc, List.take_append_drop, List.take_append_drop]
    simp only [e]
  have hf : ∀ a b c : List (List ι),
      (if a.length = m ∧ b.length = 1 ∧ c.length = 1 then P (a ++ b ++ c) else 0) =
        1 * (if a.length = m then P a else 0) * (if b.length = 1 then P b else 0) *
          (if c.length = 1 then P c else 0) := by
    intro a b c
    rw [hPapp]
    by_cases ha : a.length = m <;> by_cases hb : b.length = 1 <;> by_cases hc : c.length = 1 <;>
      simp [ha, hb, hc]
  unfold blockConv
  rw [List.map_congr_left h1, sum_splits_cuts3 w _, sum_cuts3_eq_cuts2_cuts2]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [hf]
  rw [sum_triple_mul]
  rw [sum_splits_length_one s.1 P (by simp [hP, curr_nil]),
    sum_splits_length_one s.2 P (by simp [hP, curr_nil])]
  simp only [hP, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

theorem graded_geometric (r : ℕ) :
    Graded (QTDSCurrentMap129.currentSeries G k *
      (-QTDSCurrentMap129.currentSeries G k * QTDSCurrentMap129.currentSeries G k) ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero, mul_one]
    exact graded_currentSeries G k
  | succ r ih =>
    rw [pow_succ, ← mul_assoc]
    exact graded_mul ih (graded_mul (graded_neg (graded_currentSeries G k))
      (graded_currentSeries G k))

/-- **The degree-`|w|` word coefficient of `C (−C²)^r`** is the signed sum over the
decompositions of `w` into `2r+1` nonempty consecutive blocks. -/
theorem wc_geometric (r : ℕ) (w : List ι) :
    wc (QTDSCurrentMap129.currentSeries G k *
      (-QTDSCurrentMap129.currentSeries G k * QTDSCurrentMap129.currentSeries G k) ^ r) w =
      (-1 : K) ^ r * blockConv G k (2 * r + 1) w := by
  induction r generalizing w with
  | zero =>
    rw [pow_zero, mul_one, wc_currentSeries, blockConv_one]
    simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, wc_mul (graded_geometric G k r)
      (graded_mul (graded_neg (graded_currentSeries G k)) (graded_currentSeries G k))]
    have e : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by ring
    rw [e, blockConv_add_two, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [ih, wc_mul (graded_neg (graded_currentSeries G k)) (graded_currentSeries G k)]
    have hs : ((cuts2 t.2).map fun s => wc (-QTDSCurrentMap129.currentSeries G k) s.1 *
        wc (QTDSCurrentMap129.currentSeries G k) s.2).sum =
        -((cuts2 t.2).map fun s => curr G (s.1.map k) * curr G (s.2.map k)).sum := by
      rw [← sum_map_neg_aux]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      rw [wc_neg, wc_currentSeries, wc_currentSeries]
      ring
    rw [hs, pow_succ]
    ring

/-- **B0: the accepted 129 coefficient equals the literal finite negative-polarity current.** -/
theorem mappedCurrent_eq_negCurrent (w : List ι) :
    QTDSCurrentMap129.mappedCurrent G k w = negCurrent G (w.map k) := by
  rw [QTDSCurrentMap129.mappedCurrent_geometric]
  change ∑ r ∈ Finset.range (w.length + 1), wc (QTDSCurrentMap129.currentSeries G k *
      (-QTDSCurrentMap129.currentSeries G k * QTDSCurrentMap129.currentSeries G k) ^ r) w = _
  simp only [wc_geometric]
  unfold blockConv
  have hneg : negCurrent G (w.map k) = ((splits w).map fun p => if p.length % 2 = 1 then
      (-1 : K) ^ ((p.length - 1) / 2) * (p.map fun b => curr G (b.map k)).prod else 0).sum := by
    unfold negCurrent
    rw [splits_map, sum_filter_eq_sum_ite, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp [List.map_map, Function.comp_def]
  rw [hneg]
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

/-- The `(+,-,+)` branch recursion (B1) in position-word form, with the accepted 129 mapped
current in the middle slot. Hypotheses are those of B1 for the momentum word `w.map k`. -/
theorem mappedCurrent_quartic_plus (w : List ι) (hsymm : ∀ x y : V, G x y = G y x)
    (hmass : ∀ v ∈ w.map k, G v v = 0)
    (hprop : ∀ u : List V, u <:+: w.map k → 3 ≤ u.length → u.length % 2 = 1 → prop G u ≠ 0) :
    prop G (w.map k) * curr G (w.map k) =
      2 * ((triples w).map fun t => G (total (t.1.map k)) (total (t.2.2.map k)) *
        curr G (t.1.map k) * QTDSCurrentMap129.mappedCurrent G k t.2.1 *
          curr G (t.2.2.map k)).sum := by
  rw [quartic_plus_general G (w.map k) hsymm hmass hprop, triples_map, List.map_map]
  congr 2
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, mappedCurrent_eq_negCurrent]

/-- The `(-,+,-)` branch recursion (B2) in position-word form, for the accepted 129 mapped
current. Hypotheses are those of B2 for the momentum word `w.map k`. -/
theorem mappedCurrent_quartic_minus (w : List ι) (hsymm : ∀ x y : V, G x y = G y x)
    (hmass : ∀ v ∈ w.map k, G v v = 0)
    (hprop : ∀ u : List V, u <:+: w.map k → 3 ≤ u.length → u.length % 2 = 1 → prop G u ≠ 0) :
    prop G (w.map k) * QTDSCurrentMap129.mappedCurrent G k w =
      -2 * ((triples w).map fun t => G (total (t.2.1.map k)) (total (w.map k)) *
        QTDSCurrentMap129.mappedCurrent G k t.1 * curr G (t.2.1.map k) *
          QTDSCurrentMap129.mappedCurrent G k t.2.2).sum := by
  rw [mappedCurrent_eq_negCurrent, quartic_minus_general G (w.map k) hsymm hmass hprop,
    triples_map, List.map_map]
  congr 2
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, mappedCurrent_eq_negCurrent]

end

end YMEYM.QTDSQuarticBridge131
