import YMEYM.CayleyPoleFactorization

/-!
# The interior-block current cut

For a word `b = A ++ I ++ C` (`A`, `C` arbitrary, possibly empty; `|I| ≥ 3` odd, `|b|` odd) with
the interior channel `I` cut (`s_I = X·U`, `U(0) ≠ 0`) and every *other* proper odd positional
interval of `b` regular at the endpoint (`CutGood G b |A| |I|`), and the root norm of `b`
regular whenever `b ≠ I` (`hprop`),

  `curr_cut : Specializes (s_I · J(A ++ I ++ C)) (−numer(I)(0) · J(A ++ [Σ I] ++ C)(0))`

— the actual Cayley current of `b` has a simple pole at `s_I = 0` whose coefficient is the lower
amputated numerator of `I` (root `−Σ I` amputated) times the actual current of `b` with `I`
contracted in place to the single pion `Σ I`. This is the block-level statement used inside the
source tree sum. The three cases `A = C = []`, `A = []`, `A ≠ []` reduce to
`CayleyPoleFactorization.prop_mul_curr_I`, `cut_specializes`, `cut_specializes_interval`; the last
needs the translation `posGood_rotated_of_cutGood` from positional regularity of `b` to positional
regularity of the rotated word (an interval of the rotated word either lies in `I ++ C`, or in
`A.dropLast`, or contains the root momentum, in which case its momentum is minus that of the
complementary positional interval of `b`).
-/

set_option autoImplicit false

namespace YMEYM.CayleyCurrentCut

open CayleyTrees ChiralSoftRegular CayleySoftRegular CayleyMarkedCut CayleyPoleFactorization

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Positional regularity of `b` away from one marked interval** (position `i`, length `m`). -/
def CutGood (G : Matrix ι ι K) (b : List (ι → PowerSeries K)) (i m : ℕ) : Prop :=
  ∀ (j : ℕ) (c : List (ι → PowerSeries K)), occurs b j c → 3 ≤ c.length →
    c.length % 2 = 1 → c.length + 2 ≤ b.length → (j ≠ i ∨ c.length ≠ m) → Good G c

/-! ### A. Interval arithmetic of the rotated word -/

section Lists

variable {α : Type*}

theorem occurs_length_le {w b : List α} {j : ℕ} (h : occurs w j b) (hb : 0 < b.length) :
    j + b.length ≤ w.length := by
  have := congrArg List.length h
  simp only [List.length_take, List.length_drop] at this
  omega

theorem occurs_append_left' {w S b : List α} {j : ℕ} (h : occurs (w ++ S) j b)
    (hj : j + b.length ≤ w.length) : occurs w j b := by
  rw [occurs] at h ⊢
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)] at h
  exact h

theorem occurs_append_right' {w S b : List α} {j : ℕ} (h : occurs (w ++ S) j b)
    (hj : w.length ≤ j) : occurs S (j - w.length) b := by
  rw [occurs] at h ⊢
  rw [List.drop_append, List.drop_eq_nil_of_le hj, List.nil_append] at h
  exact h

/-- An interval of `w ++ [r] ++ D` lies in `w`, or in `D`, or straddles `r`. -/
theorem occurs_trichotomy (w D : List α) (r : α) {j : ℕ} {c : List α}
    (h : occurs (w ++ [r] ++ D) j c) :
    (j + c.length ≤ w.length ∧ occurs w j c) ∨
    (w.length + 1 ≤ j ∧ occurs D (j - w.length - 1) c) ∨
    (j ≤ w.length ∧ w.length < j + c.length ∧
      c = w.drop j ++ [r] ++ D.take (j + c.length - w.length - 1)) := by
  rcases Nat.lt_or_ge w.length (j + c.length) with h1 | h1
  · rcases Nat.lt_or_ge w.length j with h2 | h2
    · right; left
      refine ⟨by omega, ?_⟩
      have := occurs_append_right' h (by simp; omega)
      simpa [Nat.sub_sub] using this
    · right; right
      refine ⟨h2, h1, ?_⟩
      rw [occurs] at h
      have hdrop : (w ++ [r] ++ D).drop j = w.drop j ++ ([r] ++ D) := by
        rw [List.append_assoc, List.drop_append_of_le_length h2]
      rw [hdrop] at h
      have hl1 : (w.drop j).length ≤ c.length := by simp; omega
      rw [List.take_append, List.take_of_length_le hl1] at h
      have hm : c.length - (w.drop j).length = (j + c.length - w.length - 1) + 1 := by
        simp only [List.length_drop]; omega
      rw [hm, List.singleton_append, List.take_succ_cons] at h
      rw [List.append_assoc, List.singleton_append]
      exact h
  · left
    exact ⟨h1, occurs_append_left' (by simpa [List.append_assoc] using h) h1⟩

theorem occurs_append_of_occurs_right {A w c : List α} {j : ℕ} (h : occurs w j c) :
    occurs (A ++ w) (A.length + j) c := by
  rw [occurs] at h ⊢
  rw [← List.drop_drop, List.drop_left]
  exact h

theorem occurs_take_drop (A w : List α) {k : ℕ} (hk : k ≤ A.length) (j : ℕ) (hj : j ≤ w.length) :
    occurs (A ++ w) k (A.drop k ++ w.take j) := by
  rw [occurs, List.drop_append_of_le_length hk, List.take_append]
  have h1 : (A.drop k ++ w.take j).length = (A.drop k).length + j := by
    simp [List.length_take, min_eq_left hj]
  rw [h1, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

end Lists

/-! ### B. From positional regularity of `b` to positional regularity of the rotated word -/

section Translate

variable (G : Matrix ι ι K)

theorem good_neg (c c' : List (ι → PowerSeries K)) (h : c.sum = -c'.sum) (hg : Good G c') :
    Good G c := by
  unfold Good at hg ⊢
  rw [zero_sum, h, atZero_neg]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  rw [← zero_sum]
  exact hg

/-- **Translation lemma**: positional regularity of `b = a :: L₁ ++ I ++ C` away from `I` gives
positional regularity of the rotated word `I ++ C ++ [−Σ b] ++ (a :: L₁).dropLast` away from its
prefix `I`. -/
theorem posGood_rotated_of_cutGood (a : ι → PowerSeries K) (L₁ I C : List (ι → PowerSeries K))
    (hb : (a :: L₁ ++ I ++ C).length % 2 = 1)
    (hgood : CutGood G (a :: L₁ ++ I ++ C) (L₁.length + 1) I.length) :
    PosGood G I (rotated a L₁ I C) := by
  intro j c hocc h3 hodd hlen hj
  -- the rotated word is `w ++ [r] ++ D` with `w = I ++ C`, `D = A.dropLast`
  set A := a :: L₁ with hA
  set w := I ++ C with hw
  set r := -(a :: L₁ ++ I ++ C).sum with hr
  set D := A.dropLast with hD
  have hAlen : A.length = L₁.length + 1 := by simp [hA]
  have hDlen : D.length = L₁.length := by simp [hD, hA]
  have hwlen : w.length = I.length + C.length := by simp [hw]
  have hc0 : 0 < c.length := by omega
  have hbA : a :: L₁ ++ I ++ C = A ++ w := by simp [hA, hw]
  have hrot : I ++ rotated a L₁ I C = w ++ [r] ++ D := by
    simp only [rotated, hw, hr, hD, hA, List.append_assoc]
  rw [hrot] at hocc hlen
  have hblen : (A ++ w).length % 2 = 1 := by rw [← hbA]; exact hb
  simp only [List.length_append, List.length_singleton] at hlen hblen
  rw [hDlen] at hlen
  rw [hAlen] at hblen
  have hjc : j + c.length ≤ w.length + 1 + L₁.length := by
    have := occurs_length_le hocc hc0
    simp only [List.length_append, List.length_singleton, hDlen] at this
    omega
  rcases occurs_trichotomy w D r hocc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3'⟩
  · -- inside `I ++ C`
    have hocc' : occurs (A ++ w) (A.length + j) c := occurs_append_of_occurs_right h2
    rw [← hbA] at hocc'
    refine hgood _ c hocc' h3 hodd ?_ ?_
    · rw [hbA]; simp only [List.length_append]; omega
    · rcases hj with hj | hj
      · left; omega
      · right; exact hj
  · -- inside `A.dropLast`
    have hl := occurs_length_le h2 hc0
    rw [hDlen] at hl
    have hocc' : occurs A (j - w.length - 1) c := by
      rw [hD, List.dropLast_eq_take] at h2
      rw [occurs] at h2 ⊢
      rw [List.drop_take, List.take_take, min_eq_left (by omega)] at h2
      exact h2
    have hocc'' : occurs (A ++ w) (j - w.length - 1) c := occurs_append_left w hocc'
    rw [← hbA] at hocc''
    refine hgood _ c hocc'' h3 hodd ?_ (Or.inl ?_)
    · rw [hbA]; simp only [List.length_append]; omega
    · omega
  · -- straddling the root momentum: the momentum is minus that of the complementary interval
    set k := j + c.length - w.length - 1 with hk
    have hkA : k + 1 ≤ A.length := by omega
    have hDk : D.take k = A.take k := by
      rw [hD, List.dropLast_eq_take, List.take_take, min_eq_left (by omega)]
    set c' := A.drop k ++ w.take j with hc'
    have hocc' : occurs (A ++ w) k c' := occurs_take_drop A w (by omega) j h1
    rw [← hbA] at hocc'
    have hc'len : c'.length = A.length - k + j := by
      simp [hc', List.length_append, List.length_drop, List.length_take, min_eq_left h1]
    have hsum : c.sum = -c'.sum := by
      rw [h3', hc', hDk]
      simp only [List.sum_append, List.sum_singleton, hr, hbA, List.sum_append]
      have h1' := CayleyReroot.sum_take_add_sum_drop A k
      have h2' := CayleyReroot.sum_take_add_sum_drop w j
      rw [← h1', ← h2']
      abel
    refine good_neg G c c' hsum (hgood k c' hocc' ?_ ?_ ?_ (Or.inl ?_))
    · omega
    · omega
    · rw [hbA]; simp only [List.length_append]; omega
    · omega

end Translate

/-! ### C. The interior-block current cut -/

section Main

variable (G : Matrix ι ι K)

theorem good_iff_prop (b : List (ι → PowerSeries K)) :
    Good G b ↔ prop (Matrix.toBilin' G) (b.map atZero) ≠ 0 := Iff.rfl

/-- The endpoint propagators of `A ++ I ++ C` and of `A ++ [Σ I] ++ C` agree. -/
theorem prop_contracted (A I C : List (ι → PowerSeries K)) :
    prop (Matrix.toBilin' G) ((A ++ [I.sum] ++ C).map atZero) =
      prop (Matrix.toBilin' G) ((A ++ I ++ C).map atZero) := by
  simp only [prop, total, zero_sum, List.sum_append, List.sum_singleton]

theorem cutGood_intervalGood (I : List (ι → PowerSeries K)) (hgood : CutGood G I 0 I.length) :
    IntervalGood G I (I.length - 2) := by
  intro c hc h3 hcl hodd
  obtain ⟨j, hocc⟩ := occurs_of_infix hc
  exact hgood j c hocc h3 (Nat.odd_iff.mp hodd) (by omega) (Or.inr (by omega))

theorem cutGood_posGood (I C : List (ι → PowerSeries K)) (hgood : CutGood G (I ++ C) 0 I.length) :
    PosGood G I C := by
  intro j c hocc h3 hodd hlen hj
  refine hgood j c hocc h3 hodd hlen ?_
  rcases hj with hj | hj
  · left; omega
  · right; exact hj

/-- Dividing a numerator cut by a regular root propagator. -/
theorem specializes_div_prop (b b' : List (ι → PowerSeries K)) (x : LaurentSeries K) (y : K)
    (hx : Specializes (x * numer (metric G) (b.map lift)) y)
    (hb : b.length ≠ 1)
    (hprop : prop (Matrix.toBilin' G) (b.map atZero) ≠ 0)
    (hpp : prop (Matrix.toBilin' G) (b'.map atZero) = prop (Matrix.toBilin' G) (b.map atZero)) :
    Specializes (x * curr (metric G) (b.map lift))
      (-y / prop (Matrix.toBilin' G) (b.map atZero)) ∧
    -y / prop (Matrix.toBilin' G) (b.map atZero) =
      -(-y / prop (Matrix.toBilin' G) (b'.map atZero)) * -1 := by
  constructor
  · rw [curr_of_length_ne_one _ (by simpa using hb)]
    have : x * (-numer (metric G) (b.map lift) / prop (metric G) (b.map lift)) =
        -(x * numer (metric G) (b.map lift)) * (prop (metric G) (b.map lift))⁻¹ := by ring
    rw [this, neg_div, div_eq_mul_inv]
    convert specializes_mul (specializes_neg hx) (specializes_inv (prop_specializes G b) hprop)
      using 1
    ring
  · rw [hpp]; ring

/-- **The interior-block current cut.** -/
theorem curr_cut (A I C : List (ι → PowerSeries K)) (hI : I.length % 2 = 1) (hI3 : 3 ≤ I.length)
    (hb : (A ++ I ++ C).length % 2 = 1) (hgood : CutGood G (A ++ I ++ C) A.length I.length)
    (hprop : A ++ C ≠ [] → Good G (A ++ I ++ C))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G I.sum I.sum = PowerSeries.X * U) :
    Specializes (prop (metric G) (I.map lift) * curr (metric G) ((A ++ I ++ C).map lift))
      (-numer (Matrix.toBilin' G) (I.map atZero) *
        curr (Matrix.toBilin' G) ((A ++ [I.sum] ++ C).map atZero)) := by
  cases A with
  | nil =>
    cases C with
    | nil =>
      -- the word is `I` itself
      simp only [List.nil_append, List.append_nil] at hgood hb ⊢
      rw [prop_mul_curr_I G I hI3 U hU hcut, List.map_singleton, curr_singleton, mul_one]
      exact specializes_neg (numerator_specializes_infix G I (cutGood_intervalGood G I hgood))
    | cons c₀ C' =>
      set C := c₀ :: C' with hC
      simp only [List.nil_append] at hgood hb hprop ⊢
      have hC0 : C ≠ [] := by simp [hC]
      have hCe : C.length % 2 = 0 := by
        simp only [List.length_append] at hb; omega
      have hC2 : 2 ≤ C.length := by
        have := List.length_pos_of_ne_nil hC0; omega
      have hmain := cut_specializes G I C hI hI3 hCe hC2 (cutGood_posGood G I C hgood) U hU hcut
      have hp := (good_iff_prop G (I ++ C)).mp (hprop hC0)
      have hpp : prop (Matrix.toBilin' G) ((I.sum :: C).map atZero) =
          prop (Matrix.toBilin' G) ((I ++ C).map atZero) := by
        simp only [prop, total, zero_sum, List.sum_cons, List.sum_append]
      obtain ⟨h1, -⟩ := specializes_div_prop G (I ++ C) (I.sum :: C) _ _ hmain
        (by simp; omega) hp hpp
      rw [List.singleton_append]
      convert h1 using 1
      rw [curr_of_length_ne_one _ (by simp), hpp]
      ring
  | cons a L₁ =>
    set A := a :: L₁ with hA
    have hA0 : A ++ C ≠ [] := by simp [hA]
    have hmain := cut_specializes_interval G a L₁ I C hI hI3 hb
      (posGood_rotated_of_cutGood G a L₁ I C hb (by simpa [hA] using hgood)) U hU hcut
    have hp := (good_iff_prop G (A ++ I ++ C)).mp (hprop hA0)
    have hpp := prop_contracted G A I C
    have hlen1 : (A ++ I ++ C).length ≠ 1 := by
      rw [List.length_append, List.length_append]; omega
    have hlen2 : (A ++ [I.sum] ++ C).length ≠ 1 := by
      rw [List.length_append, List.length_append, hA, List.length_cons, List.length_singleton]; omega
    obtain ⟨h1, -⟩ := specializes_div_prop G (A ++ I ++ C) (A ++ [I.sum] ++ C) _ _ hmain
      hlen1 hp hpp
    convert h1 using 1
    rw [curr_of_length_ne_one _ (by simpa using hlen2), hpp]
    ring

end Main

end YMEYM.CayleyCurrentCut
