import YMEYM.FourDChart268Chart

/-!
# Component 268 (task BK), part 3: shell witnesses for the factor family (BK5)

**Theorem 1 of the paper (`thm:generic-d`) is OPEN.  Nothing in this file proves it, and no paper statement is
proved here.**

Every factor of the family `chartFactors h` of `FourDChart268Chart` is shown to lie outside the four-dimensional
shell ideal, for every `h ≥ 6`, by exhibiting one explicit shell point (a different point for different factors;
primality of the shell ideal is used only in BK4).  All points are *six-slot* points: six distinct legs carry
`w_k C(t_k)` with `C(t) = (1, t, t², t³)` on the twisted cubic (null for the split metric), nodes
`t = (2, 3, 4, 5, u, v)` and polynomial Lagrange weights `w` (so that `∑ w_k C(t_k) = 0` and `∑ w_k t_k C(t_k) = 0`),
and every other leg is zero.  At the slot points whose first four slots are the anchors and `(u, v) = (c_{e1}, c_{e2})`
the Cramer coefficients are `α = Δ · c` exactly (`alpha_eq_of_csum`), and every soft factor reduces to a two-term
expression `2 γ_a γ_b w_a w_b (t_a + t_b)(t_a - t_b)²` (or `4 γ_a γ_∅ …` for the soft mixed factors with an active
parent).
-/

set_option autoImplicit false

namespace YMEYM.FourDChart268

open MvPolynomial YMEYM.FourDChart268Soft YMEYM.FourDChart268Chart YMEYM.EndgameFrame262
open scoped Matrix

noncomputable section

attribute [local instance] ConstrainedGramActual.optionLinearOrder

/-! ## BK5 (1): nodes, weights and the twisted cubic -/

section

variable {K : Type*} [Field K]

/-- The six nodes `(2, 3, 4, 5, u, v)`. -/
def nd (u v : K) (k : Fin 6) : K :=
  if k.val = 0 then 2 else if k.val = 1 then 3 else if k.val = 2 then 4 else if k.val = 3 then 5
  else if k.val = 4 then u else v

/-- Polynomial Lagrange weights of the nodes `(2, 3, 4, 5, u, v)` (a multiple of `1 / ∏_{l ≠ k} (t_k - t_l)`). -/
def wt (u v : K) (k : Fin 6) : K :=
  if k.val = 0 then -((u - 3) * (u - 4) * (u - 5) * (v - 3) * (v - 4) * (v - 5) * (u - v))
  else if k.val = 1 then 3 * ((u - 2) * (u - 4) * (u - 5) * (v - 2) * (v - 4) * (v - 5) * (u - v))
  else if k.val = 2 then -(3 * ((u - 2) * (u - 3) * (u - 5) * (v - 2) * (v - 3) * (v - 5) * (u - v)))
  else if k.val = 3 then (u - 2) * (u - 3) * (u - 4) * (v - 2) * (v - 3) * (v - 4) * (u - v)
  else if k.val = 4 then 6 * ((v - 2) * (v - 3) * (v - 4) * (v - 5))
  else -(6 * ((u - 2) * (u - 3) * (u - 4) * (u - 5)))

/-- **The Lagrange identity** `∑_k w_k t_k^m = 0` for `m ≤ 4` (a polynomial identity in `u`, `v`). -/
theorem lagrange (u v : K) (m : ℕ) (hm : m ≤ 4) : ∑ k, wt u v k * nd u v k ^ m = 0 := by
  rw [Fin.sum_univ_six]
  simp only [wt, nd, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  interval_cases m <;> ring

theorem toBilin_gram (x y : Fin 4 → K) :
    Matrix.toBilin' NullShiftDomain.gram x y = NullShiftDomain.B x y := by
  rw [Matrix.toBilin'_apply', NullShiftDomain.B_eq_dotProduct_gram_mulVec]

theorem B_curve (s t : K) :
    NullShiftDomain.B (NullShiftDomain.curve s) (NullShiftDomain.curve t) = (s + t) * (s - t) ^ 2 := by
  simp only [NullShiftDomain.B, NullShiftDomain.curve_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  norm_num
  ring

theorem B_slot (a b s t : K) :
    NullShiftDomain.B (a • NullShiftDomain.curve s) (b • NullShiftDomain.curve t) =
      a * b * ((s + t) * (s - t) ^ 2) := by
  rw [NullShiftDomain.B_smul_left, NullShiftDomain.B_smul_right, B_curve]
  ring

/-- The two relations `∑_k w_k C(t_k) = 0` and `∑_k w_k t_k C(t_k) = 0`. -/
theorem sum_curve (u v : K) (m : ℕ) (hm : m ≤ 1) :
    ∑ k, (wt u v k * nd u v k ^ m) • NullShiftDomain.curve (nd u v k) = 0 := by
  funext μ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NullShiftDomain.curve_apply, Pi.zero_apply]
  rw [← lagrange u v (m + μ.val) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Two null vectors: `B(x + y, x + y) = 2 B(x, y)`. -/
theorem B_add_null (x y : Fin 4 → K) (hx : NullShiftDomain.B x x = 0) (hy : NullShiftDomain.B y y = 0) :
    NullShiftDomain.B (x + y) (x + y) = 2 * NullShiftDomain.B x y := by
  simp only [NullShiftDomain.B, Pi.add_apply] at hx hy ⊢
  linear_combination hx + hy

end

/-! ## BK5 (2): six-slot configurations -/

section

variable {K : Type*} [Field K] {h : ℕ}

/-- **The six-slot configuration**: leg `σ k` carries `w_k C(t_k)`; every leg outside the image of `σ` is zero. -/
def slotP (σ : Fin 6 → Option (Fin h)) (u v : K) (o : Option (Fin h)) : Fin 4 → K :=
  ∑ k, if σ k = o then wt u v k • NullShiftDomain.curve (nd u v k) else 0

theorem slotP_sum (σ : Fin 6 → Option (Fin h)) (u v : K) : ∑ o, slotP σ u v o = 0 := by
  unfold slotP
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h0 := sum_curve u v 0 (by omega)
  simpa using h0

theorem slotP_at (σ : Fin 6 → Option (Fin h)) (hσ : Function.Injective σ) (u v : K) (k : Fin 6) :
    slotP σ u v (σ k) = wt u v k • NullShiftDomain.curve (nd u v k) := by
  unfold slotP
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    rw [if_neg fun hlk => hl (hσ hlk)]
  · simp

theorem slotP_off (σ : Fin 6 → Option (Fin h)) (u v : K) (o : Option (Fin h)) (ho : ∀ k, σ k ≠ o) :
    slotP σ u v o = 0 := by
  unfold slotP
  exact Finset.sum_eq_zero fun k _ => if_neg (ho k)

theorem slotP_null (σ : Fin 6 → Option (Fin h)) (hσ : Function.Injective σ) (u v : K) (o : Option (Fin h)) :
    NullShiftDomain.B (slotP σ u v o) (slotP σ u v o) = 0 := by
  by_cases hex : ∃ k, σ k = o
  · obtain ⟨k, rfl⟩ := hex
    rw [slotP_at σ hσ, NullShiftDomain.B_smul_left, NullShiftDomain.B_smul_right,
      NullShiftDomain.B_curve_self]
    ring
  · push_neg at hex
    rw [slotP_off σ u v o hex]
    simp [NullShiftDomain.B]

/-- The `c`-weighted sum of a slot configuration whose nodes are the constants `c` of its slots. -/
theorem slotP_csum (σ : Fin 6 → Option (Fin h)) (u v : K) (c : Option (Fin h) → K)
    (hc : ∀ k, c (σ k) = nd u v k) : ∑ o, c o • slotP σ u v o = 0 := by
  unfold slotP
  simp only [Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  have h1 : ∀ k, (∑ o, if σ k = o then c o • wt u v k • NullShiftDomain.curve (nd u v k) else 0) =
      (wt u v k * nd u v k ^ 1) • NullShiftDomain.curve (nd u v k) := by
    intro k
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, hc k, smul_smul, pow_one]
    rw [mul_comm]
  rw [Finset.sum_congr rfl fun k _ => h1 k]
  exact sum_curve u v 1 le_rfl

omit [Field K] in
theorem kOf_sum_fin {M : Type*} [AddCommMonoid M] (f : Fin 6 → Option (Fin h) → Fin 4 → M) (j : ℕ) :
    DiskShiftFamily.kOf (fun o => ∑ k, f k o) j = ∑ k, DiskShiftFamily.kOf (f k) j := by
  simp only [DiskShiftFamily.kOf]
  split_ifs <;> simp

theorem kOf_single (o' : Option (Fin h)) (y : Fin 4 → K) (T : Finset ℕ) (h0 : 0 ∉ T) :
    ∑ j ∈ T, DiskShiftFamily.kOf (fun o => if o' = o then y else 0) j =
      if optLabel o' ∈ T then y else 0 := by
  cases o' with
  | none =>
    have hz : ∀ j, DiskShiftFamily.kOf (fun o => if (none : Option (Fin h)) = o then y else 0) j = 0 := by
      intro j
      simp only [DiskShiftFamily.kOf]
      split_ifs <;> simp_all
    simp [hz, optLabel, h0]
  | some i =>
    have hz : ∀ j, DiskShiftFamily.kOf (fun o => if some i = o then y else 0) j =
        if j = i.val + 1 then y else 0 := by
      intro j
      simp only [DiskShiftFamily.kOf]
      by_cases hj : 1 ≤ j ∧ j ≤ h
      · rw [dif_pos hj]
        by_cases hji : j = i.val + 1
        · rw [if_pos hji, if_pos]
          rw [Option.some.injEq, Fin.ext_iff]
          simp only
          omega
        · rw [if_neg hji, if_neg]
          rw [Option.some.injEq, Fin.ext_iff]
          simp only
          omega
      · rw [dif_neg hj, if_neg]
        have := i.isLt
        omega
    rw [Finset.sum_congr rfl fun j _ => hz j, Finset.sum_ite_eq']
    simp only [optLabel]
    by_cases hm : i.val + 1 ∈ T <;> simp [hm]

/-- **Channel sums at a slot configuration.**  The sum over a label set `T` (not containing `0`) of a rescaled
slot configuration is the sum over the slots whose label lies in `T`. -/
theorem slot_Tsum (σ : Fin 6 → Option (Fin h)) (u v : K) (g : Option (Fin h) → K) (T : Finset ℕ)
    (h0 : 0 ∉ T) :
    ∑ j ∈ T, DiskShiftFamily.kOf (fun o => g o • slotP σ u v o) j =
      ∑ k, if optLabel (σ k) ∈ T then g (σ k) • (wt u v k • NullShiftDomain.curve (nd u v k)) else 0 := by
  have hp : (fun o => g o • slotP σ u v o) = fun o => ∑ k,
      if σ k = o then g (σ k) • (wt u v k • NullShiftDomain.curve (nd u v k)) else 0 := by
    funext o
    unfold slotP
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [hk]
    · simp
  rw [hp]
  simp only [kOf_sum_fin]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => kOf_single _ _ T h0

omit [Field K] in
theorem sum_two {M : Type*} [AddCommMonoid M] (p : Fin 6 → Prop) [DecidablePred p] (f : Fin 6 → M)
    (a b : Fin 6) (hab : a ≠ b) (hp : ∀ k, p k ↔ k = a ∨ k = b) :
    ∑ k, (if p k then f k else 0) = f a + f b := by
  have h1 : ∀ k, (if p k then f k else 0) = (if k = a then f k else 0) + (if k = b then f k else 0) := by
    intro k
    by_cases ha : k = a
    · subst ha
      simp [hp, hab]
    · by_cases hb : k = b
      · subst hb
        simp [hp, ha]
      · simp [hp, ha, hb]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

omit [Field K] in
theorem sum_one {M : Type*} [AddCommMonoid M] (p : Fin 6 → Prop) [DecidablePred p] (f : Fin 6 → M)
    (a : Fin 6) (hp : ∀ k, p k ↔ k = a) : ∑ k, (if p k then f k else 0) = f a := by
  simp only [hp]
  rw [Finset.sum_ite_eq']
  simp

end

/-! ## BK5 (3): two-slot patterns -/

section

variable {K : Type*} [Field K]

theorem slot_x_null (u v : K) (k : Fin 6) :
    NullShiftDomain.B (wt u v k • NullShiftDomain.curve (nd u v k))
      (wt u v k • NullShiftDomain.curve (nd u v k)) = 0 := by
  rw [NullShiftDomain.B_smul_left, NullShiftDomain.B_smul_right, NullShiftDomain.B_curve_self]
  ring

theorem sum_curve0 (u v : K) : ∑ k, wt u v k • NullShiftDomain.curve (nd u v k) = 0 := by
  have h1 := sum_curve u v 0 (by omega)
  simpa using h1

theorem slot_Tsum1 {h : ℕ} (σ : Fin 6 → Option (Fin h)) (u v : K) (T : Finset ℕ) (h0 : 0 ∉ T) :
    ∑ j ∈ T, DiskShiftFamily.kOf (slotP σ u v) j =
      ∑ k, if optLabel (σ k) ∈ T then wt u v k • NullShiftDomain.curve (nd u v k) else 0 := by
  have h1 := slot_Tsum σ u v (fun _ => (1 : K)) T h0
  simp only [one_smul] at h1
  exact h1

theorem sum_compl (p : Fin 6 → Prop) [DecidablePred p] (x : Fin 6 → Fin 4 → K) (hsum : ∑ k, x k = 0) :
    ∑ k, (if p k then x k else 0) = -∑ k, (if ¬ p k then x k else 0) := by
  have h1 : ∀ k, ((if p k then x k else 0) + if ¬ p k then x k else 0) = x k := by
    intro k
    by_cases hk : p k <;> simp [hk]
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, hsum]

/-- **Two-slot pattern.**  If exactly two slots `a, b` lie on one side, or exactly two slots of the other side carry
possibly non-zero entries, the quadratic form of the one-side sum is `2 B(x_a, x_b)`. -/
theorem B_pattern (x : Fin 6 → Fin 4 → K) (hx : ∀ k, NullShiftDomain.B (x k) (x k) = 0)
    (hsum : ∑ k, x k = 0) (p q : Fin 6 → Prop) [DecidablePred p] [DecidablePred q] (a b : Fin 6)
    (hab : a ≠ b)
    (hpat : (∀ k, p k ↔ k = a ∨ k = b) ∨
      ((∀ k, ¬ p k → ¬ q k → x k = 0) ∧ ∀ k, (¬ p k ∧ q k) ↔ k = a ∨ k = b)) :
    NullShiftDomain.B (∑ k, if p k then x k else 0) (∑ k, if p k then x k else 0) =
      2 * NullShiftDomain.B (x a) (x b) := by
  rcases hpat with hp | ⟨hz, hp⟩
  · rw [sum_two p x a b hab hp, B_add_null _ _ (hx a) (hx b)]
  · have h1 : ∑ k, (if ¬ p k then x k else 0) = ∑ k, (if ¬ p k ∧ q k then x k else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hpk : p k
      · simp [hpk]
      · by_cases hqk : q k
        · simp [hpk, hqk]
        · simp [hpk, hqk, hz k hpk hqk]
    have hneg : ∀ y : Fin 4 → K, NullShiftDomain.B (-y) (-y) = NullShiftDomain.B y y := by
      intro y
      simp only [NullShiftDomain.B, Pi.neg_apply]
      ring
    rw [sum_compl p x hsum, h1, sum_two _ x a b hab hp, hneg, B_add_null _ _ (hx a) (hx b)]

end

/-! ## BK5 (4): the shell bridge -/

section

variable {h : ℕ}

/-- The component point of explicit legs: the hard legs as coordinates. -/
def ptOf (P : Option (Fin h) → Fin 4 → Kbar) : Fin h × Fin 4 → Kbar := fun q => P (some q.1) q.2

theorem chartLeg_ptOf (P : Option (Fin h) → Fin 4 → Kbar) (hcons : ∑ o, P o = 0) :
    chartLeg (ptOf P) = P := by
  funext o
  cases o with
  | none =>
    have h1 := hcons
    rw [Fintype.sum_option] at h1
    rw [eq_neg_of_add_eq_zero_left h1]
    rfl
  | some i => rfl

theorem ptOf_mem (P : Option (Fin h) → Fin 4 → Kbar) (hnull : ∀ o, NullShiftDomain.B (P o) (P o) = 0)
    (hcons : ∑ o, P o = 0) : ptOf P ∈ MvPolynomial.zeroLocus Kbar (shell h) := by
  have hfin : FixedSumJacobian.finalMomentum (0 : Fin 4 → Kbar) (fun i μ => P (some i) μ) =
      chartLeg (ptOf P) none := by
    simp [FixedSumJacobian.finalMomentum, chartLeg, ptOf]
  rw [chartLeg_ptOf P hcons] at hfin
  exact (FixedSumJacobian.mem_zeroLocus (ι := Fin h) (NullShiftDomain.gram (K := Kbar)) 0
    (fun i μ => P (some i) μ)).mpr ⟨by rw [hfin, toBilin_gram]; exact hnull none,
      fun i => by rw [toBilin_gram]; exact hnull (some i)⟩

/-- **Witness criterion.**  A component polynomial that does not vanish at one null conserved configuration lies
outside the shell ideal. -/
theorem notMem_of_point {F : Comp h} (P : Option (Fin h) → Fin 4 → Kbar)
    (hnull : ∀ o, NullShiftDomain.B (P o) (P o) = 0) (hcons : ∑ o, P o = 0)
    (hF : MvPolynomial.aeval (ptOf P) F ≠ 0) : F ∉ shell h := fun hmem =>
  hF (MvPolynomial.mem_zeroLocus_iff.mp (ptOf_mem P hnull hcons) F hmem)

end

/-! ## BK5 (5): Cramer coefficients on a `c`-relation -/

section

variable {R : Type*} [CommRing R] {N : ℕ}

/-- **Cramer on a `c`-relation.**  If `∑_o c_o p_o = 0`, then `α = Δ · c` (no condition on `Δ`). -/
theorem alpha_eq_of_csum (hN : 4 ≤ N) (p : Option (Fin N) → Fin 4 → R)
    (hc : ∑ o, (cConst o : R) • p o = 0) (o : Option (Fin N)) : alpha p o = cConst o * cramerDet p := by
  have hsplit : ∑ o, (cConst o : R) • p o = ∑ t : Fin 4, (cConst (some (⟨t.val, by omega⟩ : Fin N)) : R) •
      p (some ⟨t.val, by omega⟩) + ∑ o, (if anchorIdx o = none then (cConst o : R) • p o else 0) :=
    sum_split hN _
  have hrest : (∑ o, if anchorIdx o = none then (cConst o : R) • p o else 0) = restVec p := by
    unfold restVec
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs <;> simp
  rw [hc, hrest, ← anchorMat_mulVec hN p (fun t => (cConst (some (⟨t.val, by omega⟩ : Fin N)) : R))] at hsplit
  have hW : restVec p = -(anchorMat p *ᵥ fun t => (cConst (some (⟨t.val, by omega⟩ : Fin N)) : R)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hsplit.symm
  rcases hA : anchorIdx o with _ | t
  · exact alpha_of_none p hA
  · have ho : o = some ⟨t.val, by omega⟩ := (anchorIdx_some_iff hN o t).mp hA
    subst ho
    rw [alpha_anchor hN p t, beta, hW, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl

end

/-! ## BK5 (6): base and pair factors (free six-slot points, nodes `2, …, 7`) -/

section

variable {h : ℕ}

theorem optLabel_injective : Function.Injective (optLabel (N := h)) := by
  intro o o' hoo
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some j => simp [optLabel] at hoo
  | some i =>
    cases o' with
    | none => simp [optLabel] at hoo
    | some j =>
      simp only [optLabel, Nat.add_right_cancel_iff] at hoo
      rw [Fin.ext hoo]

theorem card_in (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 h) :
    (Finset.univ.filter (fun o : Option (Fin h) => optLabel o ∈ T)).card = T.card := by
  have hmap : (Finset.univ.filter (fun o : Option (Fin h) => optLabel o ∈ T)).map
      ⟨optLabel, optLabel_injective⟩ = T := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨o, ho, rfl⟩
      exact ho
    · intro hm
      have hm' := Finset.mem_Icc.mp (hT hm)
      have hlab : optLabel (some (⟨m - 1, by omega⟩ : Fin h)) = m := by
        simp only [optLabel]
        omega
      exact ⟨some ⟨m - 1, by omega⟩, by rw [hlab]; exact hm, hlab⟩
  have hc := congrArg Finset.card hmap
  rw [Finset.card_map] at hc
  exact hc

theorem card_out (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 h) :
    (Finset.univ.filter (fun o : Option (Fin h) => optLabel o ∉ T)).card = h + 1 - T.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Option (Fin h))))
    (fun o => optLabel o ∈ T)
  rw [card_in T hT, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at h1
  omega

theorem card_outH (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 h) :
    (Finset.univ.filter (fun o : Option (Fin h) => o ≠ none ∧ optLabel o ∉ T)).card = h - T.card := by
  have h0 : 0 ∉ T := fun h0 => by
    have := Finset.mem_Icc.mp (hT h0)
    omega
  have he : Finset.univ.filter (fun o : Option (Fin h) => o ≠ none ∧ optLabel o ∉ T) =
      (Finset.univ.filter (fun o : Option (Fin h) => optLabel o ∉ T)).erase none := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  have hmem : none ∈ Finset.univ.filter (fun o : Option (Fin h) => optLabel o ∉ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
  rw [he, Finset.card_erase_of_mem hmem, card_out T hT]
  omega

/-- Six distinct legs, two from `X` and four from `Y`. -/
theorem pick (X Y : Finset (Option (Fin h))) (hd : Disjoint X Y) (hX : 2 ≤ X.card) (hY : 4 ≤ Y.card) :
    ∃ σ : Fin 6 → Option (Fin h), Function.Injective σ ∧ (∀ k : Fin 6, k.val < 2 → σ k ∈ X) ∧
      ∀ k : Fin 6, 2 ≤ k.val → σ k ∈ Y := by
  obtain ⟨X', hX's, hX'c⟩ := Finset.exists_subset_card_eq hX
  obtain ⟨Y', hY's, hY'c⟩ := Finset.exists_subset_card_eq hY
  refine ⟨fun k => if hk : k.val < 2 then X'.orderEmbOfFin hX'c ⟨k.val, hk⟩
    else Y'.orderEmbOfFin hY'c ⟨k.val - 2, by omega⟩, ?_, ?_, ?_⟩
  · intro k l hkl
    simp only at hkl
    by_cases hk : k.val < 2 <;> by_cases hl : l.val < 2
    · rw [dif_pos hk, dif_pos hl] at hkl
      have := congrArg Fin.val ((X'.orderEmbOfFin hX'c).injective hkl)
      exact Fin.ext this
    · rw [dif_pos hk, dif_neg hl] at hkl
      exact absurd (hY's (hkl ▸ Y'.orderEmbOfFin_mem hY'c _))
        (Finset.disjoint_left.mp hd (hX's (X'.orderEmbOfFin_mem hX'c _)))
    · rw [dif_neg hk, dif_pos hl] at hkl
      exact absurd (hY's (hkl ▸ Y'.orderEmbOfFin_mem hY'c _))
        (Finset.disjoint_left.mp hd (hX's (X'.orderEmbOfFin_mem hX'c _)))
    · rw [dif_neg hk, dif_neg hl] at hkl
      have := congrArg Fin.val ((Y'.orderEmbOfFin hY'c).injective hkl)
      simp only at this
      exact Fin.ext (by omega)
  · intro k hk
    simp only [dif_pos hk]
    exact hX's (X'.orderEmbOfFin_mem hX'c _)
  · intro k hk
    simp only [dif_neg (show ¬ k.val < 2 by omega)]
    exact hY's (Y'.orderEmbOfFin_mem hY'c _)

theorem pat_of_pick (σ : Fin 6 → Option (Fin h)) (Q : Option (Fin h) → Prop)
    (X Y : Finset (Option (Fin h))) (hX : ∀ o ∈ X, Q o) (hY : ∀ o ∈ Y, ¬ Q o)
    (h1 : ∀ k : Fin 6, k.val < 2 → σ k ∈ X) (h2 : ∀ k : Fin 6, 2 ≤ k.val → σ k ∈ Y) :
    ∀ k, Q (σ k) ↔ k = 0 ∨ k = 1 := by
  intro k
  by_cases hk : k.val < 2
  · have hq := hX _ (h1 k hk)
    simp only [hq, true_iff, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  · have hq := hY _ (h2 k (by omega))
    simp only [hq, false_iff, not_or, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega

/-- The base value `2 B(x_0, x_1)` at nodes `2, …, 7`. -/
theorem base_value_ne : (2 : Kbar) * NullShiftDomain.B (wt (6 : Kbar) 7 0 • NullShiftDomain.curve (nd 6 7 0))
    (wt (6 : Kbar) 7 1 • NullShiftDomain.curve (nd 6 7 1)) ≠ 0 := by
  rw [B_slot]
  simp only [wt, nd, Fin.isValue, Fin.val_zero, Fin.val_one]
  norm_num

/-- **BK5 (base hard factors), all `h ≥ 6`.** -/
theorem baseHard_notMem (h : ℕ) (hh : 6 ≤ h) (T : Finset ℕ)
    (hT : ShiftRootClassification230.HardOddClass h T) : baseHardPoly h T ∉ shell h := by
  obtain ⟨hTs, _, h3, hle⟩ := hT
  have hTs' : T ⊆ Finset.Icc 1 h := by rwa [show h + 2 - 2 = h by omega] at hTs
  have h0 : 0 ∉ T := fun h0 => by
    have := Finset.mem_Icc.mp (hTs' h0)
    omega
  have hcin := card_in T hTs'
  have hcout := card_out T hTs'
  have hd : Disjoint (Finset.univ.filter (fun o : Option (Fin h) => optLabel o ∈ T))
      (Finset.univ.filter (fun o : Option (Fin h) => optLabel o ∉ T)) := by
    rw [Finset.disjoint_left]
    intro o h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  obtain ⟨σ, hσ, hpat⟩ : ∃ σ : Fin 6 → Option (Fin h), Function.Injective σ ∧
      ((∀ k, optLabel (σ k) ∈ T ↔ k = 0 ∨ k = 1) ∨ (∀ k, ¬ optLabel (σ k) ∈ T ↔ k = 0 ∨ k = 1)) := by
    by_cases hc : 4 ≤ h + 1 - T.card
    · obtain ⟨σ, hσ, h1, h2⟩ := pick _ _ hd (by omega) (by omega)
      exact ⟨σ, hσ, Or.inl (pat_of_pick σ (fun o => optLabel o ∈ T) _ _
        (fun o ho => (Finset.mem_filter.mp ho).2) (fun o ho => (Finset.mem_filter.mp ho).2) h1 h2)⟩
    · obtain ⟨σ, hσ, h1, h2⟩ := pick _ _ hd.symm (by omega) (by omega)
      exact ⟨σ, hσ, Or.inr (pat_of_pick σ (fun o => optLabel o ∉ T) _ _
        (fun o ho => (Finset.mem_filter.mp ho).2)
        (fun o ho => by simpa using (Finset.mem_filter.mp ho).2) h1 h2)⟩
  refine notMem_of_point (slotP σ (6 : Kbar) 7) (slotP_null σ hσ 6 7) (slotP_sum σ 6 7) ?_
  rw [eval_baseHardPoly, chartLeg_ptOf _ (slotP_sum σ 6 7), baseHardF, quad, toBilin_gram,
    slot_Tsum1 σ 6 7 T h0, B_pattern _ (slot_x_null 6 7) (sum_curve0 6 7) _ (fun _ => True) 0 1
      (by decide) ?_]
  · exact base_value_ne
  · rcases hpat with hp | hp
    · exact Or.inl hp
    · exact Or.inr ⟨fun k _ hq => absurd trivial hq, fun k => by simp [hp k]⟩

/-- **BK5 (base mixed factors), all `h ≥ 6`.** -/
theorem baseMixed_notMem (h : ℕ) (hh : 6 ≤ h) (J : Finset ℕ)
    (hJ : ShiftRootClassification230.MixedEvenClass h J) : baseMixedPoly h J ∉ shell h := by
  obtain ⟨hJs, hev, h2, hle⟩ := hJ
  have hJs' : J ⊆ Finset.Icc 1 h := by rwa [show h + 2 - 2 = h by omega] at hJs
  have h0 : 0 ∉ J := fun h0 => by
    have := Finset.mem_Icc.mp (hJs' h0)
    omega
  have hcin := card_in J hJs'
  have hcout := card_outH J hJs'
  have hd : Disjoint (Finset.univ.filter (fun o : Option (Fin h) => optLabel o ∈ J))
      (Finset.univ.filter (fun o : Option (Fin h) => o ≠ none ∧ optLabel o ∉ J)) := by
    rw [Finset.disjoint_left]
    intro o h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hnone : ∀ o ∈ Finset.univ.filter (fun o : Option (Fin h) => optLabel o ∈ J), o ≠ none := by
    intro o ho hn
    subst hn
    exact h0 (Finset.mem_filter.mp ho).2
  obtain ⟨r, hr⟩ := hev
  obtain ⟨σ, hσ, hσn, hpat⟩ : ∃ σ : Fin 6 → Option (Fin h), Function.Injective σ ∧ (∀ k, σ k ≠ none) ∧
      ((∀ k, optLabel (σ k) ∈ J ↔ k = 0 ∨ k = 1) ∨ (∀ k, ¬ optLabel (σ k) ∈ J ↔ k = 0 ∨ k = 1)) := by
    by_cases hc : 4 ≤ h - J.card
    · obtain ⟨σ, hσ, h1, h2⟩ := pick _ _ hd (by omega) (by omega)
      refine ⟨σ, hσ, fun k => ?_, Or.inl (pat_of_pick σ (fun o => optLabel o ∈ J) _ _
        (fun o ho => (Finset.mem_filter.mp ho).2) (fun o ho => (Finset.mem_filter.mp ho).2.2) h1 h2)⟩
      by_cases hk : k.val < 2
      · exact hnone _ (h1 k hk)
      · exact (Finset.mem_filter.mp (h2 k (by omega))).2.1
    · obtain ⟨σ, hσ, h1, h2⟩ := pick _ _ hd.symm (by omega) (by omega)
      refine ⟨σ, hσ, fun k => ?_, Or.inr (pat_of_pick σ (fun o => optLabel o ∉ J) _ _
        (fun o ho => (Finset.mem_filter.mp ho).2.2)
        (fun o ho => by simpa using (Finset.mem_filter.mp ho).2) h1 h2)⟩
      by_cases hk : k.val < 2
      · exact (Finset.mem_filter.mp (h1 k hk)).2.1
      · exact hnone _ (h2 k (by omega))
  have hPn : slotP σ (6 : Kbar) 7 none = 0 := slotP_off σ 6 7 none hσn
  refine notMem_of_point (slotP σ (6 : Kbar) 7) (slotP_null σ hσ 6 7) (slotP_sum σ 6 7) ?_
  rw [eval_baseMixedPoly, chartLeg_ptOf _ (slotP_sum σ 6 7), baseMixedF, quad, toBilin_gram, hPn, add_zero,
    slot_Tsum1 σ 6 7 J h0, NullShiftDomain.B_smul_left, NullShiftDomain.B_smul_right,
    B_pattern _ (slot_x_null 6 7) (sum_curve0 6 7) _ (fun _ => True) 0 1 (by decide) ?_]
  · exact mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero base_value_ne)
  · rcases hpat with hp | hp
    · exact Or.inl hp
    · exact Or.inr ⟨fun k _ hq => absurd trivial hq, fun k => by simp [hp k]⟩

/-- **BK5 (pair factors), all `h ≥ 6`.** -/
theorem pair_notMem (h : ℕ) (hh : 6 ≤ h) (i : Fin h) : pairPoly h i ∉ shell h := by
  have hX : ({some i, none} : Finset (Option (Fin h))).card = 2 := Finset.card_pair (by simp)
  have hY : (Finset.univ \ ({some i, none} : Finset (Option (Fin h)))).card = h - 1 := by
    rw [Finset.card_univ_sdiff, hX, Fintype.card_option, Fintype.card_fin]
    omega
  obtain ⟨σ, hσ, h1, _⟩ := pick ({some i, none} : Finset (Option (Fin h)))
    (Finset.univ \ ({some i, none} : Finset (Option (Fin h)))) Finset.disjoint_sdiff
    (by omega) (by omega)
  have h0 := h1 0 (by decide)
  have h1' := h1 1 (by decide)
  have h01 : σ 0 ≠ σ 1 := fun he => absurd (hσ he) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1'
  refine notMem_of_point (slotP σ (6 : Kbar) 7) (slotP_null σ hσ 6 7) (slotP_sum σ 6 7) ?_
  rw [eval_pairPoly, chartLeg_ptOf _ (slotP_sum σ 6 7), pairF, toBilin_gram]
  have hv : NullShiftDomain.B (wt (6 : Kbar) 7 0 • NullShiftDomain.curve (nd (6 : Kbar) 7 0))
      (wt (6 : Kbar) 7 1 • NullShiftDomain.curve (nd (6 : Kbar) 7 1)) ≠ 0 := by
    intro hz
    exact base_value_ne (by rw [hz, mul_zero])
  rcases h0 with h0 | h0 <;> rcases h1' with h1' | h1'
  · exact absurd (h0.trans h1'.symm) h01
  · rw [← h0, ← h1', slotP_at σ hσ, slotP_at σ hσ]
    exact hv
  · rw [← h0, ← h1', slotP_at σ hσ, slotP_at σ hσ, NullShiftDomain.B_comm]
    exact hv
  · exact absurd (h0.trans h1'.symm) h01

end

/-! ## BK5 (7): soft-type points (the four anchors and two non-anchor legs) -/

section

variable {h : ℕ}

/-- The slot map of a soft-type point: slots `0, …, 3` are the anchors, slots `4, 5` are `e1, e2`. -/
def sigE (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) (k : Fin 6) : Option (Fin h) :=
  if hk : k.val < 4 then some ⟨k.val, by omega⟩ else if k.val = 4 then e1 else e2

theorem sigE_anchor (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) (k : Fin 6) (hk : k.val < 4) :
    sigE hh e1 e2 k = some ⟨k.val, by omega⟩ := by
  simp [sigE, hk]

theorem sigE_four (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) : sigE hh e1 e2 4 = e1 := by
  simp [sigE]

theorem sigE_five (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) : sigE hh e1 e2 5 = e2 := by
  simp [sigE]

theorem anchorIdx_some_lt (hh : 4 ≤ h) (k : ℕ) (hk : k < 4) :
    anchorIdx (some (⟨k, by omega⟩ : Fin h)) ≠ none := by
  simp [anchorIdx, hk]

theorem sigE_injective (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) (h1 : anchorIdx e1 = none)
    (h2 : anchorIdx e2 = none) (h12 : e1 ≠ e2) : Function.Injective (sigE hh e1 e2) := by
  intro k l hkl
  by_cases hk : k.val < 4 <;> by_cases hl : l.val < 4
  · rw [sigE_anchor hh e1 e2 k hk, sigE_anchor hh e1 e2 l hl] at hkl
    simp only [Option.some.injEq, Fin.mk.injEq] at hkl
    exact Fin.ext hkl
  · exfalso
    rw [sigE_anchor hh e1 e2 k hk] at hkl
    have hl' : sigE hh e1 e2 l = e1 ∨ sigE hh e1 e2 l = e2 := by
      simp only [sigE, dif_neg hl]
      split_ifs <;> simp
    rcases hl' with hl' | hl' <;> rw [hl'] at hkl <;> [exact anchorIdx_some_lt hh k.val hk (hkl ▸ h1);
      exact anchorIdx_some_lt hh k.val hk (hkl ▸ h2)]
  · exfalso
    rw [sigE_anchor hh e1 e2 l hl] at hkl
    have hk' : sigE hh e1 e2 k = e1 ∨ sigE hh e1 e2 k = e2 := by
      simp only [sigE, dif_neg hk]
      split_ifs <;> simp
    rcases hk' with hk' | hk' <;> rw [hk'] at hkl <;> [exact anchorIdx_some_lt hh l.val hl (hkl ▸ h1);
      exact anchorIdx_some_lt hh l.val hl (hkl ▸ h2)]
  · have hk5 : k.val = 4 ∨ k.val = 5 := by omega
    have hl5 : l.val = 4 ∨ l.val = 5 := by omega
    simp only [sigE, dif_neg hk, dif_neg hl] at hkl
    rcases hk5 with hk5 | hk5 <;> rcases hl5 with hl5 | hl5
    · exact Fin.ext (hk5.trans hl5.symm)
    · rw [if_pos hk5, if_neg (by omega)] at hkl
      exact absurd hkl h12
    · rw [if_neg (by omega), if_pos hl5] at hkl
      exact absurd hkl.symm h12
    · exact Fin.ext (hk5.trans hl5.symm)

/-- The nodes of a soft-type point are the constants of its slots. -/
theorem cConst_sigE {K : Type*} [Field K] (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) (k : Fin 6) :
    (cConst (sigE hh e1 e2 k) : K) = nd (cConst e1) (cConst e2) k := by
  fin_cases k <;> simp [sigE, nd, cConst, optLabel] <;> norm_num

/-- **The soft-type point.** -/
def softPt (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) : Option (Fin h) → Fin 4 → Kbar :=
  slotP (sigE hh e1 e2) (cConst e1) (cConst e2)

theorem softPt_csum (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) :
    ∑ o, (cConst o : Kbar) • softPt hh e1 e2 o = 0 :=
  slotP_csum _ _ _ cConst (cConst_sigE hh e1 e2)

/-- **`α = Δ c` at every soft-type point.** -/
theorem alpha_softPt (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) (o : Option (Fin h)) :
    alpha (softPt hh e1 e2) o = cConst o * cramerDet (softPt hh e1 e2) :=
  alpha_eq_of_csum hh _ (softPt_csum hh e1 e2) o

theorem nonanchor_label (e : Option (Fin h)) (he : anchorIdx e = none) : optLabel e = 0 ∨ 5 ≤ optLabel e := by
  cases e with
  | none => exact Or.inl rfl
  | some j =>
    right
    simp only [anchorIdx] at he
    split_ifs at he with hj
    simp only [optLabel]
    omega

theorem cConst_ne_anchorNode (e : Option (Fin h)) (he : anchorIdx e = none) (n : ℕ) (hn : 2 ≤ n)
    (hn' : n ≤ 5) : (cConst e : Kbar) ≠ (n : Kbar) := by
  intro heq
  have h1 : optLabel e + 1 = n := by
    simp only [cConst] at heq
    exact_mod_cast heq
  rcases nonanchor_label e he with h2 | h2 <;> omega

theorem wt_ne_zero (u v : Kbar) (hu : ∀ n : ℕ, 2 ≤ n → n ≤ 5 → u ≠ (n : Kbar))
    (hv : ∀ n : ℕ, 2 ≤ n → n ≤ 5 → v ≠ (n : Kbar)) (huv : u ≠ v) (k : Fin 6) : wt u v k ≠ 0 := by
  have hu2 : u - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu 2 le_rfl (by norm_num))
  have hu3 : u - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu 3 (by norm_num) (by norm_num))
  have hu4 : u - 4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu 4 (by norm_num) (by norm_num))
  have hu5 : u - 5 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu 5 (by norm_num) le_rfl)
  have hv2 : v - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv 2 le_rfl (by norm_num))
  have hv3 : v - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv 3 (by norm_num) (by norm_num))
  have hv4 : v - 4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv 4 (by norm_num) (by norm_num))
  have hv5 : v - 5 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv 5 (by norm_num) le_rfl)
  have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
  fin_cases k <;> simp only [wt, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num <;>
    simp [hu2, hu3, hu4, hu5, hv2, hv3, hv4, hv5, huv']

/-- The two extra legs of a soft-type point give admissible nodes. -/
theorem softPt_nodes (e1 e2 : Option (Fin h)) (h1 : anchorIdx e1 = none) (h2 : anchorIdx e2 = none)
    (h12 : e1 ≠ e2) (k : Fin 6) : wt (cConst e1 : Kbar) (cConst e2) k ≠ 0 :=
  wt_ne_zero _ _ (fun n hn hn' => cConst_ne_anchorNode e1 h1 n hn hn')
    (fun n hn hn' => cConst_ne_anchorNode e2 h2 n hn hn')
    (fun heq => h12 (cConst_injective heq)) k

/-- **`Δ ≠ 0` at every soft-type point.** -/
theorem det_softPt_ne (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) (h1 : anchorIdx e1 = none)
    (h2 : anchorIdx e2 = none) (h12 : e1 ≠ e2) : cramerDet (softPt hh e1 e2) ≠ 0 := by
  have hσ := sigE_injective hh e1 e2 h1 h2 h12
  have hM : anchorMat (softPt hh e1 e2) = Matrix.of fun μ t =>
      wt (cConst e1 : Kbar) (cConst e2) (Fin.castLE (by norm_num) t) *
        (Matrix.vandermonde (fun t : Fin 4 => (t : Kbar) + 2)).transpose μ t := by
    ext μ t
    have ht := t.isLt
    have hs : (some (⟨t.val, by omega⟩ : Fin h)) = sigE hh e1 e2 (Fin.castLE (by norm_num) t) := by
      rw [sigE_anchor hh e1 e2 _ (by simp)]
      rfl
    have hnd : nd (cConst e1 : Kbar) (cConst e2) (Fin.castLE (by norm_num) t) = (t : Kbar) + 2 := by
      fin_cases t <;> simp [nd] <;> norm_num
    simp only [anchorMat, Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
    rw [kOf_anchor hh, hs, softPt, slotP_at _ hσ, Pi.smul_apply, smul_eq_mul, NullShiftDomain.curve_apply,
      hnd]
  rw [cramerDet, hM, Matrix.det_mul_row, Matrix.det_transpose]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun t _ => softPt_nodes e1 e2 h1 h2 h12 _)
    (Matrix.det_vandermonde_ne_zero_iff.mpr ?_)
  intro s t hst
  have : ((s : ℕ) : Kbar) = ((t : ℕ) : Kbar) := by simpa using hst
  exact Fin.ext (by exact_mod_cast this)

theorem softPt_null (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) (h1 : anchorIdx e1 = none)
    (h2 : anchorIdx e2 = none) (h12 : e1 ≠ e2) (o : Option (Fin h)) :
    NullShiftDomain.B (softPt hh e1 e2 o) (softPt hh e1 e2 o) = 0 :=
  slotP_null _ (sigE_injective hh e1 e2 h1 h2 h12) _ _ o

theorem softPt_sum (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) : ∑ o, softPt hh e1 e2 o = 0 :=
  slotP_sum _ _ _

/-- The W1 point: extra legs `5, 6` (029 labels), i.e. `some 4`, `some 5`. -/
theorem w1_labels (hh : 6 ≤ h) :
    anchorIdx (some (⟨4, by omega⟩ : Fin h)) = none ∧ anchorIdx (some (⟨5, by omega⟩ : Fin h)) = none ∧
      (some (⟨4, by omega⟩ : Fin h)) ≠ some ⟨5, by omega⟩ := by
  refine ⟨by simp [anchorIdx], by simp [anchorIdx], by simp⟩

/-- **BK5 (`Δ`), all `h ≥ 6`.** -/
theorem det_notMem (h : ℕ) (hh : 6 ≤ h) : detPoly h ∉ shell h := by
  obtain ⟨h1, h2, h12⟩ := w1_labels hh
  refine notMem_of_point (softPt (by omega) _ _) (softPt_null _ _ _ h1 h2 h12) (softPt_sum _ _ _) ?_
  rw [eval_detPoly, chartLeg_ptOf _ (softPt_sum _ _ _)]
  exact det_softPt_ne _ _ _ h1 h2 h12

/-- **BK5 (anchor coefficients, `ha0`), all `h ≥ 6`.** -/
theorem coeff_notMem (h : ℕ) (hh : 6 ≤ h) (t : Fin 4) : coeffPoly h t ∉ shell h := by
  obtain ⟨h1, h2, h12⟩ := w1_labels hh
  refine notMem_of_point (softPt (by omega) _ _) (softPt_null _ _ _ h1 h2 h12) (softPt_sum _ _ _) ?_
  rw [eval_coeffPoly, chartLeg_ptOf _ (softPt_sum _ _ _), ← alpha_anchor (N := h) (by omega), alpha_softPt]
  exact mul_ne_zero (cConst_ne_zero _) (det_softPt_ne _ _ _ h1 h2 h12)

/-- **BK5 (coefficient differences, `hainj`), all `h ≥ 6`.** -/
theorem diff_notMem (h : ℕ) (hh : 6 ≤ h) (o o' : Option (Fin h)) (hne : o ≠ o') :
    alphaPoly h o - alphaPoly h o' ∉ shell h := by
  obtain ⟨h1, h2, h12⟩ := w1_labels hh
  refine notMem_of_point (softPt (by omega) _ _) (softPt_null _ _ _ h1 h2 h12) (softPt_sum _ _ _) ?_
  rw [map_sub, eval_alphaPoly, eval_alphaPoly, chartLeg_ptOf _ (softPt_sum _ _ _), alpha_softPt, alpha_softPt,
    ← sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr fun heq => hne (cConst_injective heq)) (det_softPt_ne _ _ _ h1 h2 h12)

end

/-! ## BK5 (8): soft factor values at soft-type points -/

section

variable {K : Type*} [Field K]

theorem softHardF_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (b : Option (Fin N) → K) (d : K) (o0 : Option (Fin N)) (T : Finset ℕ) :
    softHardF G p (fun o => b o * d) o0 T = d ^ 2 * softHardF G p b o0 T := by
  have hb : (fun o => b o * d) = fun o => b o / d⁻¹ := by
    funext o
    rw [div_inv_eq_mul]
  rw [hb, softHardF_div, inv_inv]

theorem softMixedF_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (b : Option (Fin N) → K) (d : K) (i : Fin N) (J : Finset ℕ) :
    softMixedF G p (fun o => b o * d) i J = d ^ 2 * softMixedF G p b i J := by
  have hb : (fun o => b o * d) = fun o => b o / d⁻¹ := by
    funext o
    rw [div_inv_eq_mul]
  rw [hb, softMixedF_div, inv_inv]

theorem B_two_add (X Y : Fin 4 → K) (hX : NullShiftDomain.B X X = 0) (hY : NullShiftDomain.B Y Y = 0) :
    NullShiftDomain.B ((2 : K) • X + Y) ((2 : K) • X + Y) = 4 * NullShiftDomain.B X Y := by
  simp only [NullShiftDomain.B, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hX hY ⊢
  linear_combination 4 * hX + hY

/-- **One-slot pattern with an active parent slot `s`.** -/
theorem B_patternN (x : Fin 6 → Fin 4 → K) (hx : ∀ k, NullShiftDomain.B (x k) (x k) = 0)
    (hsum : ∑ k, x k = 0) (p q : Fin 6 → Prop) [DecidablePred p] [DecidablePred q] (a s : Fin 6)
    (has : a ≠ s)
    (hpat : (∀ k, p k ↔ k = a) ∨
      ((∀ k, ¬ p k → ¬ q k → x k = 0) ∧ ∀ k, (¬ p k ∧ q k) ↔ k = a ∨ k = s)) :
    NullShiftDomain.B ((2 : K) • (∑ k, if p k then x k else 0) + x s)
      ((2 : K) • (∑ k, if p k then x k else 0) + x s) = 4 * NullShiftDomain.B (x a) (x s) := by
  rcases hpat with hp | ⟨hz, hp⟩
  · rw [sum_one p x a hp, B_two_add _ _ (hx a) (hx s)]
  · have h1 : ∑ k, (if ¬ p k then x k else 0) = ∑ k, (if ¬ p k ∧ q k then x k else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hpk : p k
      · simp [hpk]
      · by_cases hqk : q k
        · simp [hpk, hqk]
        · simp [hpk, hqk, hz k hpk hqk]
    rw [sum_compl p x hsum, h1, sum_two _ x a s has hp]
    have hx' : (2 : K) • -(x a + x s) + x s = -((2 : K) • x a + x s) := by
      funext μ
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    have hneg : ∀ y : Fin 4 → K, NullShiftDomain.B (-y) (-y) = NullShiftDomain.B y y := by
      intro y
      simp only [NullShiftDomain.B, Pi.neg_apply]
      ring
    rw [hx', hneg, B_two_add _ _ (hx a) (hx s)]

end

section

variable {h : ℕ}

/-- The soft slot vectors `y_k = (c_{o0} - t_k) w_k C(t_k)` of a soft-type point. -/
def ySoft (e1 e2 o0 : Option (Fin h)) (k : Fin 6) : Fin 4 → Kbar :=
  ((cConst o0 : Kbar) - nd (cConst e1) (cConst e2) k) •
    (wt (cConst e1 : Kbar) (cConst e2) k • NullShiftDomain.curve (nd (cConst e1 : Kbar) (cConst e2) k))

theorem ySoft_null (e1 e2 o0 : Option (Fin h)) (k : Fin 6) :
    NullShiftDomain.B (ySoft e1 e2 o0 k) (ySoft e1 e2 o0 k) = 0 := by
  rw [ySoft, NullShiftDomain.B_smul_left, NullShiftDomain.B_smul_right, slot_x_null]
  ring

theorem ySoft_sum (e1 e2 o0 : Option (Fin h)) : ∑ k, ySoft e1 e2 o0 k = 0 := by
  have h0 := sum_curve (cConst e1 : Kbar) (cConst e2) 0 (by omega)
  have h1 := sum_curve (cConst e1 : Kbar) (cConst e2) 1 le_rfl
  have hs : ∑ k, ySoft e1 e2 o0 k = (cConst o0 : Kbar) •
      (∑ k, (wt (cConst e1 : Kbar) (cConst e2) k * nd (cConst e1 : Kbar) (cConst e2) k ^ 0) •
        NullShiftDomain.curve (nd (cConst e1 : Kbar) (cConst e2) k)) -
      ∑ k, (wt (cConst e1 : Kbar) (cConst e2) k * nd (cConst e1 : Kbar) (cConst e2) k ^ 1) •
        NullShiftDomain.curve (nd (cConst e1 : Kbar) (cConst e2) k) := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    funext μ
    simp only [ySoft, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pow_zero, pow_one]
    ring
  rw [hs, h0, h1, smul_zero, sub_zero]

theorem ySoft_zero (hh : 4 ≤ h) (e1 e2 o0 : Option (Fin h)) (k : Fin 6) (hk : sigE hh e1 e2 k = o0) :
    ySoft e1 e2 o0 k = 0 := by
  rw [ySoft, ← cConst_sigE hh e1 e2 k, hk, sub_self, zero_smul]

theorem B_ySoft (e1 e2 o0 : Option (Fin h)) (a b : Fin 6) :
    NullShiftDomain.B (ySoft e1 e2 o0 a) (ySoft e1 e2 o0 b) =
      ((cConst o0 : Kbar) - nd (cConst e1) (cConst e2) a) * ((cConst o0 : Kbar) - nd (cConst e1) (cConst e2) b) *
        (wt (cConst e1 : Kbar) (cConst e2) a * wt (cConst e1 : Kbar) (cConst e2) b *
          ((nd (cConst e1 : Kbar) (cConst e2) a + nd (cConst e1) (cConst e2) b) *
            (nd (cConst e1 : Kbar) (cConst e2) a - nd (cConst e1) (cConst e2) b) ^ 2)) := by
  rw [ySoft, ySoft, NullShiftDomain.B_smul_left, NullShiftDomain.B_smul_right, B_slot]
  ring

/-- Non-vanishing of the two-slot value at a soft-type point. -/
theorem B_ySoft_ne (hh : 4 ≤ h) (e1 e2 o0 : Option (Fin h)) (h1 : anchorIdx e1 = none)
    (h2 : anchorIdx e2 = none) (h12 : e1 ≠ e2) (a b : Fin 6) (hab : a ≠ b) (ha : sigE hh e1 e2 a ≠ o0)
    (hb : sigE hh e1 e2 b ≠ o0) : NullShiftDomain.B (ySoft e1 e2 o0 a) (ySoft e1 e2 o0 b) ≠ 0 := by
  have hσ := sigE_injective hh e1 e2 h1 h2 h12
  rw [B_ySoft, ← cConst_sigE hh e1 e2 a, ← cConst_sigE hh e1 e2 b]
  have hca : (cConst o0 : Kbar) - cConst (sigE hh e1 e2 a) ≠ 0 :=
    sub_ne_zero.mpr fun heq => ha (cConst_injective heq).symm
  have hcb : (cConst o0 : Kbar) - cConst (sigE hh e1 e2 b) ≠ 0 :=
    sub_ne_zero.mpr fun heq => hb (cConst_injective heq).symm
  have hsum : (cConst (sigE hh e1 e2 a) : Kbar) + cConst (sigE hh e1 e2 b) ≠ 0 := by
    simp only [cConst]
    have : ((optLabel (sigE hh e1 e2 a) + 1 + (optLabel (sigE hh e1 e2 b) + 1) : ℕ) : Kbar) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    push_cast at this
    exact this
  have hdiff : (cConst (sigE hh e1 e2 a) : Kbar) - cConst (sigE hh e1 e2 b) ≠ 0 :=
    sub_ne_zero.mpr fun heq => hab (hσ (cConst_injective heq))
  exact mul_ne_zero (mul_ne_zero hca hcb) (mul_ne_zero (mul_ne_zero (softPt_nodes e1 e2 h1 h2 h12 a)
    (softPt_nodes e1 e2 h1 h2 h12 b)) (mul_ne_zero hsum (pow_ne_zero 2 hdiff)))

/-- The channel sums of the soft momenta at a soft-type point. -/
theorem softTsum (hh : 4 ≤ h) (e1 e2 o0 : Option (Fin h)) (T : Finset ℕ) (h0 : 0 ∉ T) :
    ∑ j ∈ T, DiskShiftFamily.kOf (softMom (softPt hh e1 e2) cConst o0) j =
      ∑ k, if optLabel (sigE hh e1 e2 k) ∈ T then ySoft e1 e2 o0 k else 0 := by
  have hs : softMom (softPt hh e1 e2) cConst o0 = fun o =>
      ((cConst o0 : Kbar) - cConst o) • slotP (sigE hh e1 e2) (cConst e1 : Kbar) (cConst e2) o := rfl
  rw [hs, slot_Tsum (sigE hh e1 e2) (cConst e1 : Kbar) (cConst e2) (fun o => (cConst o0 : Kbar) - cConst o) T h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cConst_sigE hh e1 e2 k]
  rfl

theorem alpha_softPt_fun (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) :
    alpha (softPt hh e1 e2) = fun o => (cConst o : Kbar) * cramerDet (softPt hh e1 e2) :=
  funext (alpha_softPt hh e1 e2)

/-- **Soft hard factor at a soft-type point**, given a two-slot pattern. -/
theorem softHard_value_ne (hh : 4 ≤ h) (e1 e2 o0 : Option (Fin h)) (h1 : anchorIdx e1 = none)
    (h2 : anchorIdx e2 = none) (h12 : e1 ≠ e2) (T : Finset ℕ) (h0 : 0 ∉ T) (hT : optLabel o0 ∉ T)
    (hcard : (Finset.univ.filter (fun k => optLabel (sigE hh e1 e2 k) ∈ T)).card = 2 ∨
      (Finset.univ.filter (fun k => optLabel (sigE hh e1 e2 k) ∉ T ∧ sigE hh e1 e2 k ≠ o0)).card = 2) :
    softHardF NullShiftDomain.gram (softPt hh e1 e2) cConst o0 T ≠ 0 := by
  rw [softHardF, quad, toBilin_gram, softTsum hh e1 e2 o0 T h0]
  rcases hcard with hc | hc
  · obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hc
    have hp : ∀ k, optLabel (sigE hh e1 e2 k) ∈ T ↔ k = a ∨ k = b := by
      intro k
      have := congrArg (k ∈ ·) hS
      simpa using this
    have hpa := (hp a).mpr (Or.inl rfl)
    have hpb := (hp b).mpr (Or.inr rfl)
    rw [B_pattern _ (ySoft_null e1 e2 o0) (ySoft_sum e1 e2 o0) _ (fun k => sigE hh e1 e2 k ≠ o0) a b hab
      (Or.inl hp)]
    exact mul_ne_zero two_ne_zero (B_ySoft_ne hh e1 e2 o0 h1 h2 h12 a b hab
      (fun he => hT (he ▸ hpa)) (fun he => hT (he ▸ hpb)))
  · obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hc
    have hp : ∀ k, (¬ optLabel (sigE hh e1 e2 k) ∈ T ∧ sigE hh e1 e2 k ≠ o0) ↔ k = a ∨ k = b := by
      intro k
      have := congrArg (k ∈ ·) hS
      simpa using this
    have hpa := ((hp a).mpr (Or.inl rfl)).2
    have hpb := ((hp b).mpr (Or.inr rfl)).2
    rw [B_pattern _ (ySoft_null e1 e2 o0) (ySoft_sum e1 e2 o0) _ (fun k => sigE hh e1 e2 k ≠ o0) a b hab
      (Or.inr ⟨fun k _ hq => ySoft_zero hh e1 e2 o0 k (not_not.mp hq), hp⟩)]
    exact mul_ne_zero two_ne_zero (B_ySoft_ne hh e1 e2 o0 h1 h2 h12 a b hab hpa hpb)

/-- **Soft hard factor ∉ shell** from a two-slot pattern at a soft-type point. -/
theorem softHard_notMem_of (hh : 6 ≤ h) (e1 e2 o0 : Option (Fin h)) (h1 : anchorIdx e1 = none)
    (h2 : anchorIdx e2 = none) (h12 : e1 ≠ e2) (T : Finset ℕ) (h0 : 0 ∉ T) (hT : optLabel o0 ∉ T)
    (hcard : (Finset.univ.filter (fun k => optLabel (sigE (by omega) e1 e2 k) ∈ T)).card = 2 ∨
      (Finset.univ.filter (fun k => optLabel (sigE (by omega) e1 e2 k) ∉ T ∧
        sigE (by omega) e1 e2 k ≠ o0)).card = 2) :
    softHardPoly h o0 T ∉ shell h := by
  refine notMem_of_point (softPt (by omega) e1 e2) (softPt_null _ _ _ h1 h2 h12) (softPt_sum _ _ _) ?_
  rw [eval_softHardPoly, chartLeg_ptOf _ (softPt_sum _ _ _), alpha_softPt_fun, softHardF_mul]
  exact mul_ne_zero (pow_ne_zero 2 (det_softPt_ne _ _ _ h1 h2 h12))
    (softHard_value_ne _ e1 e2 o0 h1 h2 h12 T h0 hT hcard)

/-- **Soft mixed factor at a soft-type point without the parent** (mode H). -/
theorem softMixedH_notMem_of (hh : 6 ≤ h) (e1 e2 : Option (Fin h)) (h1 : anchorIdx e1 = none)
    (h2 : anchorIdx e2 = none) (h12 : e1 ≠ e2) (hn1 : e1 ≠ none) (hn2 : e2 ≠ none) (i : Fin h)
    (J : Finset ℕ) (h0 : 0 ∉ J) (hJ : i.val + 1 ∉ J)
    (hcard : (Finset.univ.filter (fun k => optLabel (sigE (by omega) e1 e2 k) ∈ J)).card = 2 ∨
      (Finset.univ.filter (fun k => optLabel (sigE (by omega) e1 e2 k) ∉ J ∧
        sigE (by omega) e1 e2 k ≠ some i)).card = 2) :
    softMixedPoly h i J ∉ shell h := by
  have hσ := sigE_injective (by omega) e1 e2 h1 h2 h12
  have hnone : softPt (by omega) e1 e2 none = 0 := by
    refine slotP_off _ _ _ none fun k hk => ?_
    by_cases hk4 : k.val < 4
    · rw [sigE_anchor _ e1 e2 k hk4] at hk
      exact Option.some_ne_none _ hk
    · simp only [sigE, dif_neg hk4] at hk
      split_ifs at hk
      · exact hn1 hk
      · exact hn2 hk
  refine notMem_of_point (softPt (by omega) e1 e2) (softPt_null _ _ _ h1 h2 h12) (softPt_sum _ _ _) ?_
  rw [eval_softMixedPoly, chartLeg_ptOf _ (softPt_sum _ _ _), alpha_softPt_fun, softMixedF_mul]
  refine mul_ne_zero (pow_ne_zero 2 (det_softPt_ne _ _ _ h1 h2 h12)) ?_
  have hm : softMom (softPt (by omega) e1 e2) cConst (some i) none = 0 := by
    simp only [softMom, hnone, smul_zero]
  rw [softMixedF, hm, add_zero, quad, toBilin_gram, NullShiftDomain.B_smul_left, NullShiftDomain.B_smul_right]
  refine mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero ?_)
  have := softHard_value_ne (by omega) e1 e2 (some i) h1 h2 h12 J h0 (by simpa [optLabel] using hJ) hcard
  rwa [softHardF, quad, toBilin_gram] at this

/-- **Soft mixed factor at a soft-type point with the parent at slot 5** (mode N). -/
theorem softMixedN_notMem_of (hh : 6 ≤ h) (e1 : Option (Fin h)) (h1 : anchorIdx e1 = none)
    (hn1 : e1 ≠ none) (i : Fin h) (J : Finset ℕ) (h0 : 0 ∉ J) (hJ : i.val + 1 ∉ J)
    (hcard : (Finset.univ.filter (fun k => optLabel (sigE (by omega) e1 none k) ∈ J)).card = 1 ∨
      (Finset.univ.filter (fun k => optLabel (sigE (by omega) e1 none k) ∉ J ∧
        sigE (by omega) e1 none k ≠ some i)).card = 2) :
    softMixedPoly h i J ∉ shell h := by
  have h2 : anchorIdx (none : Option (Fin h)) = none := rfl
  have h12 : e1 ≠ none := hn1
  have hσ := sigE_injective (by omega) e1 none h1 h2 h12
  have h5 : sigE (by omega : 4 ≤ h) e1 none 5 = none := sigE_five _ _ _
  have hnone : softPt (by omega) e1 none none =
      wt (cConst e1 : Kbar) (cConst (none : Option (Fin h))) 5 •
      NullShiftDomain.curve (nd (cConst e1 : Kbar) (cConst (none : Option (Fin h))) 5) := by
    have hs := slotP_at (sigE (by omega : 4 ≤ h) e1 none) hσ (cConst e1 : Kbar) (cConst (none : Option (Fin h))) 5
    rw [h5] at hs
    exact hs
  refine notMem_of_point (softPt (by omega) e1 none) (softPt_null _ _ _ h1 h2 h12) (softPt_sum _ _ _) ?_
  rw [eval_softMixedPoly, chartLeg_ptOf _ (softPt_sum _ _ _), alpha_softPt_fun, softMixedF_mul]
  refine mul_ne_zero (pow_ne_zero 2 (det_softPt_ne _ _ _ h1 h2 h12)) ?_
  have hm : softMom (softPt (by omega) e1 none) cConst (some i) none = ySoft e1 none (some i) 5 := by
    rw [softMom, hnone, ySoft, ← cConst_sigE (by omega : 4 ≤ h) e1 none 5, h5]
  have hp5 : ¬ optLabel (sigE (by omega : 4 ≤ h) e1 none 5) ∈ J := by
    rw [h5]
    exact h0
  have hq5 : sigE (by omega : 4 ≤ h) e1 none 5 ≠ some i := by
    rw [h5]
    simp
  rw [softMixedF, hm, softTsum _ e1 none (some i) J h0, quad, toBilin_gram]
  have hJ' : optLabel (some i) ∉ J := by simpa [optLabel] using hJ
  rcases hcard with hc | hc
  · obtain ⟨a, hS⟩ := Finset.card_eq_one.mp hc
    have hp : ∀ k, optLabel (sigE (by omega : 4 ≤ h) e1 none k) ∈ J ↔ k = a := by
      intro k
      have := congrArg (k ∈ ·) hS
      simpa using this
    have hpa := (hp a).mpr rfl
    have ha5 : a ≠ 5 := fun he => hp5 (he ▸ hpa)
    rw [B_patternN _ (ySoft_null e1 none (some i)) (ySoft_sum e1 none (some i)) _
      (fun k => sigE (by omega : 4 ≤ h) e1 none k ≠ some i) a 5 ha5 (Or.inl hp)]
    exact mul_ne_zero (by norm_num) (B_ySoft_ne _ e1 none (some i) h1 h2 h12 a 5 ha5
      (fun he => hJ' (he ▸ hpa)) hq5)
  · obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hc
    have hp : ∀ k, (¬ optLabel (sigE (by omega : 4 ≤ h) e1 none k) ∈ J ∧
        sigE (by omega : 4 ≤ h) e1 none k ≠ some i) ↔ k = a ∨ k = b := by
      intro k
      have := congrArg (k ∈ ·) hS
      simpa using this
    have h5S := (hp 5).mp ⟨hp5, hq5⟩
    obtain ⟨r, hr5, hpr⟩ : ∃ r : Fin 6, r ≠ 5 ∧ ∀ k, (¬ optLabel (sigE (by omega : 4 ≤ h) e1 none k) ∈ J ∧
        sigE (by omega : 4 ≤ h) e1 none k ≠ some i) ↔ k = r ∨ k = 5 := by
      rcases h5S with h5a | h5b
      · refine ⟨b, fun hb => hab (h5a.symm.trans hb.symm), fun k => ?_⟩
        rw [hp k, ← h5a]
        exact or_comm
      · exact ⟨a, fun ha => hab (ha.trans h5b), fun k => by rw [hp k, ← h5b]⟩
    have hqr := ((hpr r).mpr (Or.inl rfl)).2
    rw [B_patternN _ (ySoft_null e1 none (some i)) (ySoft_sum e1 none (some i)) _
      (fun k => sigE (by omega : 4 ≤ h) e1 none k ≠ some i) r 5 hr5
      (Or.inr ⟨fun k _ hq => ySoft_zero _ e1 none (some i) k (not_not.mp hq), hpr⟩)]
    exact mul_ne_zero (by norm_num) (B_ySoft_ne _ e1 none (some i) h1 h2 h12 r 5 hr5 hqr hq5)

end

/-! ## BK5 (9): counting slots and labels -/

section

variable {h : ℕ}

/-- Number of anchors whose 029 label lies in `T`. -/
def nAnc (T : Finset ℕ) : ℕ := ∑ t : Fin 4, if t.val + 1 ∈ T then 1 else 0

theorem nAnc_le (T : Finset ℕ) : nAnc T ≤ 4 := by
  unfold nAnc
  calc (∑ t : Fin 4, if t.val + 1 ∈ T then 1 else 0) ≤ ∑ _t : Fin 4, 1 :=
        Finset.sum_le_sum fun t _ => by split_ifs <;> omega
    _ = 4 := by simp

/-- Number of anchors off `T` and different from `o0`. -/
def nOff (hh : 4 ≤ h) (o0 : Option (Fin h)) (T : Finset ℕ) : ℕ :=
  ∑ t : Fin 4, if t.val + 1 ∉ T ∧ some (⟨t.val, by omega⟩ : Fin h) ≠ o0 then 1 else 0

theorem nAnc_nOff (hh : 4 ≤ h) (o0 : Option (Fin h)) (T : Finset ℕ) (hT : optLabel o0 ∉ T) :
    nAnc T + nOff hh o0 T + (if anchorIdx o0 = none then 0 else 1) = 4 := by
  have hpt : ∀ t : Fin 4, (if t.val + 1 ∈ T then 1 else 0) +
      (if t.val + 1 ∉ T ∧ some (⟨t.val, by omega⟩ : Fin h) ≠ o0 then 1 else 0) +
      (if anchorIdx o0 = some t then 1 else 0) = 1 := by
    intro t
    have hiff := anchorIdx_some_iff hh o0 t
    by_cases h1 : t.val + 1 ∈ T
    · have h3 : anchorIdx o0 ≠ some t := by
        intro h3
        rw [hiff.mp h3] at hT
        exact hT h1
      simp [h1, h3]
    · by_cases h3 : anchorIdx o0 = some t
      · have h4 := hiff.mp h3
        rw [if_neg h1, if_neg (fun hc => hc.2 h4.symm), if_pos h3]
      · have h4 : some (⟨t.val, by omega⟩ : Fin h) ≠ o0 := fun h4 => h3 (hiff.mpr h4.symm)
        simp [h1, h3, h4]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 4))) rfl fun t _ => hpt t
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hd : (∑ t : Fin 4, if anchorIdx o0 = some t then 1 else 0) =
      if anchorIdx o0 = none then 0 else 1 := by
    rcases anchorIdx o0 with _ | s
    · simp
    · simp
  rw [hd] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  unfold nAnc nOff
  exact hsum

theorem cardA_eq (hh : 4 ≤ h) (e1 e2 : Option (Fin h)) (T : Finset ℕ) :
    (Finset.univ.filter (fun k => optLabel (sigE hh e1 e2 k) ∈ T)).card =
      nAnc T + (if optLabel e1 ∈ T then 1 else 0) + (if optLabel e2 ∈ T then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_six, nAnc, Fin.sum_univ_four]
  simp [sigE, optLabel]
  ring_nf

theorem cardB_eq (hh : 4 ≤ h) (e1 e2 o0 : Option (Fin h)) (T : Finset ℕ) :
    (Finset.univ.filter (fun k => optLabel (sigE hh e1 e2 k) ∉ T ∧ sigE hh e1 e2 k ≠ o0)).card =
      nOff hh o0 T + (if optLabel e1 ∉ T ∧ e1 ≠ o0 then 1 else 0) +
        (if optLabel e2 ∉ T ∧ e2 ≠ o0 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_six, nOff, Fin.sum_univ_four]
  simp [sigE, optLabel]
  ring_nf

theorem count_split (hh : 4 ≤ h) (P : Option (Fin h) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (∑ t : Fin 4, if P (some (⟨t.val, by omega⟩ : Fin h)) then 1 else 0) +
      (Finset.univ.filter (fun o => anchorIdx o = none ∧ P o)).card := by
  rw [Finset.card_filter, Finset.card_filter, sum_split hh]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h1 : anchorIdx o = none <;> by_cases h2 : P o <;> simp [h1, h2]

/-- Non-anchor labels in `T`. -/
theorem card_NI (hh : 4 ≤ h) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 h) :
    (Finset.univ.filter (fun o : Option (Fin h) => anchorIdx o = none ∧ optLabel o ∈ T)).card + nAnc T =
      T.card := by
  have h1 := count_split hh (fun o => optLabel o ∈ T)
  rw [card_in T hT] at h1
  have h2 : (∑ t : Fin 4, if optLabel (some (⟨t.val, by omega⟩ : Fin h)) ∈ T then 1 else 0) = nAnc T := rfl
  rw [h2] at h1
  omega

/-- Non-anchor hard labels outside `T`. -/
theorem card_NOH (hh : 4 ≤ h) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 h) :
    (Finset.univ.filter (fun o : Option (Fin h) => o ≠ none ∧ anchorIdx o = none ∧ optLabel o ∉ T)).card +
      T.card + 4 = h + nAnc T := by
  have h0 : 0 ∉ T := fun h0 => by
    have := Finset.mem_Icc.mp (hT h0)
    omega
  have h1 := count_split hh (fun o => optLabel o ∉ T)
  beta_reduce at h1
  rw [card_out T hT] at h1
  have h2' : (∑ t : Fin 4, if optLabel (some (⟨t.val, by omega⟩ : Fin h)) ∉ T then 1 else 0) = 4 - nAnc T := by
    have hle := nAnc_le T
    rw [eq_tsub_iff_add_eq_of_le hle]
    unfold nAnc
    rw [← Finset.sum_add_distrib]
    have : ∀ t : Fin 4, ((if optLabel (some (⟨t.val, by omega⟩ : Fin h)) ∉ T then 1 else 0) +
        if t.val + 1 ∈ T then 1 else 0) = 1 := by
      intro t
      by_cases ht : t.val + 1 ∈ T
      · simp [optLabel, ht]
      · simp [optLabel, ht]
    rw [Finset.sum_congr rfl fun t _ => this t]
    simp
  have he : Finset.univ.filter (fun o : Option (Fin h) => o ≠ none ∧ anchorIdx o = none ∧ optLabel o ∉ T) =
      (Finset.univ.filter (fun o : Option (Fin h) => anchorIdx o = none ∧ optLabel o ∉ T)).erase none := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  have hmem : none ∈ Finset.univ.filter (fun o : Option (Fin h) => anchorIdx o = none ∧ optLabel o ∉ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h0⟩
  rw [h2'] at h1
  rw [he, Finset.card_erase_of_mem hmem]
  have hnA := nAnc_le T
  have hcT : T.card ≤ h := by
    have := Finset.card_le_card hT
    simpa using this
  have hpos := Finset.card_pos.mpr ⟨none, hmem⟩
  omega

theorem mem_NI {T : Finset ℕ} {o : Option (Fin h)} :
    o ∈ Finset.univ.filter (fun o : Option (Fin h) => anchorIdx o = none ∧ optLabel o ∈ T) ↔
      anchorIdx o = none ∧ optLabel o ∈ T := by
  simp

theorem mem_NOH {T : Finset ℕ} {o : Option (Fin h)} :
    o ∈ Finset.univ.filter (fun o : Option (Fin h) => o ≠ none ∧ anchorIdx o = none ∧ optLabel o ∉ T) ↔
      o ≠ none ∧ anchorIdx o = none ∧ optLabel o ∉ T := by
  simp

theorem ne_none_of_mem {T : Finset ℕ} (h0 : 0 ∉ T) {o : Option (Fin h)} (ho : optLabel o ∈ T) : o ≠ none := by
  rintro rfl
  exact h0 ho

end

/-! ## BK5 (10): label existence from counts -/

section

variable {h : ℕ}

theorem ex_NI1 (hh : 4 ≤ h) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 h) (hc : nAnc T < T.card) :
    ∃ x : Option (Fin h), anchorIdx x = none ∧ optLabel x ∈ T := by
  have h1 := card_NI hh T hT
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter
    (fun o : Option (Fin h) => anchorIdx o = none ∧ optLabel o ∈ T)).card by omega)
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

theorem ex_NI2 (hh : 4 ≤ h) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 h) (hc : nAnc T + 2 ≤ T.card) :
    ∃ x1 x2 : Option (Fin h), x1 ≠ x2 ∧ (anchorIdx x1 = none ∧ optLabel x1 ∈ T) ∧
      (anchorIdx x2 = none ∧ optLabel x2 ∈ T) := by
  have h1 := card_NI hh T hT
  obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ.filter
    (fun o : Option (Fin h) => anchorIdx o = none ∧ optLabel o ∈ T)).card by omega)
  exact ⟨x1, x2, hx12, (Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2⟩

theorem ex_NOH1 (hh : 4 ≤ h) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 h) (hc : T.card + 5 ≤ h + nAnc T) :
    ∃ y : Option (Fin h), y ≠ none ∧ anchorIdx y = none ∧ optLabel y ∉ T := by
  have h1 := card_NOH hh T hT
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter
    (fun o : Option (Fin h) => o ≠ none ∧ anchorIdx o = none ∧ optLabel o ∉ T)).card by omega)
  exact ⟨y, (Finset.mem_filter.mp hy).2⟩

theorem ex_NOH2 (hh : 4 ≤ h) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 h) (hc : T.card + 6 ≤ h + nAnc T) :
    ∃ y1 y2 : Option (Fin h), y1 ≠ y2 ∧ (y1 ≠ none ∧ anchorIdx y1 = none ∧ optLabel y1 ∉ T) ∧
      (y2 ≠ none ∧ anchorIdx y2 = none ∧ optLabel y2 ∉ T) := by
  have h1 := card_NOH hh T hT
  obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ.filter
    (fun o : Option (Fin h) => o ≠ none ∧ anchorIdx o = none ∧ optLabel o ∉ T)).card by omega)
  exact ⟨y1, y2, hy12, (Finset.mem_filter.mp hy1).2, (Finset.mem_filter.mp hy2).2⟩

theorem ex_NOH_ne (hh : 4 ≤ h) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 h) (hc : T.card + 6 ≤ h + nAnc T)
    (o0 : Option (Fin h)) : ∃ y : Option (Fin h), y ≠ o0 ∧ y ≠ none ∧ anchorIdx y = none ∧ optLabel y ∉ T := by
  have h1 := card_NOH hh T hT
  obtain ⟨y, hy, hyo⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ.filter
    (fun o : Option (Fin h) => o ≠ none ∧ anchorIdx o = none ∧ optLabel o ∉ T)).card by omega) o0
  exact ⟨y, hyo, (Finset.mem_filter.mp hy).2⟩

theorem ne_of_anchorIdx {x y : Option (Fin h)} (hx : anchorIdx x = none) (hy : anchorIdx y ≠ none) : x ≠ y := by
  rintro rfl
  exact hy hx

end

/-! ## BK5 (11): the soft classes, all `h ≥ 6` -/

section

/-- **BK5 (soft hard factors), all `h ≥ 6`.** -/
theorem softHard_notMem (h : ℕ) (hh : 6 ≤ h) (o0 : Option (Fin h)) (T : Finset ℕ) (hT : SoftIdx h o0 T) :
    softHardPoly h o0 T ∉ shell h := by
  obtain ⟨hTs, hTo, h2, hle⟩ := hT
  have h4 : 4 ≤ h := by omega
  have h0 : 0 ∉ T := fun h0 => by
    have := Finset.mem_Icc.mp (hTs h0)
    omega
  have hNI := card_NI h4 T hTs
  have hNOH := card_NOH h4 T hTs
  have hrel := nAnc_nOff h4 o0 T hTo
  have hnA := nAnc_le T
  have hnone : anchorIdx (none : Option (Fin h)) = none := rfl
  have hnoneT : optLabel (none : Option (Fin h)) ∉ T := h0
  have h5 : anchorIdx (some (⟨4, by omega⟩ : Fin h)) = none := by simp [anchorIdx]
  have h5n : (some (⟨4, by omega⟩ : Fin h)) ≠ none := by simp
  rcases (by omega : nAnc T = 0 ∨ nAnc T = 1 ∨ nAnc T = 2 ∨ nAnc T = 3 ∨ nAnc T = 4) with hn | hn | hn | hn | hn
  · obtain ⟨x1, x2, hx12, ⟨hx1, hx1T⟩, ⟨hx2, hx2T⟩⟩ := ex_NI2 h4 T hTs (by omega)
    refine softHard_notMem_of hh x1 x2 o0 hx1 hx2 hx12 T h0 hTo (Or.inl ?_)
    rw [cardA_eq]
    simp [hx1T, hx2T, hn]
  · obtain ⟨x, hx, hxT⟩ := ex_NI1 h4 T hTs (by omega)
    refine softHard_notMem_of hh x none o0 hx hnone (ne_none_of_mem h0 hxT) T h0 hTo (Or.inl ?_)
    rw [cardA_eq]
    simp [hxT, hnoneT, hn]
  · by_cases hA : o0 ≠ none ∧ anchorIdx o0 = none
    · refine softHard_notMem_of hh o0 none o0 hA.2 hnone hA.1 T h0 hTo (Or.inl ?_)
      rw [cardA_eq]
      simp [hTo, hnoneT, hn]
    · by_cases h5T : optLabel (some (⟨4, by omega⟩ : Fin h)) ∈ T
      · refine softHard_notMem_of hh _ none o0 h5 hnone h5n T h0 hTo (Or.inr ?_)
        rw [cardB_eq]
        by_cases hon : o0 = none
        · subst hon
          simp only [hnone, if_true] at hrel
          simp [h5T, hn]
          omega
        · have hanc : anchorIdx o0 ≠ none := fun ha => hA ⟨hon, ha⟩
          simp only [hanc, if_false] at hrel
          simp [h5T, hnoneT, Ne.symm hon]
          omega
      · refine softHard_notMem_of hh _ none o0 h5 hnone h5n T h0 hTo (Or.inl ?_)
        rw [cardA_eq]
        simp [h5T, hnoneT, hn]
  · by_cases hA : o0 ≠ none ∧ anchorIdx o0 = none
    · refine softHard_notMem_of hh o0 none o0 hA.2 hnone hA.1 T h0 hTo (Or.inr ?_)
      rw [cardB_eq]
      simp only [hA.2, if_true] at hrel
      simp [hnoneT, Ne.symm hA.1]
      omega
    · obtain ⟨y, hyn, hy, hyT⟩ := ex_NOH1 h4 T hTs (by omega)
      refine softHard_notMem_of hh y none o0 hy hnone hyn T h0 hTo (Or.inr ?_)
      rw [cardB_eq]
      by_cases hon : o0 = none
      · subst hon
        simp only [hnone, if_true] at hrel
        simp [hyT, hyn]
        omega
      · have hanc : anchorIdx o0 ≠ none := fun ha => hA ⟨hon, ha⟩
        simp only [hanc, if_false] at hrel
        simp [hyT, hnoneT, ne_of_anchorIdx hy hanc, Ne.symm hon]
        omega
  · have hanc : anchorIdx o0 = none := by
      by_contra hc
      simp only [hc, if_false] at hrel
      omega
    simp only [hanc, if_true] at hrel
    by_cases hon : o0 = none
    · subst hon
      obtain ⟨y1, y2, hy12, ⟨hy1n, hy1, hy1T⟩, ⟨hy2n, hy2, hy2T⟩⟩ := ex_NOH2 h4 T hTs (by omega)
      refine softHard_notMem_of hh y1 y2 none hy1 hy2 hy12 T h0 hTo (Or.inr ?_)
      rw [cardB_eq]
      simp [hy1T, hy2T, hy1n, hy2n]
      omega
    · obtain ⟨y, hyo, hyn, hy, hyT⟩ := ex_NOH_ne h4 T hTs (by omega) o0
      refine softHard_notMem_of hh y none o0 hy hnone hyn T h0 hTo (Or.inr ?_)
      rw [cardB_eq]
      simp [hyT, hyo, hnoneT, Ne.symm hon]
      omega

/-- **BK5 (soft mixed factors), all `h ≥ 6`.** -/
theorem softMixed_notMem (h : ℕ) (hh : 6 ≤ h) (i : Fin h) (J : Finset ℕ) (hJ : SoftMixIdx h i J) :
    softMixedPoly h i J ∉ shell h := by
  obtain ⟨hJs, hJi, h1, hle⟩ := hJ
  have h4 : 4 ≤ h := by omega
  have h0 : 0 ∉ J := fun h0 => by
    have := Finset.mem_Icc.mp (hJs h0)
    omega
  have hJo : optLabel (some i) ∉ J := hJi
  have hNI := card_NI h4 J hJs
  have hNOH := card_NOH h4 J hJs
  have hrel := nAnc_nOff h4 (some i) J hJo
  have hnA := nAnc_le J
  have hnone : anchorIdx (none : Option (Fin h)) = none := rfl
  have hnoneJ : optLabel (none : Option (Fin h)) ∉ J := h0
  have hin : (some i : Option (Fin h)) ≠ none := by simp
  rcases (by omega : nAnc J = 0 ∨ nAnc J = 1 ∨ nAnc J = 2 ∨ nAnc J = 3 ∨ nAnc J = 4) with hn | hn | hn | hn | hn
  · obtain ⟨x, hx, hxJ⟩ := ex_NI1 h4 J hJs (by omega)
    refine softMixedN_notMem_of hh x hx (ne_none_of_mem h0 hxJ) i J h0 hJi (Or.inl ?_)
    rw [cardA_eq]
    simp [hxJ, hnoneJ, hn]
  · by_cases hA : anchorIdx (some i) = none
    · refine softMixedN_notMem_of hh (some i) hA hin i J h0 hJi (Or.inl ?_)
      rw [cardA_eq]
      simp [hJo, hnoneJ, hn]
    · by_cases hc : J.card + 5 ≤ h + nAnc J
      · obtain ⟨y, hyn, hy, hyJ⟩ := ex_NOH1 h4 J hJs hc
        refine softMixedN_notMem_of hh y hy hyn i J h0 hJi (Or.inl ?_)
        rw [cardA_eq]
        simp [hyJ, hnoneJ, hn]
      · obtain ⟨x1, x2, hx12, ⟨hx1, hx1J⟩, ⟨hx2, hx2J⟩⟩ := ex_NI2 h4 J hJs (by omega)
        refine softMixedH_notMem_of hh x1 x2 hx1 hx2 hx12 (ne_none_of_mem h0 hx1J) (ne_none_of_mem h0 hx2J)
          i J h0 hJi (Or.inr ?_)
        rw [cardB_eq]
        simp only [hA, if_false] at hrel
        simp [hx1J, hx2J]
        omega
  · by_cases hc : J.card + 6 ≤ h + nAnc J
    · obtain ⟨y1, y2, hy12, ⟨hy1n, hy1, hy1J⟩, ⟨hy2n, hy2, hy2J⟩⟩ := ex_NOH2 h4 J hJs hc
      refine softMixedH_notMem_of hh y1 y2 hy1 hy2 hy12 hy1n hy2n i J h0 hJi (Or.inl ?_)
      rw [cardA_eq]
      simp [hy1J, hy2J, hn]
    · obtain ⟨x, hx, hxJ⟩ := ex_NI1 h4 J hJs (by omega)
      have hxi : x ≠ some i := fun he => hJo (he ▸ hxJ)
      by_cases hA : anchorIdx (some i) = none
      · refine softMixedH_notMem_of hh (some i) x hA hx (Ne.symm hxi) hin (ne_none_of_mem h0 hxJ)
          i J h0 hJi (Or.inr ?_)
        rw [cardB_eq]
        simp only [hA, if_true] at hrel
        simp [hJo, hxJ]
        omega
      · refine softMixedN_notMem_of hh x hx (ne_none_of_mem h0 hxJ) i J h0 hJi (Or.inr ?_)
        rw [cardB_eq]
        simp only [hA, if_false] at hrel
        simp [hxJ, hnoneJ]
        omega
  · by_cases hA : anchorIdx (some i) = none
    · refine softMixedN_notMem_of hh (some i) hA hin i J h0 hJi (Or.inr ?_)
      rw [cardB_eq]
      simp only [hA, if_true] at hrel
      simp [hJo, hnoneJ]
      omega
    · obtain ⟨y, hyn, hy, hyJ⟩ := ex_NOH1 h4 J hJs (by omega)
      refine softMixedN_notMem_of hh y hy hyn i J h0 hJi (Or.inr ?_)
      rw [cardB_eq]
      simp only [hA, if_false] at hrel
      simp [hyJ, hnoneJ, ne_of_anchorIdx hy hA]
      omega
  · have hA : anchorIdx (some i) = none := by
      by_contra hc
      simp only [hc, if_false] at hrel
      omega
    simp only [hA, if_true] at hrel
    obtain ⟨y, hyo, hyn, hy, hyJ⟩ := ex_NOH_ne h4 J hJs (by omega) (some i)
    refine softMixedN_notMem_of hh y hy hyn i J h0 hJi (Or.inr ?_)
    rw [cardB_eq]
    simp [hyJ, hyo, hnoneJ]
    omega

end

/-! ## BK5 (12): the chart, all even `h ≥ 6` -/

/-- **The four-dimensional chart for every degree-four contact representative** (all even `h ≥ 6`): BK4 with every
factor class discharged by BK5.  The only non-kinematic hypotheses are those of `OpenFourDChart` itself. -/
theorem fourDChart_all (h : ℕ) (hh : 6 ≤ h) (he : Even h) (pc : MQ h) (hdeg : pc.totalDegree ≤ 4)
    (hrep : ContactRep.{0, 0} h pc) : FourDChart h pc :=
  fourDChart_of_classes h hh he pc hdeg hrep (det_notMem h hh) (coeff_notMem h hh)
    (fun o o' hne _ => diff_notMem h hh o o' hne) (pair_notMem h hh) (baseHard_notMem h hh)
    (baseMixed_notMem h hh) (softHard_notMem h hh) (softMixed_notMem h hh)

/-- **C4 of the end-game frame** (262 `OpenFourDChart`), proved from the frozen inputs (262/227/253/235 and the
004/009 shell geometry).  Theorem 1 of the paper remains OPEN: the other named statement of 262,
`OpenPolynomialContact` (C3), is not addressed here. -/
theorem openFourDChart : OpenFourDChart :=
  fun h hh he pc hdeg hrep => fourDChart_all h hh he pc hdeg hrep

end

end YMEYM.FourDChart268
