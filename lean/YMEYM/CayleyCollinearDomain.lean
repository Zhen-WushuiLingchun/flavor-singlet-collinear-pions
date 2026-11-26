import YMEYM.CayleyRerootEndpoint

/-!
# The positional regular domain of the collinear double-soft family

`PositionalDomain G Q l M r` is the open domain of the paper/web proof, stated on *positions* of
the word `w = word l M r = (hardWord l M r).map some ++ [none]` (`R = |hardWord l M r|` hard legs):

* (D1) every consecutive positional interval `(w.drop s).take d` with `d` odd, `3 ≤ d ≤ R − 1`,
  `s + d ≤ R + 1`, **except exactly** `(s, d) = (0, R−1)` and `(1, R−1)`, has nonzero endpoint norm
  `prop (Matrix.toBilin' G) (interval.map endpoint)`;
* (D2) `G(h₁(0), Q) ≠ 0` and `G(h_R(0), Q) ≠ 0`.

Repeated momentum values are not merged: intervals are indexed by `(s, d)`, not by their values.
The two excluded intervals are the order-`X` poles `D_L`, `D_R`; they are not required to be units.

This file: the domain, the bridge from endpoint norms to Laurent propagators
(`prop_ne_zero_of_endpoint`), the infix/position dictionary, and the two exceptional Laurent
propagators `D_L = 2X·G(h_R(X), Q)`, `D_R = 2X·G(h₁(X), Q)` (`left_pole_eq`, `left_pole_ne_zero`,
`right_pole_eq`, `right_pole_ne_zero`).
-/

set_option autoImplicit false

namespace YMEYM.CayleyCollinearDomain

open YMEYM.CayleyTrees YMEYM.ChiralSoftRegular YMEYM.CayleyCollinearInterpolation

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The positional domain -/

/-- The paper's positional regular domain (D1)+(D2) for the word `word l M r`, with
`R = (hardWord l M r).length` hard legs. -/
structure PositionalDomain (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) : Prop where
  interval : ∀ s d : ℕ, d % 2 = 1 → 3 ≤ d → d + 1 ≤ (hardWord l M r).length →
    s + d ≤ (hardWord l M r).length + 1 →
    ¬ (s = 0 ∧ d + 1 = (hardWord l M r).length) →
    ¬ (s = 1 ∧ d + 1 = (hardWord l M r).length) →
    prop (Matrix.toBilin' G) ((((word l M r).drop s).take d).map endpoint) ≠ 0
  left : Matrix.toBilin' G (atZero l) Q ≠ 0
  right : Matrix.toBilin' G (atZero r) Q ≠ 0

/-! ### Dictionary: endpoint words, Laurent propagators, infixes -/

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem hardWord_length (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) : (hardWord l M r).length = M.length + 2 := by
  simp [hardWord]

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem word_length (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) : (word l M r).length = M.length + 3 := by
  simp [word, hardWord]

omit [Fintype ι] [DecidableEq ι] in
theorem atZero_zero : atZero (0 : ι → PowerSeries K) = 0 := by
  funext i; simp [atZero]

omit [Fintype ι] [DecidableEq ι] in
theorem lift_zero : lift (0 : ι → PowerSeries K) = 0 := by
  funext i; simp [lift]

omit [Fintype ι] [DecidableEq ι] in
/-- The endpoint values of the label word are the constant terms of the series word `H ++ [0]`. -/
theorem word_map_endpoint (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) :
    (word l M r).map endpoint = (hardWord l M r ++ [0]).map atZero := by
  simp only [word, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    endpoint, atZero_zero]

theorem inclusion_injective : Function.Injective (inclusion : PowerSeries K →+* LaurentSeries K) :=
  HahnSeries.ofPowerSeries_injective

/-- A series word whose endpoint norm is nonzero has a nonzero Laurent propagator. -/
theorem prop_ne_zero_of_endpoint (G : Matrix ι ι K) (v : List (ι → PowerSeries K))
    (h : prop (Matrix.toBilin' G) (v.map atZero) ≠ 0) :
    prop (metric G) (v.map lift) ≠ 0 := by
  rw [prop_lift]
  intro h0
  apply h
  have h1 : seriesMetric G v.sum v.sum = 0 := by
    apply inclusion_injective
    rw [h0, map_zero]
  have h2 := congrArg PowerSeries.constantCoeff h1
  rw [metric_zero, map_zero] at h2
  simpa [prop, total, zero_sum] using h2

theorem drop_take_isInfix {α : Type*} (w : List α) (s d : ℕ) : (w.drop s).take d <:+: w :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- Infixes are exactly the positional intervals `(w.drop s).take d`. -/
theorem isInfix_iff_drop_take {α : Type*} (u w : List α) :
    u <:+: w ↔ ∃ s, s + u.length ≤ w.length ∧ u = (w.drop s).take u.length := by
  constructor
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, by simp, ?_⟩
    rw [List.append_assoc, List.drop_left, List.take_left]
  · rintro ⟨s, -, h⟩
    rw [h]
    exact drop_take_isInfix w s _

/-! ### The two exceptional Laurent propagators -/

/-- The constant vector `C ∘ Q`. -/
noncomputable def cQ (Q : ι → K) : ι → PowerSeries K := fun i => PowerSeries.C (Q i)

omit [Fintype ι] [DecidableEq ι] in
theorem parent_eq_smul (Q : ι → K) : parent Q = (PowerSeries.X : PowerSeries K) • cQ Q := by
  funext i
  simp [parent, soft, cQ, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem atZero_cQ (Q : ι → K) : atZero (cQ Q) = Q := by
  funext i; simp [atZero, cQ]

theorem seriesMetric_comm (G : Matrix ι ι K) (hG : ∀ i j, G i j = G j i)
    (u v : ι → PowerSeries K) : seriesMetric G u v = seriesMetric G v u := by
  simp only [seriesMetric, Matrix.toBilin'_apply, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hG j i]; ring

theorem seriesMetric_cQ_ne_zero (G : Matrix ι ι K) (Q : ι → K) (h : ι → PowerSeries K)
    (hD : Matrix.toBilin' G (atZero h) Q ≠ 0) : seriesMetric G h (cQ Q) ≠ 0 := by
  intro h0
  apply hD
  have := congrArg PowerSeries.constantCoeff h0
  rwa [metric_zero, atZero_cQ, map_zero] at this

/-- The parent contributes `2X·G(h, Q)` to the norm of `h + P` for a null `h`. -/
theorem seriesMetric_add_parent (G : Matrix ι ι K) (hG : ∀ i j, G i j = G j i) (Q : ι → K)
    (h : ι → PowerSeries K) (hh : seriesMetric G h h = 0) (hQ : Matrix.toBilin' G Q Q = 0) :
    seriesMetric G (h + parent Q) (h + parent Q) =
      2 * PowerSeries.X * seriesMetric G h (cQ Q) := by
  have hcc : seriesMetric G (cQ Q) (cQ Q) = 0 := by
    calc seriesMetric G (cQ Q) (cQ Q) = PowerSeries.C (Matrix.toBilin' G Q Q) := by
          simp [seriesMetric, cQ, Matrix.toBilin'_apply]
      _ = 0 := by rw [hQ, map_zero]
  rw [parent_eq_smul]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hh, hcc,
    mul_zero]
  rw [seriesMetric_comm G hG (cQ Q) h]
  ring

theorem two_ne_zero' [CharZero K] : (2 : PowerSeries K) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  rw [map_ofNat, map_zero] at this
  exact two_ne_zero this

/-- `D_L = prop ((l :: M).map lift) = inclusion (2X·G(r(X), Q))` under conservation. -/
theorem left_pole_eq (G : Matrix ι ι K) (hG : ∀ i j, G i j = G j i) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (hcons : (hardWord l M r).sum + parent Q = 0)
    (hr : seriesMetric G r r = 0) (hQ : Matrix.toBilin' G Q Q = 0) :
    prop (metric G) ((l :: M).map lift) =
      inclusion (2 * PowerSeries.X * seriesMetric G r (cQ Q)) := by
  rw [prop_lift, ← seriesMetric_add_parent G hG Q r hr hQ]
  congr 1
  have hS : (l :: M).sum = -(r + parent Q) := by
    simp only [hardWord, List.sum_cons, List.sum_append, List.sum_nil, add_zero] at hcons
    rw [List.sum_cons]
    calc l + M.sum = (l + (M.sum + r) + parent Q) - (r + parent Q) := by abel
      _ = -(r + parent Q) := by rw [hcons]; abel
  rw [hS]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

theorem left_pole_ne_zero [CharZero K] (G : Matrix ι ι K) (hG : ∀ i j, G i j = G j i)
    (Q : ι → K) (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (hcons : (hardWord l M r).sum + parent Q = 0)
    (hr : seriesMetric G r r = 0) (hQ : Matrix.toBilin' G Q Q = 0)
    (hD : Matrix.toBilin' G (atZero r) Q ≠ 0) :
    prop (metric G) ((l :: M).map lift) ≠ 0 := by
  rw [left_pole_eq G hG Q l M r hcons hr hQ]
  intro h0
  have h1 : 2 * PowerSeries.X * seriesMetric G r (cQ Q) = 0 := by
    apply inclusion_injective
    rw [h0, map_zero]
  rcases mul_eq_zero.mp h1 with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact two_ne_zero' (K := K) h3
    · exact PowerSeries.X_ne_zero h3
  · exact seriesMetric_cQ_ne_zero G Q r hD h2

/-- `D_R = prop ((M ++ [r]).map lift) = inclusion (2X·G(l(X), Q))` under conservation. -/
theorem right_pole_eq (G : Matrix ι ι K) (hG : ∀ i j, G i j = G j i) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (hcons : (hardWord l M r).sum + parent Q = 0)
    (hl : seriesMetric G l l = 0) (hQ : Matrix.toBilin' G Q Q = 0) :
    prop (metric G) ((M ++ [r]).map lift) =
      inclusion (2 * PowerSeries.X * seriesMetric G l (cQ Q)) := by
  rw [prop_lift, ← seriesMetric_add_parent G hG Q l hl hQ]
  congr 1
  have hS : (M ++ [r]).sum = -(l + parent Q) := by
    simp only [hardWord, List.sum_cons, List.sum_append, List.sum_nil, add_zero] at hcons ⊢
    calc M.sum + r = (l + (M.sum + r) + parent Q) - (l + parent Q) := by abel
      _ = -(l + parent Q) := by rw [hcons]; abel
  rw [hS]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

theorem right_pole_ne_zero [CharZero K] (G : Matrix ι ι K) (hG : ∀ i j, G i j = G j i)
    (Q : ι → K) (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (hcons : (hardWord l M r).sum + parent Q = 0)
    (hl : seriesMetric G l l = 0) (hQ : Matrix.toBilin' G Q Q = 0)
    (hD : Matrix.toBilin' G (atZero l) Q ≠ 0) :
    prop (metric G) ((M ++ [r]).map lift) ≠ 0 := by
  rw [right_pole_eq G hG Q l M r hcons hl hQ]
  intro h0
  have h1 : 2 * PowerSeries.X * seriesMetric G l (cQ Q) = 0 := by
    apply inclusion_injective
    rw [h0, map_zero]
  rcases mul_eq_zero.mp h1 with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact two_ne_zero' (K := K) h3
    · exact PowerSeries.X_ne_zero h3
  · exact seriesMetric_cQ_ne_zero G Q l hD h2

end YMEYM.CayleyCollinearDomain
