import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Group.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
Literal Koba--Nielsen finite products on a real collision chart.
Coordinates are real, all exponents are complex, and powers use the principal
complex power of the NONNEGATIVE absolute real distance. Assertions about
integration, moduli spaces, channel residues, and BG amplitudes are absent.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Topology
open Filter

namespace YMEYM.WorldsheetKNCollision20261005

/-- Literal absolute-distance complex power, totalized at zero by Mathlib. -/
def distancePower (d : ℝ) (w : ℂ) : ℂ := ((|d| : ℝ) : ℂ) ^ w

theorem distancePower_eq_exp (d : ℝ) (w : ℂ) (hd : d ≠ 0) :
    distancePower d w = Complex.exp ((Real.log |d| : ℂ) * w) := by
  rw [distancePower, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hd)),
    ← Complex.ofReal_log (abs_nonneg d)]

theorem distancePower_neg (d : ℝ) (w : ℂ) :
    distancePower (-d) w = distancePower d w := by
  simp [distancePower]

theorem distancePower_ne_zero (d : ℝ) (w : ℂ) (hd : d ≠ 0) :
    distancePower d w ≠ 0 := by
  exact Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hd)))

theorem continuousAt_distancePower {X : Type*} [TopologicalSpace X]
    (d : X → ℝ) (w : X → ℂ) (p : X)
    (hd : ContinuousAt d p) (hw : ContinuousAt w p) (hp : d p ≠ 0) :
    ContinuousAt (fun q => distancePower (d q) (w q)) p := by
  exact (Complex.continuousAt_ofReal_cpow |d p| (w p)
    (Or.inr (abs_ne_zero.mpr hp))).comp_of_eq (hd.abs.prodMk hw) rfl

theorem distancePower_scaled (t d : ℝ) (w : ℂ) (ht : 0 < t) :
    distancePower (t * d) w = (t : ℂ) ^ w * distancePower d w := by
  rw [distancePower, abs_mul, abs_of_pos ht, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ht.le (abs_nonneg d)]
  rfl

theorem prod_cpow_eq_cpow_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℂ) (z : ℂ) (hz : z ≠ 0) :
    (∏ i ∈ s, z ^ f i) = z ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      Complex.cpow_add _ _ hz]

theorem prod_distancePower_scaled {α : Type*} [DecidableEq α]
    (s : Finset α) (d : α → ℝ) (v : α → ℂ) (a : ℂ)
    (t : ℝ) (ht : 0 < t) :
    (∏ i ∈ s, distancePower (t * d i) (a * v i)) =
      (t : ℂ) ^ (a * ∑ i ∈ s, v i) *
        ∏ i ∈ s, distancePower (d i) (a * v i) := by
  simp_rw [distancePower_scaled t _ _ ht]
  rw [Finset.prod_mul_distrib, prod_cpow_eq_cpow_sum s _ _
    (Complex.ofReal_ne_zero.mpr ht.ne')]
  rw [Finset.mul_sum]

section Products

variable {I O : Type*} [Fintype I] [Fintype O]
  [LinearOrder I] [LinearOrder O]

/-- Each unordered distinct pair is represented once, by its smaller endpoint. -/
def upperPairs (A : Type*) [Fintype A] [LinearOrder A] : Finset (A × A) :=
  Finset.univ.filter (fun p => p.1 < p.2)

theorem upperPairs_prod (A : Type*) [Fintype A] [LinearOrder A]
    (f : A → A → ℂ) :
    (∏ p ∈ upperPairs A, f p.1 p.2) =
      ∏ i, ∏ k, if i < k then f i k else 1 := by
  classical
  unfold upperPairs
  rw [Finset.prod_filter, Fintype.prod_prod_type]

theorem upperPairs_sum (A : Type*) [Fintype A] [LinearOrder A]
    (f : A → A → ℂ) :
    (∑ p ∈ upperPairs A, f p.1 p.2) =
      ∑ i, ∑ k, if i < k then f i k else 0 := by
  classical
  unfold upperPairs
  rw [Finset.sum_filter, Fintype.sum_prod_type]

theorem twice_upper_sum (A : Type*) [Fintype A] [LinearOrder A]
    (f : A → A → ℂ) (hsym : ∀ i k, f i k = f k i)
    (hdiag : ∀ i, f i i = 0) :
    (∑ i, ∑ k, f i k) = ∑ p ∈ upperPairs A, 2 * f p.1 p.2 := by
  classical
  have hp (i k : A) : f i k =
      (if i < k then f i k else 0) + (if k < i then f k i else 0) := by
    rcases lt_trichotomy i k with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · subst k; simp [hdiag]
    · simp [h, not_lt_of_ge h.le, hsym i k]
  have hd : (∑ i, ∑ k, f i k) =
      (∑ i, ∑ k, if i < k then f i k else 0) +
      (∑ i, ∑ k, if k < i then f k i else 0) := by
    calc
      (∑ i, ∑ k, f i k) =
        ∑ i, ∑ k, ((if i < k then f i k else 0) +
          (if k < i then f k i else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro k _
            exact hp i k
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hr : (∑ i, ∑ k, if k < i then f k i else 0) =
      ∑ i, ∑ k, if i < k then f i k else 0 := Finset.sum_comm
  rw [hd, hr, ← upperPairs_sum A f, ← two_mul, Finset.mul_sum]

def internalExponent (sII : I → I → ℂ) : ℂ :=
  ∑ p ∈ upperPairs I, sII p.1 p.2

omit [Fintype O] [LinearOrder O] in
theorem internalExponent_mul (sII : I → I → ℂ) (c : ℂ) :
    internalExponent (fun i k => c * sII i k) = c * internalExponent sII := by
  unfold internalExponent
  rw [Finset.mul_sum]

def nodeExponent (sIO : I → O → ℂ) (j : O) : ℂ := ∑ i, sIO i j

def internalKN (y : I → ℝ) (sII : I → I → ℂ) (a : ℂ) : ℂ :=
  ∏ p ∈ upperPairs I, distancePower (y p.1 - y p.2) (a * sII p.1 p.2)

def externalKN (x : O → ℝ) (sOO : O → O → ℂ) (a : ℂ) : ℂ :=
  ∏ p ∈ upperPairs O, distancePower (x p.1 - x p.2) (a * sOO p.1 p.2)

def crossingKN (t : ℝ) (y : I → ℝ) (x : O → ℝ)
    (sIO : I → O → ℂ) (a : ℂ) : ℂ :=
  ∏ i, ∏ j, distancePower (t * y i - x j) (a * sIO i j)

/-- Actual finite product of all internal, crossing and hard-hard distances. -/
def groupedKN (t : ℝ) (y : I → ℝ) (x : O → ℝ)
    (sII : I → I → ℂ) (sIO : I → O → ℂ) (sOO : O → O → ℂ)
    (a : ℂ) : ℂ :=
  (∏ p ∈ upperPairs I,
    distancePower (t * y p.1 - t * y p.2) (a * sII p.1 p.2)) *
      crossingKN t y x sIO a * externalKN x sOO a

/-- Regular candidate defined from literal unscaled/crossing/hard distances. -/
def regularKN (t : ℝ) (y : I → ℝ) (x : O → ℝ)
    (sII : I → I → ℂ) (sIO : I → O → ℂ) (sOO : O → O → ℂ)
    (a : ℂ) : ℂ :=
  internalKN y sII a * crossingKN t y x sIO a * externalKN x sOO a

def externalNodeKN (x : O → ℝ) (sIO : I → O → ℂ)
    (sOO : O → O → ℂ) (a : ℂ) : ℂ :=
  (∏ j, distancePower (x j) (a * nodeExponent sIO j)) * externalKN x sOO a

/-- Independent lexicographic orientation of the full labelled unordered pairs. -/
abbrev pairBefore : I ⊕ O → I ⊕ O → Prop
  | Sum.inl i, Sum.inl k => i < k
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr j, Sum.inr l => j < l

omit [Fintype I] [Fintype O] in
theorem pairBefore_irrefl (u : I ⊕ O) : ¬ pairBefore u u := by
  cases u <;> simp [pairBefore]

omit [Fintype I] [Fintype O] in
theorem pairBefore_asymm (u v : I ⊕ O) :
    pairBefore u v → ¬ pairBefore v u := by
  cases u <;> cases v <;> simp only [pairBefore]
  all_goals first | tauto | exact fun h => lt_asymm h

omit [Fintype I] [Fintype O] in
theorem pairBefore_exactly_one (u v : I ⊕ O) (huv : u ≠ v) :
    (pairBefore u v ∨ pairBefore v u) ∧
      ¬ (pairBefore u v ∧ pairBefore v u) := by
  constructor
  · cases u with
    | inl i =>
      cases v with
      | inl k =>
        have hik : i ≠ k := fun h => huv (congrArg Sum.inl h)
        simpa [pairBefore] using lt_or_gt_of_ne hik
      | inr j => simp [pairBefore]
    | inr j =>
      cases v with
      | inl i => simp [pairBefore]
      | inr l =>
        have hjl : j ≠ l := fun h => huv (congrArg Sum.inr h)
        simpa [pairBefore] using lt_or_gt_of_ne hjl
  · exact fun h => pairBefore_asymm u v h.1 h.2

def collisionPoint (t : ℝ) (y : I → ℝ) (x : O → ℝ) : I ⊕ O → ℝ
  | Sum.inl i => t * y i
  | Sum.inr j => x j

/-- The full literal labelled pair product, with each distinct pair used once. -/
def literalLabelKN (t : ℝ) (y : I → ℝ) (x : O → ℝ)
    (s : (I ⊕ O) → (I ⊕ O) → ℂ) (a : ℂ) : ℂ := by
  classical
  exact ∏ u, ∏ v, if pairBefore u v then
    distancePower (collisionPoint t y x u - collisionPoint t y x v) (a * s u v)
      else 1

theorem literalLabelKN_eq_grouped (t : ℝ) (y : I → ℝ) (x : O → ℝ)
    (s : (I ⊕ O) → (I ⊕ O) → ℂ) (a : ℂ) :
    literalLabelKN t y x s a = groupedKN t y x
      (fun i k => s (Sum.inl i) (Sum.inl k))
      (fun i j => s (Sum.inl i) (Sum.inr j))
      (fun j l => s (Sum.inr j) (Sum.inr l)) a := by
  classical
  unfold literalLabelKN
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_sum_type, pairBefore, collisionPoint, ↓reduceIte,
    Finset.prod_const_one, one_mul]
  rw [Finset.prod_mul_distrib]
  unfold groupedKN crossingKN externalKN
  rw [upperPairs_prod I (fun i k =>
    distancePower (t * y i - t * y k) (a * s (Sum.inl i) (Sum.inl k))),
    upperPairs_prod O (fun j l =>
    distancePower (x j - x l) (a * s (Sum.inr j) (Sum.inr l)))]

theorem groupedKN_collision (t : ℝ) (ht : 0 < t)
    (y : I → ℝ) (x : O → ℝ) (sII : I → I → ℂ)
    (sIO : I → O → ℂ) (sOO : O → O → ℂ) (a : ℂ) :
    groupedKN t y x sII sIO sOO a =
      (t : ℂ) ^ (a * internalExponent sII) * regularKN t y x sII sIO sOO a := by
  unfold groupedKN regularKN internalKN internalExponent
  simp_rw [← mul_sub]
  rw [prod_distancePower_scaled (upperPairs I) _ _ a t ht]
  ring

omit [LinearOrder I] [LinearOrder O] in
theorem crossingKN_zero (y : I → ℝ) (x : O → ℝ)
    (sIO : I → O → ℂ) (a : ℂ) (hx : ∀ j, x j ≠ 0) :
    crossingKN 0 y x sIO a =
      ∏ j, distancePower (x j) (a * nodeExponent sIO j) := by
  classical
  unfold crossingKN nodeExponent
  simp only [zero_mul, zero_sub, distancePower_neg]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  unfold distancePower
  rw [prod_cpow_eq_cpow_sum Finset.univ _ _
    (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (hx j))), Finset.mul_sum]

theorem regularKN_zero (y : I → ℝ) (x : O → ℝ)
    (sII : I → I → ℂ) (sIO : I → O → ℂ) (sOO : O → O → ℂ)
    (a : ℂ) (hx : ∀ j, x j ≠ 0) :
    regularKN 0 y x sII sIO sOO a =
      internalKN y sII a * externalNodeKN x sIO sOO a := by
  rw [regularKN, crossingKN_zero y x sIO a hx, externalNodeKN]
  ring

theorem literalLabelKN_collision (t : ℝ) (ht : 0 < t)
    (y : I → ℝ) (x : O → ℝ)
    (s : (I ⊕ O) → (I ⊕ O) → ℂ) (a : ℂ) :
    literalLabelKN t y x s a =
      (t : ℂ) ^ (a * internalExponent (fun i k => s (Sum.inl i) (Sum.inl k))) *
        regularKN t y x (fun i k => s (Sum.inl i) (Sum.inl k))
          (fun i j => s (Sum.inl i) (Sum.inr j))
          (fun j l => s (Sum.inr j) (Sum.inr l)) a := by
  rw [literalLabelKN_eq_grouped, groupedKN_collision t ht]

/-- Actual spatial and complex-parameter continuity; no analytic germ is assumed. -/
theorem continuousAt_regularKN (y : I → ℝ) (x : O → ℝ)
    (sII : I → I → ℂ) (sIO : I → O → ℂ) (sOO : O → O → ℂ)
    (a₀ : ℂ) (hy : ∀ i k, i < k → y i ≠ y k)
    (hx₀ : ∀ j, x j ≠ 0) (hx : ∀ j l, j < l → x j ≠ x l) :
    ContinuousAt (fun p : ℝ × ℂ => regularKN p.1 y x sII sIO sOO p.2) (0, a₀) := by
  have hI : ContinuousAt (fun p : ℝ × ℂ => internalKN y sII p.2) (0, a₀) := by
    unfold internalKN
    apply tendsto_finsetProd
    intro q hq
    apply continuousAt_distancePower
    · exact continuousAt_const
    · fun_prop
    · exact sub_ne_zero.mpr (hy q.1 q.2 (Finset.mem_filter.mp hq).2)
  have hC : ContinuousAt (fun p : ℝ × ℂ => crossingKN p.1 y x sIO p.2) (0, a₀) := by
    unfold crossingKN
    apply tendsto_finsetProd
    intro i _
    apply tendsto_finsetProd
    intro j _
    apply continuousAt_distancePower
    · fun_prop
    · fun_prop
    · simpa using neg_ne_zero.mpr (hx₀ j)
  have hO : ContinuousAt (fun p : ℝ × ℂ => externalKN x sOO p.2) (0, a₀) := by
    unfold externalKN
    apply tendsto_finsetProd
    intro q hq
    apply continuousAt_distancePower
    · exact continuousAt_const
    · fun_prop
    · exact sub_ne_zero.mpr (hx q.1 q.2 (Finset.mem_filter.mp hq).2)
  exact (hI.mul hC).mul hO

theorem regularKN_zero_ne_zero (y : I → ℝ) (x : O → ℝ)
    (sII : I → I → ℂ) (sIO : I → O → ℂ) (sOO : O → O → ℂ)
    (a : ℂ) (hy : ∀ i k, i < k → y i ≠ y k)
    (hx₀ : ∀ j, x j ≠ 0) (hx : ∀ j l, j < l → x j ≠ x l) :
    regularKN 0 y x sII sIO sOO a ≠ 0 := by
  unfold regularKN internalKN crossingKN externalKN
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro q hq
      exact distancePower_ne_zero _ _
        (sub_ne_zero.mpr (hy q.1 q.2 (Finset.mem_filter.mp hq).2))
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      apply distancePower_ne_zero
      simpa using neg_ne_zero.mpr (hx₀ j)
  · apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact distancePower_ne_zero _ _
      (sub_ne_zero.mpr (hx q.1 q.2 (Finset.mem_filter.mp hq).2))

omit [LinearOrder I] [LinearOrder O] in
theorem crossing_nonzero_on_neighborhood (y : I → ℝ) (x : O → ℝ)
    (hx₀ : ∀ j, x j ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ t, |t| < δ → ∀ i j, t * y i - x j ≠ 0 := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, t * y i - x j ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    have hc : ContinuousAt (fun t : ℝ => t * y i - x j) 0 := by fun_prop
    exact hc.eventually_ne (by simpa using neg_ne_zero.mpr (hx₀ j))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ, hδ, fun t ht => hb ?_⟩
  simpa [Real.dist_eq] using ht

/-- A proved uniform bound in a genuine spatial/complex-parameter neighborhood. -/
theorem regularKN_local_parameter_bound (y : I → ℝ) (x : O → ℝ)
    (sII : I → I → ℂ) (sIO : I → O → ℂ) (sOO : O → O → ℂ)
    (a₀ : ℂ) (hy : ∀ i k, i < k → y i ≠ y k)
    (hx₀ : ∀ j, x j ≠ 0) (hx : ∀ j l, j < l → x j ≠ x l) :
    ∃ δ > (0 : ℝ), ∀ t a, |t| < δ → ‖a - a₀‖ < δ →
      ‖regularKN t y x sII sIO sOO a‖ ≤ ‖regularKN 0 y x sII sIO sOO a₀‖ + 1 := by
  have hc := continuousAt_regularKN y x sII sIO sOO a₀ hy hx₀ hx
  have h := hc.eventually (eventually_norm_sub_lt
    (regularKN 0 y x sII sIO sOO a₀) (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ, hδ, fun t a ht ha => ?_⟩
  have hp : dist (t, a) (0, a₀) < δ := by
    simpa [Prod.dist_eq, Real.dist_eq, dist_eq_norm] using max_lt ht ha
  have hs := hb hp
  calc
    ‖regularKN t y x sII sIO sOO a‖ =
      ‖(regularKN t y x sII sIO sOO a - regularKN 0 y x sII sIO sOO a₀) +
        regularKN 0 y x sII sIO sOO a₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖regularKN t y x sII sIO sOO a - regularKN 0 y x sII sIO sOO a₀‖ +
      ‖regularKN 0 y x sII sIO sOO a₀‖ := norm_add_le _ _
    _ ≤ ‖regularKN 0 y x sII sIO sOO a₀‖ + 1 := by linarith

theorem tendsto_regularKN_right (y : I → ℝ) (x : O → ℝ)
    (sII : I → I → ℂ) (sIO : I → O → ℂ) (sOO : O → O → ℂ)
    (a : ℂ) (hy : ∀ i k, i < k → y i ≠ y k)
    (hx₀ : ∀ j, x j ≠ 0) (hx : ∀ j l, j < l → x j ≠ x l) :
    Tendsto (fun t : ℝ => regularKN t y x sII sIO sOO a) (𝓝[>] (0 : ℝ))
      (𝓝 (internalKN y sII a * externalNodeKN x sIO sOO a)) := by
  have hc : Tendsto (fun p : ℝ × ℂ => regularKN p.1 y x sII sIO sOO p.2)
      (𝓝 ((0 : ℝ), a)) (𝓝 (regularKN 0 y x sII sIO sOO a)) :=
    continuousAt_regularKN y x sII sIO sOO a hy hx₀ hx
  have hp : Tendsto (fun t : ℝ => (t, a)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ), a)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hs₀ := hc.comp hp
  dsimp only [Function.comp_def] at hs₀
  have hs : Tendsto (fun t : ℝ => regularKN t y x sII sIO sOO a)
      (𝓝 (0 : ℝ)) (𝓝 (regularKN 0 y x sII sIO sOO a)) := hs₀
  have hl : Tendsto (fun t : ℝ => regularKN t y x sII sIO sOO a)
      (𝓝[>] (0 : ℝ)) (𝓝 (regularKN 0 y x sII sIO sOO a)) :=
    hs.mono_left nhdsWithin_le_nhds
  exact (regularKN_zero y x sII sIO sOO a hx₀) ▸ hl

/-- Limit of the actual finite labelled KN after dividing by its derived radial power. -/
theorem tendsto_literalLabelKN_normalized_right (y : I → ℝ) (x : O → ℝ)
    (s : (I ⊕ O) → (I ⊕ O) → ℂ) (a : ℂ)
    (hy : ∀ i k, i < k → y i ≠ y k)
    (hx₀ : ∀ j, x j ≠ 0) (hx : ∀ j l, j < l → x j ≠ x l) :
    Tendsto (fun t : ℝ => literalLabelKN t y x s a /
      (t : ℂ) ^ (a * internalExponent (fun i k => s (Sum.inl i) (Sum.inl k))))
      (𝓝[>] (0 : ℝ)) (𝓝 (internalKN y (fun i k => s (Sum.inl i) (Sum.inl k)) a *
        externalNodeKN x (fun i j => s (Sum.inl i) (Sum.inr j))
          (fun j l => s (Sum.inr j) (Sum.inr l)) a)) := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), literalLabelKN t y x s a /
      (t : ℂ) ^ (a * internalExponent (fun i k => s (Sum.inl i) (Sum.inl k))) =
        regularKN t y x (fun i k => s (Sum.inl i) (Sum.inl k))
          (fun i j => s (Sum.inl i) (Sum.inr j))
          (fun j l => s (Sum.inr j) (Sum.inr l)) a := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [literalLabelKN_collision t ht]
    have hn : (t : ℂ) ^
        (a * internalExponent (fun i k => s (Sum.inl i) (Sum.inl k))) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
    field_simp [hn]
  apply (tendsto_regularKN_right y x _ _ _ a hy hx₀ hx).congr'
  filter_upwards [he] with t ht
  exact ht.symm

end Products

section MomentumDictionary

variable {I O V : Type*} [Fintype I] [Fintype O] [LinearOrder I]
  [AddCommMonoid V] [Module ℂ V]

omit [LinearOrder I] [Fintype O] in
/-- Node-to-hard exponent from actual bilinear momenta; no null or conservation input. -/
theorem nodeExponent_bilinear (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (kI : I → V) (kO : O → V) (c : ℂ) (j : O) :
    nodeExponent (fun i l => c * B (kI i) (kO l)) j =
      c * B (∑ i, kI i) (kO j) := by
  classical
  simp only [nodeExponent, map_sum, LinearMap.sum_apply, Finset.mul_sum]

omit [Fintype O] in
/-- Standard doubled pair convention: null legs turn the pair sum into K_I squared. -/
theorem internalExponent_bilinear_null (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (kI : I → V) (hsym : ∀ v w, B v w = B w v)
    (hnull : ∀ i, B (kI i) (kI i) = 0) :
    internalExponent (fun i k => 2 * B (kI i) (kI k)) =
      B (∑ i, kI i) (∑ i, kI i) := by
  classical
  unfold internalExponent
  rw [← twice_upper_sum I (fun i k => B (kI i) (kI k))
    (fun i k => hsym (kI i) (kI k)) hnull]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

omit [Fintype O] in
/-- R71's half-square convention: its null-leg pair invariants are B(k_i,k_j). -/
theorem internalExponent_bilinear_half_null (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (kI : I → V) (hsym : ∀ v w, B v w = B w v)
    (hnull : ∀ i, B (kI i) (kI i) = 0) :
    internalExponent (fun i k => B (kI i) (kI k)) =
      B (∑ i, kI i) (∑ i, kI i) / 2 := by
  have h := internalExponent_bilinear_null B kI hsym hnull
  rw [internalExponent_mul] at h
  apply (eq_div_iff (show (2 : ℂ) ≠ 0 by norm_num)).mpr
  simpa only [mul_comm] using h

end MomentumDictionary

end YMEYM.WorldsheetKNCollision20261005

end
