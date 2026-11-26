import YMEYM.FiniteCornerParameterBounds20261005
import Mathlib.Analysis.Asymptotics.Arith

/-! A finite norm-asymptotic assembly lemma. The actual Mellin consumer is
in the companion module; every nonempty-subset analytic input is discharged
there from actual numerator and derivative controls. -/

noncomputable section
open Set Filter Asymptotics
open scoped BigOperators Topology
open YMEYM.FiniteCornerParameters20261005 YMEYM.FiniteCornerParameterBounds20261005

namespace YMEYM.FinitePeanoAssembly20261005

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def subsetPeanoTerm (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (R : Finset ι → ParameterSpace m → ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (A : ι → ParameterSpace m →L[ℂ] ℂ) (S : Finset ι) (q : ParameterSpace m) : ℂ :=
  (if S = ∅ then R ∅ 0 + L q + B q q else 0) +
    (if S.card = 1 then (∏ i ∈ S, σ q i) * (R S 0 + ∑ i ∈ S, A i q) else 0) +
    (if S.card = 2 then (∏ i ∈ S, σ q i) * R S 0 else 0)

/-- An explicit degree-at-most-two polynomial in all independent complex
parameters. The two-active constants are kept as separate actual values. -/
def finitePeanoPolynomial (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (R : Finset ι → ParameterSpace m → ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (A : ι → ParameterSpace m →L[ℂ] ℂ) (q : ParameterSpace m) : ℂ :=
  R ∅ 0 + L q + B q q +
    (∑ v : ι, σ q v * (R {v} 0 + A v q)) +
    ∑ S ∈ Finset.univ.powersetCard 2, (∏ i ∈ S, σ q i) * R S 0

omit [DecidableEq ι] in
theorem powerset_filter_card (n : ℕ) :
    (Finset.univ : Finset ι).powerset.filter (fun S => S.card = n) =
      Finset.univ.powersetCard n := by
  ext S
  simp

omit [DecidableEq ι] in
theorem sum_powerset_singletons (g : Finset ι → ℂ) :
    (∑ S ∈ (Finset.univ : Finset ι).powersetCard 1, g S) = ∑ v : ι, g {v} := by
  rw [Finset.powersetCard_one, Finset.sum_map]
  rfl

theorem subsetPeanoTerm_sum (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (R : Finset ι → ParameterSpace m → ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (A : ι → ParameterSpace m →L[ℂ] ℂ) (q : ParameterSpace m) :
    (∑ S ∈ Finset.univ.powerset, subsetPeanoTerm σ R L B A S q) =
      finitePeanoPolynomial σ R L B A q := by
  unfold subsetPeanoTerm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h0 : (∑ S ∈ (Finset.univ : Finset ι).powerset,
      if S = ∅ then R ∅ 0 + L q + B q q else 0) = R ∅ 0 + L q + B q q := by simp
  have h1 : (∑ S ∈ (Finset.univ : Finset ι).powerset,
      if S.card = 1 then (∏ i ∈ S, σ q i) * (R S 0 + ∑ i ∈ S, A i q) else 0) =
      ∑ v : ι, σ q v * (R {v} 0 + A v q) := by
    rw [← Finset.sum_filter, powerset_filter_card, sum_powerset_singletons]
    simp only [Finset.prod_singleton, Finset.sum_singleton]
  have h2 : (∑ S ∈ (Finset.univ : Finset ι).powerset,
      if S.card = 2 then (∏ i ∈ S, σ q i) * R S 0 else 0) =
      ∑ S ∈ Finset.univ.powersetCard 2, (∏ i ∈ S, σ q i) * R S 0 := by
    rw [← Finset.sum_filter, powerset_filter_card]
  rw [h0, h1, h2]
  rfl

omit [DecidableEq ι] in
theorem coordinateProduct_isBigO (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (S : Finset ι) :
    (fun q => ∏ i ∈ S, σ q i) =O[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ S.card) := by
  apply IsBigO.of_bound (‖σ‖ ^ S.card)
  filter_upwards [] with q
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg q) S.card)] using
    CLM_coordinate_product_norm_bound σ S q

omit [DecidableEq ι] in
theorem singletonWeightedError_isLittleO
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (v : ι)
    (R : Finset ι → ParameterSpace m → ℂ) (A : ParameterSpace m →L[ℂ] ℂ)
    (h : (fun q => R {v} q - R {v} 0 - A q)
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖)) :
    (fun q => σ q v * (R {v} q - R {v} 0 - A q))
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2) := by
  have hc := coordinateProduct_isBigO σ ({v} : Finset ι)
  simpa only [Finset.card_singleton, Finset.prod_singleton, pow_one, pow_two] using
    hc.mul_isLittleO h

omit [DecidableEq ι] in
/-- Continuity, not a vanishing assumption, justifies freezing a two-active
remainder at its true origin value after multiplication by two exponents. -/
theorem twoWeightedError_isLittleO
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (S : Finset ι) (hS : S.card = 2)
    (R : Finset ι → ParameterSpace m → ℂ) (h : ContinuousAt (R S) 0) :
    (fun q => (∏ i ∈ S, σ q i) * (R S q - R S 0))
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2) := by
  have ht : Tendsto (fun q => R S q - R S 0) (𝓝 (0 : ParameterSpace m)) (𝓝 0) := by
    simpa only [sub_self] using h.tendsto.sub_const (R S 0)
  have ho := (isLittleO_one_iff ℝ).mpr ht
  simpa only [hS, mul_one] using (coordinateProduct_isBigO σ S).mul_isLittleO ho

omit [Fintype ι] [DecidableEq ι] in
theorem highWeightedError_isLittleO
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (S : Finset ι)
    (R : Finset ι → ParameterSpace m → ℂ)
    (h : (fun q => (∏ i ∈ S, σ q i) * R S q)
      =O[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 3)) :
    (fun q => (∏ i ∈ S, σ q i) * R S q)
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2) :=
  h.trans_isLittleO (isLittleO_norm_pow_norm_pow (by norm_num : 2 < 3))

/-- The four inputs have separate roles: an empty-face second jet,
singleton first jets, two-active continuity, and high-subset cubic bounds.
No conclusion about the complete finite sum is an input. -/
theorem subsetPeanoTerm_error_isLittleO
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (R : Finset ι → ParameterSpace m → ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (A : ι → ParameterSpace m →L[ℂ] ℂ)
    (h0 : (fun q => R ∅ q - (R ∅ 0 + L q + B q q))
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2))
    (h1 : ∀ v, (fun q => R {v} q - R {v} 0 - A v q)
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖))
    (h2 : ∀ S : Finset ι, S.card = 2 → ContinuousAt (R S) 0)
    (h3 : ∀ S : Finset ι, 3 ≤ S.card →
      (fun q => (∏ i ∈ S, σ q i) * R S q)
        =O[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 3)) (S : Finset ι) :
    (fun q => (∏ i ∈ S, σ q i) * R S q - subsetPeanoTerm σ R L B A S q)
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2) := by
  by_cases he : S = ∅
  · subst S
    simpa [subsetPeanoTerm] using h0
  by_cases hS1 : S.card = 1
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS1
    have hh := singletonWeightedError_isLittleO σ v R (A v) (h1 v)
    convert hh using 1
    funext q
    simp [subsetPeanoTerm]
    ring
  by_cases hS2 : S.card = 2
  · have hh := twoWeightedError_isLittleO σ S hS2 R (h2 S hS2)
    convert hh using 1
    funext q
    simp [subsetPeanoTerm, he, hS2]
    ring
  · have hS3 : 3 ≤ S.card := by
      have hne : S.card ≠ 0 := fun hcard => he (Finset.card_eq_zero.mp hcard)
      omega
    simpa only [subsetPeanoTerm, he, hS1, hS2, ite_false, add_zero, sub_zero] using
      highWeightedError_isLittleO σ S R (h3 S hS3)

theorem finitePeanoAssembly
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (R : Finset ι → ParameterSpace m → ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (A : ι → ParameterSpace m →L[ℂ] ℂ)
    (h0 : (fun q => R ∅ q - (R ∅ 0 + L q + B q q))
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2))
    (h1 : ∀ v, (fun q => R {v} q - R {v} 0 - A v q)
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖))
    (h2 : ∀ S : Finset ι, S.card = 2 → ContinuousAt (R S) 0)
    (h3 : ∀ S : Finset ι, 3 ≤ S.card →
      (fun q => (∏ i ∈ S, σ q i) * R S q)
        =O[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 3)) :
    (fun q => (∑ S ∈ Finset.univ.powerset, (∏ i ∈ S, σ q i) * R S q) -
      finitePeanoPolynomial σ R L B A q)
        =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2) := by
  have hs := IsLittleO.sum (s := (Finset.univ : Finset ι).powerset)
    (fun S _hS => subsetPeanoTerm_error_isLittleO σ R L B A h0 h1 h2 h3 S)
  have he : (fun q => (∑ S ∈ Finset.univ.powerset, (∏ i ∈ S, σ q i) * R S q) -
      finitePeanoPolynomial σ R L B A q) =
      ∑ S ∈ Finset.univ.powerset,
        (fun q => (∏ i ∈ S, σ q i) * R S q - subsetPeanoTerm σ R L B A S q) := by
    funext q
    simp only [Finset.sum_apply, Finset.sum_sub_distrib, subsetPeanoTerm_sum]
  rw [he]
  exact hs

end YMEYM.FinitePeanoAssembly20261005
