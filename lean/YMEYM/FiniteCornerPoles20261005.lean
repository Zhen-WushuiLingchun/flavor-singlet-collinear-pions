import YMEYM.FiniteCornerMellin20261005

/-! Actual lower-dimensional Mellin remainder integrals and explicit finite
subset pole extraction using the measure-preserving finite Pi split. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.MellinBoundary20261005

namespace YMEYM.FiniteCornerPoles20261005

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def faceLift (S : Finset ι) (u : S → ℝ) : ι → ℝ :=
  fun i => if hi : i ∈ S then u ⟨i, hi⟩ else 0

def subsetMellinIntegral (S : Finset ι) (f : (ι → ℝ) → ℂ) (σ : ι → ℂ) : ℂ :=
  ∫ u : S → ℝ, powerWeight (fun i : S => σ i - 1) u * delta S f (faceLift S u) ∂cubeMeasure

def finiteCornerRenormalized (f : (ι → ℝ) → ℂ) (σ : ι → ℂ) : ℂ :=
  ∑ S ∈ Finset.univ.powerset, (∏ i ∈ S, σ i) * subsetMellinIntegral S f σ

/-- The two canonical enumerations of the same active subtype are equal.
This avoids a finite-type instance diamond in the Pi splitting API. -/
theorem activeFintype_eq (S : Finset ι) :
    Subtype.fintype (fun i : ι => i ∈ S) = Finset.Subtype.fintype S :=
  Subsingleton.elim _ _

omit [Fintype ι] in
theorem faceLift_mem_closedCube (S : Finset ι) {u : S → ℝ} (hu : u ∈ closedCube) :
    faceLift S u ∈ closedCube := by
  apply mem_closedCube.mpr
  intro i
  by_cases hi : i ∈ S
  · simpa [faceLift, hi] using mem_closedCube.mp hu ⟨i, hi⟩
  · simp [faceLift, hi]

omit [Fintype ι] in
theorem faceLift_continuous (S : Finset ι) : Continuous (faceLift S) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simpa [faceLift, hi] using (continuous_apply (⟨i, hi⟩ : S) : Continuous (fun u : S → ℝ => u ⟨i, hi⟩))
  · simpa [faceLift, hi] using (continuous_const : Continuous (fun _ : S → ℝ => (0 : ℝ)))

omit [Fintype ι] in
theorem faceLift_product (S : Finset ι) (u : S → ℝ) :
    (∏ i ∈ S, faceLift S u i) = ∏ i : S, u i := by
  rw [← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro i _hi
  simp [faceLift]

omit [Fintype ι] in
/-- Each active-coordinate remainder has true improved convergence on its
own lower-dimensional product measure. -/
theorem subsetMellinIntegrand_integrable {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) (S : Finset ι) {σ : ι → ℂ}
    (hσ : ∀ i : S, -1 < (σ i).re) :
    Integrable (fun u : S → ℝ => powerWeight (fun i : S => σ i - 1) u * delta S f (faceLift S u))
      cubeMeasure := by
  have hg : ContinuousOn (fun u : S → ℝ => delta S f (faceLift S u)) closedCube :=
    (delta_continuousOn h.2.1 S).comp (faceLift_continuous S).continuousOn
      (fun _ hu => faceLift_mem_closedCube S hu)
  have hC : ∀ u : S → ℝ, u ∈ openCube →
      ‖delta S f (faceLift S u)‖ ≤ C S * ∏ i : S, u i := by
    intro u hu
    have hh := numerator_delta_bound h S (faceLift_mem_closedCube S (openCube_subset hu))
    simpa only [faceLift_product] using hh
  apply gained_weight_integrable Finset.univ (hg.mono openCube_subset) hC
  simpa only [shiftedExponents, Finset.mem_univ, ite_true] using hσ

omit [Fintype ι] in
theorem subsetMellinIntegral_empty (f : (ι → ℝ) → ℂ) (σ : ι → ℂ) :
    subsetMellinIntegral ∅ f σ = f (fun _ => 0) := by
  have he : ∀ u : (∅ : Finset ι) → ℝ, faceLift ∅ u = fun _ => 0 := by
    intro u
    funext i
    simp [faceLift]
  simp only [subsetMellinIntegral, powerWeight, Finset.univ_eq_empty, Finset.prod_empty,
    delta_empty, he, one_mul]
  rw [integral_const, measureReal_def, Measure.pi_empty_univ]
  simp

omit [DecidableEq ι] in
theorem unitInterval_power_integral {s : ℂ} (hs : 0 < s.re) :
    (∫ x : ℝ, (x : ℂ) ^ (s - 1) ∂unitIntervalMeasure) = 1 / s := by
  simpa only [intervalIntegral.integral_of_le zero_le_one, unitIntervalMeasure] using!
    endpoint_power_integral hs

omit [DecidableEq ι] in
theorem productMellinPower_integral {σ : ι → ℂ} (hσ : ∀ i, 0 < (σ i).re) :
    (∫ t : ι → ℝ, powerWeight (fun i => σ i - 1) t ∂cubeMeasure) = ∏ i, 1 / σ i := by
  change (∫ t : ι → ℝ, ∏ i, (t i : ℂ) ^ (σ i - 1) ∂cubeMeasure) = _
  have he : (∫ t : ι → ℝ, ∏ i, (t i : ℂ) ^ (σ i - 1) ∂cubeMeasure) =
      ∏ i, ∫ x : ℝ, (x : ℂ) ^ (σ i - 1) ∂unitIntervalMeasure := by
    simpa only [cubeMeasure] using!
      (integral_fintype_prod_eq_prod (fun (i : ι) (x : ℝ) => (x : ℂ) ^ (σ i - 1))
        (μ := fun _ : ι => unitIntervalMeasure))
  rw [he]
  apply Finset.prod_congr rfl
  intro i _hi
  exact unitInterval_power_integral (hσ i)

theorem powerWeight_split (S : Finset ι) (a : ι → ℂ) (t : ι → ℝ) :
    powerWeight a t =
      powerWeight (fun i : S => a i) (fun i : S => t i) *
        powerWeight (fun i : {i // i ∉ S} => a i) (fun i : {i // i ∉ S} => t i) := by
  have hp :=
    (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S) (fun i => (t i : ℂ) ^ a i)).symm
  rw [activeFintype_eq S] at hp
  exact hp

/-- The inactive coordinate poles are evaluated from the actual complex
power integrals after a genuine finite-product measure split. -/
theorem subsetFullIntegral_factor (S : Finset ι) (f : (ι → ℝ) → ℂ) {σ : ι → ℂ}
    (hσ : ∀ i : {i // i ∉ S}, 0 < (σ i).re) :
    subsetFullIntegral S f σ =
      subsetMellinIntegral S f σ * ∏ i : {i // i ∉ S}, 1 / σ i := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ∈ S)
  have hm := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : ι => unitIntervalMeasure) (fun i => i ∈ S)).symm
  unfold subsetFullIntegral
  rw [← hm.integral_comp']
  rw [activeFintype_eq S]
  have he : (fun p : (S → ℝ) × ({i // i ∉ S} → ℝ) =>
      powerWeight (fun i => σ i - 1) (e.symm p) * faceDelta S f (e.symm p)) =
      (fun p => (powerWeight (fun i : S => σ i - 1) p.1 * delta S f (faceLift S p.1)) *
        powerWeight (fun i : {i // i ∉ S} => σ i - 1) p.2) := by
    funext p
    have hA : (fun i : S => e.symm p i) = p.1 := by
      funext i
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, i.property]
    have hN : (fun i : {i // i ∉ S} => e.symm p i) = p.2 := by
      funext i
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, i.property]
    have hF : face S (e.symm p) = faceLift S p.1 := by
      funext i
      by_cases hi : i ∈ S
      · simp [face, faceLift, e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hi]
      · simp [face, faceLift, hi]
    rw [powerWeight_split S, hA, hN, faceDelta, hF]
    ring
  have hFactor : (∫ p : (S → ℝ) × ({i // i ∉ S} → ℝ),
      powerWeight (fun i => σ i - 1) (e.symm p) * faceDelta S f (e.symm p)
        ∂(cubeMeasure.prod cubeMeasure)) =
      subsetMellinIntegral S f σ * ∏ i : {i // i ∉ S}, 1 / σ i := by
    rw [he, integral_prod_mul
      (fun u : S → ℝ => powerWeight (fun i : S => σ i - 1) u * delta S f (faceLift S u))
      (powerWeight (fun i : {i // i ∉ S} => σ i - 1)), productMellinPower_integral hσ]
    rfl
  simpa only [e, cubeMeasure] using! hFactor

/-- Actual finite subset pole subtraction on the original positive
convergence domain. Every active remainder is independently L1 for Re > -1. -/
theorem finiteCornerIntegral_pole_decomposition {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) {σ : ι → ℂ} (hσ : ∀ i, 0 < (σ i).re) :
    finiteCornerIntegral f σ = ∑ S ∈ Finset.univ.powerset,
      (∏ i : {i // i ∉ S}, 1 / σ i) * subsetMellinIntegral S f σ := by
  rw [finiteCornerIntegral_eq_subset_sum h hσ]
  apply Finset.sum_congr rfl
  intro S _hS
  rw [subsetFullIntegral_factor S f (fun i => hσ i)]
  exact mul_comm _ _

theorem complementary_poles_cancel (S : Finset ι) {σ : ι → ℂ} (hσ : ∀ i, σ i ≠ 0) :
    (∏ i, σ i) * (∏ i : {i // i ∉ S}, 1 / σ i) = ∏ i ∈ S, σ i := by
  have he : (∏ i, σ i) = (∏ i : S, σ i) * (∏ i : {i // i ∉ S}, σ i) := by
    have hp := (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S) σ).symm
    rw [activeFintype_eq S] at hp
    exact hp
  have hn : (∏ i : {i // i ∉ S}, σ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _hi => hσ i)
  rw [he]
  simp only [one_div, Finset.prod_inv_distrib]
  rw [mul_assoc, mul_inv_cancel₀ hn, mul_one, Finset.prod_coe_sort]

theorem finiteCornerRenormalized_eq_integral {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) {σ : ι → ℂ} (hσ : ∀ i, 0 < (σ i).re) :
    (∏ i, σ i) * finiteCornerIntegral f σ = finiteCornerRenormalized f σ := by
  rw [finiteCornerIntegral_pole_decomposition h hσ, Finset.mul_sum]
  unfold finiteCornerRenormalized
  apply Finset.sum_congr rfl
  intro S _hS
  rw [← mul_assoc, complementary_poles_cancel S (fun i => by
    intro hi
    simpa [hi] using hσ i)]

theorem finiteCornerRenormalized_at_zero (f : (ι → ℝ) → ℂ) :
    finiteCornerRenormalized f (fun _ => 0) = f (fun _ => 0) := by
  unfold finiteCornerRenormalized
  rw [Finset.sum_eq_single ∅]
  · simp [subsetMellinIntegral_empty]
  · intro S _hS hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rw [Finset.prod_eq_zero hi rfl, zero_mul]
  · simp

end YMEYM.FiniteCornerPoles20261005
