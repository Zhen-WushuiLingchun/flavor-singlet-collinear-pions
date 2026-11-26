import YMEYM.FiniteCornerDifference20261005
import Mathlib.MeasureTheory.Integral.Pi

/-! Actual finite product Lebesgue Mellin integrals. Integrability is derived
from the mixed-derivative coordinate gains, including in empty dimension. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
open YMEYM.FiniteCornerDifference20261005

namespace YMEYM.FiniteCornerMellin20261005

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def openCube : Set (ι → ℝ) := Set.univ.pi (fun _ => Ioc (0 : ℝ) 1)

abbrev unitIntervalMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
abbrev cubeMeasure : Measure (ι → ℝ) := Measure.pi (fun _ : ι => unitIntervalMeasure)

def powerWeight (a : ι → ℂ) (t : ι → ℝ) : ℂ := ∏ i, (t i : ℂ) ^ a i

def coordinateProduct (S : Finset ι) (t : ι → ℝ) : ℂ := ∏ i ∈ S, (t i : ℂ)

def gainQuotient (S : Finset ι) (g : (ι → ℝ) → ℂ) (t : ι → ℝ) : ℂ :=
  g t / coordinateProduct S t

def shiftedExponents (S : Finset ι) (σ : ι → ℂ) (i : ι) : ℂ :=
  if i ∈ S then σ i else σ i - 1

def finiteCornerIntegral (f : (ι → ℝ) → ℂ) (σ : ι → ℂ) : ℂ :=
  ∫ t : ι → ℝ, powerWeight (fun i => σ i - 1) t * f t ∂cubeMeasure

def fullDifferenceRemainder (f : (ι → ℝ) → ℂ) (σ : ι → ℂ) : ℂ :=
  ∫ t : ι → ℝ, powerWeight (fun i => σ i - 1) t * delta Finset.univ f t ∂cubeMeasure

def subsetFullIntegral (S : Finset ι) (f : (ι → ℝ) → ℂ) (σ : ι → ℂ) : ℂ :=
  ∫ t : ι → ℝ, powerWeight (fun i => σ i - 1) t * faceDelta S f t ∂cubeMeasure

omit [Fintype ι] [DecidableEq ι] in
theorem mem_openCube {t : ι → ℝ} : t ∈ openCube ↔ ∀ i, t i ∈ Ioc (0 : ℝ) 1 := by
  simp only [openCube, Set.mem_pi, Set.mem_univ, forall_true_left]

omit [Fintype ι] [DecidableEq ι] in
theorem openCube_subset : (openCube : Set (ι → ℝ)) ⊆ closedCube := by
  intro t ht
  exact mem_closedCube.mpr (fun i => Ioc_subset_Icc_self (mem_openCube.mp ht i))

omit [DecidableEq ι] in
theorem cubeMeasure_eq_restrict :
    (cubeMeasure : Measure (ι → ℝ)) =
      (Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict openCube :=
  (Measure.restrict_pi_pi (fun _ : ι => (volume : Measure ℝ)) (fun _ => Ioc (0 : ℝ) 1)).symm

omit [DecidableEq ι] in
theorem ae_mem_openCube : ∀ᵐ t : ι → ℝ ∂cubeMeasure, t ∈ openCube := by
  rw [cubeMeasure_eq_restrict]
  exact ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))

omit [DecidableEq ι] in
theorem powerWeight_integrable {a : ι → ℂ} (ha : ∀ i, -1 < (a i).re) :
    Integrable (powerWeight a) cubeMeasure := by
  have hi : ∀ i : ι, Integrable (fun x : ℝ => (x : ℂ) ^ a i) unitIntervalMeasure := by
    intro i
    simpa only [IntegrableOn, unitIntervalMeasure, uIoc_of_le zero_le_one] using!
      (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) (r := a i) (ha i)).def'
  exact Integrable.fintype_prod (f := fun (i : ι) (x : ℝ) => (x : ℂ) ^ a i) hi

omit [DecidableEq ι] in
theorem powerWeight_continuousOn (a : ι → ℂ) :
    ContinuousOn (powerWeight a) openCube := by
  apply continuousOn_finsetProd
  intro i _hi t ht
  have hE : ContinuousAt (fun q : ι → ℝ => q i) t := (continuous_apply i).continuousAt
  exact ((Complex.continuousAt_ofReal_cpow_const (t i) (a i)
    (Or.inr (mem_openCube.mp ht i).1.ne')).comp
      (f := fun q : ι → ℝ => q i) (x := t) hE).continuousWithinAt

omit [DecidableEq ι] in
/-- Genuine finite product-power domination. -/
theorem bounded_weight_integrable {g : (ι → ℝ) → ℂ} {a : ι → ℂ} {C : ℝ}
    (hg : ContinuousOn g openCube) (hC : ∀ t ∈ openCube, ‖g t‖ ≤ C)
    (ha : ∀ i, -1 < (a i).re) :
    Integrable (fun t : ι → ℝ => powerWeight a t * g t) cubeMeasure := by
  have hF : AEStronglyMeasurable (fun t : ι → ℝ => powerWeight a t * g t) cubeMeasure := by
    rw [cubeMeasure_eq_restrict]
    exact ((powerWeight_continuousOn a).mul hg).aestronglyMeasurable
      (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))
  apply ((powerWeight_integrable ha).norm.const_mul C).mono' hF
  filter_upwards [ae_mem_openCube] with t ht
  rw [norm_mul]
  calc
    ‖powerWeight a t‖ * ‖g t‖ ≤ ‖powerWeight a t‖ * C :=
      mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)
    _ = C * ‖powerWeight a t‖ := mul_comm _ _

omit [Fintype ι] [DecidableEq ι] in
theorem coordinateProduct_norm (S : Finset ι) {t : ι → ℝ} (ht : t ∈ openCube) :
    ‖coordinateProduct S t‖ = ∏ i ∈ S, t i := by
  rw [coordinateProduct, norm_prod]
  apply Finset.prod_congr rfl
  intro i _hi
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mem_openCube.mp ht i).1]

omit [Fintype ι] [DecidableEq ι] in
theorem coordinateProduct_ne_zero (S : Finset ι) {t : ι → ℝ} (ht : t ∈ openCube) :
    coordinateProduct S t ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _hi
  exact Complex.ofReal_ne_zero.mpr (mem_openCube.mp ht i).1.ne'

omit [Fintype ι] [DecidableEq ι] in
theorem coordinateProduct_continuous (S : Finset ι) :
    Continuous (coordinateProduct S : (ι → ℝ) → ℂ) := by
  apply continuous_finsetProd
  intro i _hi
  exact Complex.continuous_ofReal.comp (continuous_apply i)

omit [Fintype ι] [DecidableEq ι] in
theorem gainQuotient_continuousOn (S : Finset ι) {g : (ι → ℝ) → ℂ}
    (hg : ContinuousOn g openCube) : ContinuousOn (gainQuotient S g) openCube :=
  hg.div (coordinateProduct_continuous S).continuousOn
    (fun _ ht => coordinateProduct_ne_zero S ht)

omit [Fintype ι] [DecidableEq ι] in
theorem gainQuotient_bound (S : Finset ι) {g : (ι → ℝ) → ℂ} {C : ℝ}
    (hC : ∀ t ∈ openCube, ‖g t‖ ≤ C * ∏ i ∈ S, t i)
    {t : ι → ℝ} (ht : t ∈ openCube) : ‖gainQuotient S g t‖ ≤ C := by
  rw [gainQuotient, norm_div, coordinateProduct_norm S ht]
  apply (div_le_iff₀ (Finset.prod_pos (fun i _hi => (mem_openCube.mp ht i).1))).mpr
  exact hC t ht

theorem shifted_weight_eq (S : Finset ι) (σ : ι → ℂ) {t : ι → ℝ} (ht : t ∈ openCube) :
    powerWeight (shiftedExponents S σ) t =
      powerWeight (fun i => σ i - 1) t * coordinateProduct S t := by
  have he : (∏ i, (t i : ℂ) ^ shiftedExponents S σ i) =
      ∏ i, (t i : ℂ) ^ (σ i - 1) * (if i ∈ S then (t i : ℂ) else 1) := by
    apply Finset.prod_congr rfl
    intro i _hi
    by_cases hiS : i ∈ S
    · have hp := Complex.cpow_add (σ i - 1) 1
        (Complex.ofReal_ne_zero.mpr (mem_openCube.mp ht i).1.ne')
      simpa only [shiftedExponents, ite_eq_left hiS, sub_add_cancel, Complex.cpow_one] using hp
    · simp [shiftedExponents, hiS]
  rw [powerWeight, he, Finset.prod_mul_distrib, Finset.prod_ite_mem_eq]
  rfl

/-- Coordinate gain gives actual L1 convergence with the exponent improved
by one in each subtracted coordinate. -/
theorem gained_weight_integrable (S : Finset ι) {g : (ι → ℝ) → ℂ} {C : ℝ} {σ : ι → ℂ}
    (hg : ContinuousOn g openCube)
    (hC : ∀ t ∈ openCube, ‖g t‖ ≤ C * ∏ i ∈ S, t i)
    (hσ : ∀ i, -1 < (shiftedExponents S σ i).re) :
    Integrable (fun t : ι → ℝ => powerWeight (fun i => σ i - 1) t * g t) cubeMeasure := by
  have hi := bounded_weight_integrable (gainQuotient_continuousOn S hg)
    (fun t ht => gainQuotient_bound S hC ht) hσ
  apply hi.congr
  filter_upwards [ae_mem_openCube] with t ht
  rw [shifted_weight_eq S σ ht, gainQuotient]
  field_simp [coordinateProduct_ne_zero S ht]

omit [DecidableEq ι] in
theorem finiteCornerIntegrand_integrable {f : (ι → ℝ) → ℂ}
    (hf : ContinuousOn f closedCube) {σ : ι → ℂ} (hσ : ∀ i, 0 < (σ i).re) :
    Integrable (fun t : ι → ℝ => powerWeight (fun i => σ i - 1) t * f t) cubeMeasure := by
  have hk : IsCompact (closedCube : Set (ι → ℝ)) := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hf
  apply bounded_weight_integrable (hf.mono openCube_subset)
    (fun t ht => hC t (openCube_subset ht))
  intro i
  simp only [Complex.sub_re, Complex.one_re]
  linarith [hσ i]

theorem fullDifferenceIntegrand_integrable {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) {σ : ι → ℂ} (hσ : ∀ i, -1 < (σ i).re) :
    Integrable (fun t : ι → ℝ => powerWeight (fun i => σ i - 1) t * delta Finset.univ f t)
      cubeMeasure := by
  apply gained_weight_integrable Finset.univ ((delta_continuousOn h.2.1 _).mono openCube_subset)
    (fun t ht => numerator_delta_bound h _ (openCube_subset ht))
  simpa only [shiftedExponents, Finset.mem_univ, ite_true] using hσ

theorem subsetFullIntegrand_integrable {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) (S : Finset ι) {σ : ι → ℂ}
    (hσ : ∀ i, -1 < (shiftedExponents S σ i).re) :
    Integrable (fun t : ι → ℝ => powerWeight (fun i => σ i - 1) t * faceDelta S f t)
      cubeMeasure :=
  gained_weight_integrable S ((faceDelta_continuousOn h.2.1 S).mono openCube_subset)
    (fun _t ht => faceDelta_bound h S (openCube_subset ht)) hσ

/-- A finite sum of genuinely convergent subset terms equals the original
integral on its positive convergence domain. -/
theorem finiteCornerIntegral_eq_subset_sum {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) {σ : ι → ℂ} (hσ : ∀ i, 0 < (σ i).re) :
    finiteCornerIntegral f σ = ∑ S ∈ Finset.univ.powerset, subsetFullIntegral S f σ := by
  have hi : ∀ S ∈ Finset.univ.powerset,
      Integrable (fun t : ι → ℝ => powerWeight (fun i => σ i - 1) t * faceDelta S f t) cubeMeasure := by
    intro S _hS
    apply subsetFullIntegrand_integrable h S
    intro i
    by_cases hi : i ∈ S
    · simp only [shiftedExponents, ite_eq_left hi]
      linarith [hσ i]
    · simp only [shiftedExponents, ite_eq_right hi, Complex.sub_re, Complex.one_re]
      linarith [hσ i]
  unfold finiteCornerIntegral subsetFullIntegral
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [numerator_faceDelta_sum f t, Finset.mul_sum]

end YMEYM.FiniteCornerMellin20261005
