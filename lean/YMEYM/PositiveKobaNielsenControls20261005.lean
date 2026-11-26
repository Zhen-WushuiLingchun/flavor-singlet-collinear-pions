import YMEYM.SmoothAxisControls20261005
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A genuine finite KN numerator with actual positive real polynomial
units and a fixed complex-polynomial / positive-unit-product prefactor.
Positivity alone yields an open smooth neighborhood, true real mixed
derivatives, true complex parameter derivatives, and compact uniform bounds. -/

noncomputable section
open Set
open scoped BigOperators Topology ContDiff
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerParameters20261005
open YMEYM.ControlledVectorEndpoint20261005 (ControlledVectorEndpointFamily)
open YMEYM.SingletonCornerFrechet20261005 (axisPoint axisFamily)
open YMEYM.SmoothCornerControls20261005 YMEYM.SmoothAxisControls20261005

namespace YMEYM.PositiveKobaNielsenControls20261005

abbrev SpatialSpace (k : ℕ) := Fin k → ℝ

def realPolynomialValue {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (t : SpatialSpace k) : ℝ :=
  MvPolynomial.eval t p

def complexPolynomialValue {k : ℕ} (p : MvPolynomial (Fin k) ℂ) (t : SpatialSpace k) : ℂ :=
  MvPolynomial.eval (fun i => (t i : ℂ)) p

def fixedUnitPrefactor {k d : ℕ} (H : MvPolynomial (Fin k) ℂ)
    (V : Fin d → MvPolynomial (Fin k) ℝ) (t : SpatialSpace k) : ℂ :=
  complexPolynomialValue H t / ∏ j : Fin d, (realPolynomialValue (V j) t : ℂ)

def unitLogFunctional {k m : ℕ} (U : Fin m → MvPolynomial (Fin k) ℝ)
    (t : SpatialSpace k) : ParameterSpace m →L[ℂ] ℂ :=
  ∑ a : Fin m, (Real.log (realPolynomialValue (U a) t) : ℂ) • ContinuousLinearMap.proj a

def positiveKN {k m d : ℕ} (U : Fin m → MvPolynomial (Fin k) ℝ)
    (H : MvPolynomial (Fin k) ℂ) (V : Fin d → MvPolynomial (Fin k) ℝ)
    (q : ParameterSpace m) (t : SpatialSpace k) : ℂ :=
  fixedUnitPrefactor H V t * Complex.exp (unitLogFunctional U t q)

def positiveKNParameterDerivative {k m d : ℕ} (U : Fin m → MvPolynomial (Fin k) ℝ)
    (H : MvPolynomial (Fin k) ℂ) (V : Fin d → MvPolynomial (Fin k) ℝ)
    (q : ParameterSpace m) (t : SpatialSpace k) : ParameterSpace m →L[ℂ] ℂ :=
  positiveKN U H V q t • unitLogFunctional U t

def positiveUnitDomain {k m d : ℕ} (U : Fin m → MvPolynomial (Fin k) ℝ)
    (V : Fin d → MvPolynomial (Fin k) ℝ) : Set (SpatialSpace k) :=
  {t | (∀ a : Fin m, 0 < realPolynomialValue (U a) t) ∧
    ∀ j : Fin d, 0 < realPolynomialValue (V j) t}

theorem realPolynomialValue_contDiff {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    ContDiff ℝ ∞ (realPolynomialValue p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact ((AnalyticOnNhd.eval_mvPolynomial p) t (mem_univ t)).contDiffAt

theorem complexPolynomialValue_contDiff {k : ℕ} (p : MvPolynomial (Fin k) ℂ) :
    ContDiff ℝ ∞ (complexPolynomialValue p) := by
  let coord : Fin k → SpatialSpace k →L[ℝ] ℂ :=
    fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have ha := (AnalyticOnNhd.eval_continuousLinearMap' coord p) t (mem_univ t)
  exact ha.contDiffAt

theorem positiveUnitDomain_isOpen {k m d : ℕ} (U : Fin m → MvPolynomial (Fin k) ℝ)
    (V : Fin d → MvPolynomial (Fin k) ℝ) : IsOpen (positiveUnitDomain U V) := by
  have hU : IsOpen (⋂ a : Fin m, {t : SpatialSpace k | 0 < realPolynomialValue (U a) t}) :=
    isOpen_iInter_of_finite
    (fun a : Fin m => isOpen_lt continuous_const (realPolynomialValue_contDiff (U a)).continuous)
  have hV : IsOpen (⋂ j : Fin d, {t : SpatialSpace k | 0 < realPolynomialValue (V j) t}) :=
    isOpen_iInter_of_finite
    (fun j : Fin d => isOpen_lt continuous_const (realPolynomialValue_contDiff (V j)).continuous)
  convert hU.inter hV using 1
  ext t
  simp [positiveUnitDomain]

theorem closedCube_subset_positiveUnitDomain {k m d : ℕ}
    {U : Fin m → MvPolynomial (Fin k) ℝ} {V : Fin d → MvPolynomial (Fin k) ℝ}
    (hU : ∀ a : Fin m, ∀ t ∈ closedCube, 0 < realPolynomialValue (U a) t)
    (hV : ∀ j : Fin d, ∀ t ∈ closedCube, 0 < realPolynomialValue (V j) t) :
    closedCube ⊆ positiveUnitDomain U V :=
  fun t ht => ⟨fun a => hU a t ht, fun j => hV j t ht⟩

theorem unitLogFunctional_apply {k m : ℕ} (U : Fin m → MvPolynomial (Fin k) ℝ)
    (t : SpatialSpace k) (q : ParameterSpace m) :
    unitLogFunctional U t q = ∑ a : Fin m, q a * (Real.log (realPolynomialValue (U a) t) : ℂ) := by
  simp [unitLogFunctional, mul_comm]

/-- For each real spatial point this is a true complex Frechet parameter
derivative. It follows from exp of an explicit complex continuous linear
functional, independently of real spatial smoothness. -/
theorem positiveKN_hasFDerivAt_parameter {k m d : ℕ}
    (U : Fin m → MvPolynomial (Fin k) ℝ) (H : MvPolynomial (Fin k) ℂ)
    (V : Fin d → MvPolynomial (Fin k) ℝ) (q : ParameterSpace m) (t : SpatialSpace k) :
    HasFDerivAt (fun p => positiveKN U H V p t) (positiveKNParameterDerivative U H V q t) q := by
  have hd := (((unitLogFunctional U t).hasFDerivAt (x := q)).cexp).const_mul (fixedUnitPrefactor H V t)
  simpa only [positiveKN, positiveKNParameterDerivative, smul_smul, mul_comm] using! hd

theorem unitLogFunctional_contDiffAt {k m : ℕ} {U : Fin m → MvPolynomial (Fin k) ℝ}
    {t : SpatialSpace k} (hU : ∀ a : Fin m, 0 < realPolynomialValue (U a) t) :
    ContDiffAt ℝ ∞ (unitLogFunctional U) t := by
  apply ContDiffAt.sum
  intro a _ha
  have hlog : ContDiffAt ℝ ∞ (fun v => (Real.log (realPolynomialValue (U a) v) : ℂ)) t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t
      ((realPolynomialValue_contDiff (U a)).contDiffAt.log (ne_of_gt (hU a)))
  exact hlog.smul contDiffAt_const

theorem fixedUnitPrefactor_contDiffAt {k d : ℕ} (H : MvPolynomial (Fin k) ℂ)
    {V : Fin d → MvPolynomial (Fin k) ℝ} {t : SpatialSpace k}
    (hV : ∀ j : Fin d, 0 < realPolynomialValue (V j) t) :
    ContDiffAt ℝ ∞ (fixedUnitPrefactor H V) t := by
  have hprod : ContDiffAt ℝ ∞ (fun v => ∏ j : Fin d, (realPolynomialValue (V j) v : ℂ)) t := by
    apply contDiffAt_prod
    intro j _hj
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp t (realPolynomialValue_contDiff (V j)).contDiffAt
  have hne : (∏ j : Fin d, (realPolynomialValue (V j) t : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _hj => Complex.ofReal_ne_zero.mpr (ne_of_gt (hV j)))
  simpa only [fixedUnitPrefactor, div_eq_mul_inv] using!
    (complexPolynomialValue_contDiff H).contDiffAt.mul (hprod.inv hne)

theorem positiveKN_contDiffAt {k m d : ℕ} (U : Fin m → MvPolynomial (Fin k) ℝ)
    (H : MvPolynomial (Fin k) ℂ) (V : Fin d → MvPolynomial (Fin k) ℝ)
    {z : ParameterSpace m × SpatialSpace k} (hz : z.2 ∈ positiveUnitDomain U V) :
    ContDiffAt ℝ ∞ (Function.uncurry (positiveKN U H V)) z := by
  change ContDiffAt ℝ ∞ (fun p : ParameterSpace m × SpatialSpace k =>
    fixedUnitPrefactor H V p.2 * Complex.exp (unitLogFunctional U p.2 p.1)) z
  simp_rw [unitLogFunctional_apply]
  have hp : ContDiffAt ℝ ∞ (fun p : ParameterSpace m × SpatialSpace k => fixedUnitPrefactor H V p.2) z :=
    (fixedUnitPrefactor_contDiffAt H hz.2).comp z contDiffAt_snd
  have he : ContDiffAt ℝ ∞ (fun p : ParameterSpace m × SpatialSpace k =>
      ∑ a : Fin m, p.1 a * (Real.log (realPolynomialValue (U a) p.2) : ℂ)) z := by
    apply ContDiffAt.sum
    intro a _ha
    have hq : ContDiffAt ℝ ∞ (fun p : ParameterSpace m × SpatialSpace k => p.1 a) z :=
      (contDiffAt_apply ℝ ℂ a z.1).comp z contDiffAt_fst
    have ht : ContDiffAt ℝ ∞ (fun p : ParameterSpace m × SpatialSpace k =>
        (Real.log (realPolynomialValue (U a) p.2) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (((realPolynomialValue_contDiff (U a)).contDiffAt.comp z contDiffAt_snd).log
          (ne_of_gt (hz.1 a)))
    exact hq.mul ht
  exact hp.mul he.cexp

theorem positiveKNParameterDerivative_contDiffAt {k m d : ℕ}
    (U : Fin m → MvPolynomial (Fin k) ℝ) (H : MvPolynomial (Fin k) ℂ)
    (V : Fin d → MvPolynomial (Fin k) ℝ)
    {z : ParameterSpace m × SpatialSpace k} (hz : z.2 ∈ positiveUnitDomain U V) :
    ContDiffAt ℝ ∞ (Function.uncurry (positiveKNParameterDerivative U H V)) z :=
  (positiveKN_contDiffAt U H V hz).smul ((unitLogFunctional_contDiffAt hz.1).comp z contDiffAt_snd)

theorem positiveKN_contDiffOn {k m d : ℕ} (U : Fin m → MvPolynomial (Fin k) ℝ)
    (H : MvPolynomial (Fin k) ℂ) (V : Fin d → MvPolynomial (Fin k) ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (positiveKN U H V)) (univ ×ˢ positiveUnitDomain U V) :=
  fun _ hz => (positiveKN_contDiffAt U H V hz.2).contDiffWithinAt

theorem positiveKNParameterDerivative_contDiffOn {k m d : ℕ}
    (U : Fin m → MvPolynomial (Fin k) ℝ) (H : MvPolynomial (Fin k) ℂ)
    (V : Fin d → MvPolynomial (Fin k) ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (positiveKNParameterDerivative U H V))
      (univ ×ˢ positiveUnitDomain U V) :=
  fun _ hz => (positiveKNParameterDerivative_contDiffAt U H V hz.2).contDiffWithinAt

/-- Concrete numerator instantiation: polynomial data and positivity on
the closed cube produce both control families for the same actual KN/PT
numerator. Every derivative is explicit; every uniform bound is constructed
from compactness. No controls, difference bounds, or integral properties
are inputs. The radius is explicitly one half. -/
theorem positiveKN_controls {k m d : ℕ} (U : Fin m → MvPolynomial (Fin k) ℝ)
    (H : MvPolynomial (Fin k) ℂ) (V : Fin d → MvPolynomial (Fin k) ℝ)
    (hU : ∀ a : Fin m, ∀ t ∈ closedCube, 0 < realPolynomialValue (U a) t)
    (hV : ∀ j : Fin d, ∀ t ∈ closedCube, 0 < realPolynomialValue (V j) t) :
    ∃ C : Finset (Fin k) → ℝ, ∃ K : Fin k → ℝ,
      ParameterCornerControls (Metric.ball (0 : ParameterSpace m) (1 / 2 : ℝ)) (positiveKN U H V)
        (fun q S => squareFreeDerivative (positiveKN U H V) S q) C ∧
      ∀ i : Fin k,
        ControlledVectorEndpointFamily (axisFamily i (positiveKN U H V))
          (axisSpatialDerivative (positiveKN U H V) i)
          (fun q x => positiveKNParameterDerivative U H V q (axisPoint i x))
          (axisSpatialDerivative (positiveKNParameterDerivative U H V) i) (1 / 2 : ℝ) (K i) := by
  have hopen := positiveUnitDomain_isOpen U V
  have hcube := closedCube_subset_positiveUnitDomain hU hV
  have hf := positiveKN_contDiffOn U H V
  have hFq := positiveKNParameterDerivative_contDiffOn U H V
  obtain ⟨C, hC⟩ := exists_parameterCornerControls_of_smooth hopen hcube hf
  obtain ⟨K, hK⟩ := exists_axisControlledFamilies_of_smooth hopen hcube hf hFq
    (fun q t _ht => positiveKN_hasFDerivAt_parameter U H V q t)
  exact ⟨C, K, hC, hK⟩

/-- The actual endpoint value is constant when every logarithmic unit is
one at the origin. No assumption about an integral or its jet is needed. -/
theorem positiveKN_zero_space {k m d : ℕ} (U : Fin m → MvPolynomial (Fin k) ℝ)
    (H : MvPolynomial (Fin k) ℂ) (V : Fin d → MvPolynomial (Fin k) ℝ)
    (hU0 : ∀ a : Fin m, realPolynomialValue (U a) (fun _ => 0) = 1) (q : ParameterSpace m) :
    positiveKN U H V q (fun _ => 0) = fixedUnitPrefactor H V (fun _ => 0) := by
  simp [positiveKN, unitLogFunctional_apply, hU0]

end YMEYM.PositiveKobaNielsenControls20261005
