import YMEYM.CornerDirectionalCoefficients20261005
import YMEYM.PositiveKobaNielsenControls20261005

/-! Explicit positive-polynomial KN numerator instance. No numerator-control
or original-integral coefficient hypothesis is assumed. A complex linear
pullback permits dependent physical variables and negative unit weights. -/
noncomputable section
namespace YMEYM.PositiveKNPolynomialCoefficients20261005

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Filter Asymptotics MvPolynomial
open scoped BigOperators Topology
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.FiniteCornerPoles20261005 YMEYM.FiniteCornerParameters20261005
open YMEYM.FiniteCornerPeano20261005
open YMEYM.CornerPolynomialBlocks20261005 YMEYM.CornerDirectionalCoefficients20261005
open YMEYM.SingletonCornerFrechet20261005 (axisPoint)
open YMEYM.PositiveKobaNielsenControls20261005
open YMEYM.WorldsheetPeanoIdentities20261005 (HasRightCoefficients2 coefficients_const_mul)

variable {k m d l : ℕ}

def actualAxisParameterDerivative (U : Fin m → MvPolynomial (Fin k) ℝ)
    (H : MvPolynomial (Fin k) ℂ) (V : Fin d → MvPolynomial (Fin k) ℝ)
    (i : Fin k) (q : ParameterSpace m) (x : ℝ) : ParameterSpace m →L[ℂ] ℂ :=
  positiveKNParameterDerivative U H V q (axisPoint i x)

theorem positiveKN_actual_jointSecondJet
    (σ : ParameterSpace m →L[ℂ] (Fin k → ℂ))
    (U : Fin m → MvPolynomial (Fin k) ℝ) (H : MvPolynomial (Fin k) ℂ)
    (V : Fin d → MvPolynomial (Fin k) ℝ)
    (hU : ∀ j : Fin m, ∀ t ∈ closedCube, 0 < realPolynomialValue (U j) t)
    (hV : ∀ j : Fin d, ∀ t ∈ closedCube, 0 < realPolynomialValue (V j) t)
    (hU0 : ∀ j : Fin m, realPolynomialValue (U j) (fun _ => 0) = 1) :
    (fun q => finiteCornerRenormalized (positiveKN U H V q) (σ q) -
      actualCornerPeanoPolynomial σ (positiveKN U H V) (actualAxisParameterDerivative U H V) 0 0 q)
        =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2) := by
  obtain ⟨C,K,hcorner,haxis⟩ := positiveKN_controls U H V hU hV
  apply finiteCornerRenormalized_constantEndpoint_jointSecondJet σ
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1) hcorner haxis
  exact Eventually.of_forall (fun q =>
    (positiveKN_zero_space U H V hU0 q).trans (positiveKN_zero_space U H V hU0 0).symm)

theorem positiveKN_pullback_polynomial_on_line
    (σ : ParameterSpace m →L[ℂ] (Fin k → ℂ))
    (U : Fin m → MvPolynomial (Fin k) ℝ) (H : MvPolynomial (Fin k) ℂ)
    (V : Fin d → MvPolynomial (Fin k) ℝ)
    (A : ParameterSpace l →L[ℂ] ParameterSpace m) (a : ℂ) (s : ParameterSpace l) :
    actualCornerPeanoPolynomial σ (positiveKN U H V) (actualAxisParameterDerivative U H V) 0 0
      (A (a • s)) =
      eval s (linearPullback A (block0 (positiveKN U H V))) +
      a * eval s (linearPullback A (block1 σ (positiveKN U H V) 0)) +
      a ^ 2 * eval s (linearPullback A
        (block2 σ (positiveKN U H V) (actualAxisParameterDerivative U H V) 0)) := by
  simpa only [eval_linearPullback,map_smul] using
    actualPolynomial_on_line σ (positiveKN U H V) (actualAxisParameterDerivative U H V) 0 0 a (A s)

theorem positiveKN_pullback_rightCoefficients
    (σ : ParameterSpace m →L[ℂ] (Fin k → ℂ))
    (U : Fin m → MvPolynomial (Fin k) ℝ) (H : MvPolynomial (Fin k) ℂ)
    (V : Fin d → MvPolynomial (Fin k) ℝ)
    (hU : ∀ j : Fin m, ∀ t ∈ closedCube, 0 < realPolynomialValue (U j) t)
    (hV : ∀ j : Fin d, ∀ t ∈ closedCube, 0 < realPolynomialValue (V j) t)
    (hU0 : ∀ j : Fin m, realPolynomialValue (U j) (fun _ => 0) = 1)
    (A : ParameterSpace l →L[ℂ] ParameterSpace m) (s : ParameterSpace l) :
    HasRightCoefficients2 (fun a : ℝ =>
      finiteCornerRenormalized (positiveKN U H V (A ((a : ℂ) • s))) (σ (A ((a : ℂ) • s))))
      (eval s (linearPullback A (block0 (positiveKN U H V))))
      (eval s (linearPullback A (block1 σ (positiveKN U H V) 0)))
      (eval s (linearPullback A
        (block2 σ (positiveKN U H V) (actualAxisParameterDerivative U H V) 0))) :=
  actualCorner_pullback_hasRightCoefficients σ (positiveKN U H V)
    (actualAxisParameterDerivative U H V) 0 0
    (positiveKN_actual_jointSecondJet σ U H V hU hV hU0) A s

theorem positiveKN_pullback_denominator
    (σ : ParameterSpace m →L[ℂ] (Fin k → ℂ))
    (A : ParameterSpace l →L[ℂ] ParameterSpace m) (s : ParameterSpace l) :
    eval s (linearPullback A (exponentDenominator σ)) = ∏ i : Fin k, (σ.comp A) s i := by
  simp only [eval_linearPullback,eval_exponentDenominator,ContinuousLinearMap.comp_apply]

theorem positiveKN_normalizedIntegral_pullback_coefficients
    (σ : ParameterSpace m →L[ℂ] (Fin k → ℂ))
    (U : Fin m → MvPolynomial (Fin k) ℝ) (H : MvPolynomial (Fin k) ℂ)
    (V : Fin d → MvPolynomial (Fin k) ℝ)
    (hU : ∀ j : Fin m, ∀ t ∈ closedCube, 0 < realPolynomialValue (U j) t)
    (hV : ∀ j : Fin d, ∀ t ∈ closedCube, 0 < realPolynomialValue (V j) t)
    (hU0 : ∀ j : Fin m, realPolynomialValue (U j) (fun _ => 0) = 1)
    (A : ParameterSpace l →L[ℂ] ParameterSpace m) (s : ParameterSpace l)
    (hs : ∀ i : Fin k, 0 < ((σ.comp A) s i).re) :
    HasRightCoefficients2 (fun a : ℝ => (a : ℂ) ^ k *
      finiteCornerIntegral (positiveKN U H V (A ((a : ℂ) • s))) (σ (A ((a : ℂ) • s))))
      (eval s (linearPullback A (block0 (positiveKN U H V))) /
        eval s (linearPullback A (exponentDenominator σ)))
      (eval s (linearPullback A (block1 σ (positiveKN U H V) 0)) /
        eval s (linearPullback A (exponentDenominator σ)))
      (eval s (linearPullback A
        (block2 σ (positiveKN U H V) (actualAxisParameterDerivative U H V) 0)) /
        eval s (linearPullback A (exponentDenominator σ))) := by
  obtain ⟨C,K,hcorner,haxis⟩ := positiveKN_controls U H V hU hV
  have hj := positiveKN_actual_jointSecondJet σ U H V hU hV hU0
  have hc := coefficients_const_mul (∏ i : Fin k, σ (A s) i)⁻¹ _ _ _ _
    (actualCorner_hasRightCoefficients σ (positiveKN U H V)
      (actualAxisParameterDerivative U H V) 0 0 hj (A s))
  have he := normalizedIntegral_eventually_eq σ (by norm_num : 0 < (1 / 2 : ℝ)) hcorner (A s) hs
  have hc' := rightCoefficients_congr hc (by
    filter_upwards [he.symm] with a ha
    simpa only [div_eq_mul_inv,mul_comm] using ha)
  simpa only [eval_linearPullback,eval_exponentDenominator,map_smul,Fintype.card_fin,
    div_eq_mul_inv,mul_comm] using hc'

end YMEYM.PositiveKNPolynomialCoefficients20261005
