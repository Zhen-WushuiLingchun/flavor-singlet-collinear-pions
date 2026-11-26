import YMEYM.PositiveKNPolynomialCoefficients20261005
import YMEYM.FiniteCornerFace20261005

/-! Read coefficients on the exact zero-exponent face, without exchanging
an alpha limit with a transverse limit. The final KN instance derives its
jet from the actual positive-polynomial numerator. -/
noncomputable section
namespace YMEYM.FaceCoefficientBridge20261008
set_option autoImplicit false
open Filter MvPolynomial
open scoped Topology BigOperators
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.FiniteCornerPoles20261005
open YMEYM.FiniteCornerFace20261005 YMEYM.FiniteCornerParameters20261005
open YMEYM.CornerPolynomialBlocks20261005 YMEYM.CornerDirectionalCoefficients20261005
open YMEYM.PositiveKobaNielsenControls20261005 YMEYM.PositiveKNPolynomialCoefficients20261005
open YMEYM.WorldsheetPeanoIdentities20261005

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m l k d : ℕ}

theorem renormalized_line_face
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (A : ParameterSpace l →L[ℂ] ParameterSpace m) (s : ParameterSpace l)
    (v : ι) (hv : σ (A s) v = 0) (a : ℂ) :
    finiteCornerRenormalized (f (A (a • s))) (σ (A (a • s))) =
      finiteCornerRenormalized (faceNumerator v (f (A (a • s))))
        (faceExponent v (σ (A (a • s)))) := by
  apply finiteCornerRenormalized_face
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, hv, mul_zero]

theorem coefficients_on_exact_face
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (A : ParameterSpace l →L[ℂ] ParameterSpace m) (s : ParameterSpace l)
    (v : ι) (hv : σ (A s) v = 0) (c0 c1 c2 : ℂ)
    (hc : HasRightCoefficients2
      (fun a : ℝ => finiteCornerRenormalized (f (A ((a : ℂ) • s)))
        (σ (A ((a : ℂ) • s)))) c0 c1 c2) :
    HasRightCoefficients2
      (fun a : ℝ => finiteCornerRenormalized
        (faceNumerator v (f (A ((a : ℂ) • s))))
        (faceExponent v (σ (A ((a : ℂ) • s))))) c0 c1 c2 := by
  exact rightCoefficients_congr hc
    (Eventually.of_forall (fun a => renormalized_line_face σ f A s v hv (a : ℂ)))

/-- The coefficients on the cut are derived from the actual KN jet, not assumed. -/
theorem positiveKN_exact_face_coefficients
    (σ : ParameterSpace m →L[ℂ] (Fin k → ℂ))
    (U : Fin m → MvPolynomial (Fin k) ℝ) (H : MvPolynomial (Fin k) ℂ)
    (V : Fin d → MvPolynomial (Fin k) ℝ)
    (hU : ∀ j : Fin m, ∀ t ∈ closedCube, 0 < realPolynomialValue (U j) t)
    (hV : ∀ j : Fin d, ∀ t ∈ closedCube, 0 < realPolynomialValue (V j) t)
    (hU0 : ∀ j : Fin m, realPolynomialValue (U j) (fun _ => 0) = 1)
    (A : ParameterSpace l →L[ℂ] ParameterSpace m) (s : ParameterSpace l)
    (v : Fin k) (hv : σ (A s) v = 0) :
    HasRightCoefficients2
      (fun a : ℝ => finiteCornerRenormalized
        (faceNumerator v (positiveKN U H V (A ((a : ℂ) • s))))
        (faceExponent v (σ (A ((a : ℂ) • s)))))
      (eval s (linearPullback A (block0 (positiveKN U H V))))
      (eval s (linearPullback A (block1 σ (positiveKN U H V) 0)))
      (eval s (linearPullback A
        (block2 σ (positiveKN U H V) (actualAxisParameterDerivative U H V) 0))) :=
  coefficients_on_exact_face σ (positiveKN U H V) A s v hv _ _ _
    (positiveKN_pullback_rightCoefficients σ U H V hU hV hU0 A s)


/-- The remaining exponents normalize the genuine face integral. -/
theorem normalizedFace_eventually_eq
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hcorner : ParameterCornerControls (Metric.ball 0 ρ) f D C)
    (s : ParameterSpace m) (v : ι) (hv : σ s v = 0)
    (hs : ∀ i : FaceIndex v, 0 < (σ s i).re) :
    (fun a : ℝ => (a : ℂ) ^ Fintype.card (FaceIndex v) *
      finiteCornerIntegral (faceNumerator v (f ((a : ℂ) • s)))
        (faceExponent v (σ ((a : ℂ) • s)))) =ᶠ[𝓝[>] (0 : ℝ)]
    (fun a => finiteCornerRenormalized (f ((a : ℂ) • s)) (σ ((a : ℂ) • s)) /
      (∏ i : FaceIndex v, σ s i)) := by
  have hd : (∏ i : FaceIndex v, σ s i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ hz
    have hi := hs i
    simp only [hz, Complex.zero_re, lt_self_iff_false] at hi
  have hb := (parameterLine_tendsto s).eventually (Metric.ball_mem_nhds 0 hρ)
  filter_upwards [hb, self_mem_nhdsWithin] with a ha hapos
  have hz : σ ((a : ℂ) • s) v = 0 := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hv, mul_zero]
  have hpositive : ∀ i : FaceIndex v, 0 < (faceExponent v (σ ((a : ℂ) • s)) i).re := by
    intro i
    simpa [faceExponent, map_smul, Pi.smul_apply, smul_eq_mul] using mul_pos hapos (hs i)
  have he := finiteCornerRenormalized_face_eq_integral (hcorner.2 _ ha) v hz hpositive
  have hp : (∏ i : FaceIndex v, faceExponent v (σ ((a : ℂ) • s)) i) =
      (a : ℂ) ^ Fintype.card (FaceIndex v) * ∏ i : FaceIndex v, σ s i := by
    simp only [faceExponent, map_smul, Pi.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hp] at he
  apply (eq_div_iff hd).mpr
  rw [he]
  ring

/-- No transverse/alpha limit exchange is used. -/
theorem positiveKN_normalized_face_coefficients
    (σ : ParameterSpace m →L[ℂ] (Fin k → ℂ))
    (U : Fin m → MvPolynomial (Fin k) ℝ) (H : MvPolynomial (Fin k) ℂ)
    (V : Fin d → MvPolynomial (Fin k) ℝ)
    (hU : ∀ j : Fin m, ∀ t ∈ closedCube, 0 < realPolynomialValue (U j) t)
    (hV : ∀ j : Fin d, ∀ t ∈ closedCube, 0 < realPolynomialValue (V j) t)
    (hU0 : ∀ j : Fin m, realPolynomialValue (U j) (fun _ => 0) = 1)
    (A : ParameterSpace l →L[ℂ] ParameterSpace m) (s : ParameterSpace l)
    (v : Fin k) (hv : σ (A s) v = 0)
    (hs : ∀ i : FaceIndex v, 0 < (σ (A s) i).re) :
    HasRightCoefficients2
      (fun a : ℝ => (a : ℂ) ^ Fintype.card (FaceIndex v) *
        finiteCornerIntegral (faceNumerator v (positiveKN U H V (A ((a : ℂ) • s))))
          (faceExponent v (σ (A ((a : ℂ) • s)))))
      (eval s (linearPullback A (block0 (positiveKN U H V))) / ∏ i : FaceIndex v, σ (A s) i)
      (eval s (linearPullback A (block1 σ (positiveKN U H V) 0)) / ∏ i : FaceIndex v, σ (A s) i)
      (eval s (linearPullback A
        (block2 σ (positiveKN U H V) (actualAxisParameterDerivative U H V) 0)) /
          ∏ i : FaceIndex v, σ (A s) i) := by
  obtain ⟨C, K, hcorner, haxis⟩ := positiveKN_controls U H V hU hV
  have hc := coefficients_const_mul (∏ i : FaceIndex v, σ (A s) i)⁻¹ _ _ _ _
    (positiveKN_pullback_rightCoefficients σ U H V hU hV hU0 A s)
  have he := normalizedFace_eventually_eq σ (by norm_num : (0 : ℝ) < 1 / 2)
    hcorner (A s) v hv hs
  simp only [← map_smul] at he
  apply rightCoefficients_congr _ he.symm
  simpa only [div_eq_mul_inv, mul_comm] using hc

end YMEYM.FaceCoefficientBridge20261008
end
