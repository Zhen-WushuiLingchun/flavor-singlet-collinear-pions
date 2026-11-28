import PionToolkit.SoftJets

namespace PionToolkit.Examples.SoftJets

open YMEYM.CayleyTwoJet YMEYM.ChiralSoftRegular

private noncomputable def denominator : PowerSeries ℚ :=
  PowerSeries.C 3 + PowerSeries.X * PowerSeries.C 5

/-- The inverse of a regular propagator jet has the reciprocal constant and a signed slope. -/
theorem inverseRegularDenominator :
    Jet (inclusion denominator)⁻¹ (1 / 3 : ℚ) (-5 / 9) := by
  have h : Jet (inclusion denominator) (3 : ℚ) 5 := by
    simpa [denominator] using jet_series denominator
  have hInverse := h.inv (by norm_num)
  norm_num at hInverse ⊢
  exact hInverse

/-- A nonzero denominator with zero constant coefficient has no regular inverse jet. -/
theorem zeroConstantDenominatorCounterexample :
    let x := inclusion (PowerSeries.X * PowerSeries.C (5 : ℚ))
    Jet x 0 5 ∧ ¬ ∃ a b : ℚ, Jet x⁻¹ a b := by
  intro x
  have hJet : Jet x 0 5 := by
    refine ⟨PowerSeries.X * PowerSeries.C (5 : ℚ), rfl, ?_, ?_⟩
    · rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
    · exact (PowerSeries.coeff_succ_X_mul 0 (PowerSeries.C (5 : ℚ))).trans
        (PowerSeries.coeff_zero_C 5)
  refine ⟨hJet, ?_⟩
  rintro ⟨a, b, hInverse⟩
  have hNonzero : x ≠ 0 := by
    intro hx
    have hZero : Jet x 0 0 := by
      rw [hx]
      exact jet_zero
    have hSlope := (hJet.unique hZero).2
    norm_num at hSlope
  have hProduct := hJet.mul hInverse
  rw [mul_inv_cancel₀ hNonzero] at hProduct
  have hConstant := (hProduct.unique jet_one).1
  norm_num at hConstant

end PionToolkit.Examples.SoftJets
