import PionToolkit.Gram

open YMEYM.ChiralSoftRegular YMEYM.FixedMetricSeriesGram208

namespace PionToolkit.Examples

/-- The fixed split metric realizes an off-diagonal entry that varies with the series variable. -/
theorem twoLegFormalGramRealization :
    let g : Matrix Bool Bool (PowerSeries ℚ) := fun i j =>
      if i = j then 0 else PowerSeries.C (3 : ℚ) + PowerSeries.X
    seriesMetric (fixedMetric (K := ℚ)) (seriesLeg g false) (seriesLeg g true) =
      PowerSeries.C (3 : ℚ) + PowerSeries.X := by
  intro g
  have hSymm : ∀ i j, g i j = g j i := by
    intro i j
    cases i <;> cases j <;> rfl
  exact seriesMetric_eq_gram g hSymm false true

/-- Opposite entries six and zero violate symmetry and give a pairing of three. -/
theorem asymmetricFormalGramCounterexample :
    let g : Matrix Bool Bool (PowerSeries ℚ) := fun
      | false, true => PowerSeries.C (6 : ℚ)
      | _, _ => 0
    g false true ≠ g true false ∧
    seriesMetric (fixedMetric (K := ℚ)) (seriesLeg g false) (seriesLeg g true) ≠ g false true := by
  intro g
  constructor
  · intro h
    have hCoeff := congrArg (fun f : PowerSeries ℚ => PowerSeries.constantCoeff f) h
    change PowerSeries.constantCoeff (PowerSeries.C (6 : ℚ)) =
      PowerSeries.constantCoeff (0 : PowerSeries ℚ) at hCoeff
    norm_num at hCoeff
  · intro h
    rw [seriesMetric_seriesLeg] at h
    have hCoeff := congrArg (fun f : PowerSeries ℚ => PowerSeries.constantCoeff f) h
    change PowerSeries.constantCoeff ((1 / 2 : ℚ) • (PowerSeries.C (6 : ℚ) + 0)) =
      PowerSeries.constantCoeff (PowerSeries.C (6 : ℚ)) at hCoeff
    simp only [add_zero, PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_C, smul_eq_mul]
      at hCoeff
    norm_num at hCoeff

end PionToolkit.Examples
