import YMEYM.ActualFivePointGeometry20261008
import YMEYM.LowPointCoefficientSeeds20261008

/-! A proved actual five-point finite Hamilton seed, including the original
chamber measure. Full 24-word five-point coefficient identification is not
installed as an input or asserted by this module. -/
namespace YMEYM.ActualFivePointSeed20261008
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open MeasureTheory Set Complex Filter
open scoped BigOperators Topology
open YMEYM.ActualFivePointGeometry20261008 YMEYM.LowPointCoefficientSeeds20261008
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007 YMEYM.ActualPeriodRightCoefficients20261007
open YMEYM.WorldsheetPeanoIdentities20261005 YMEYM.CornerDirectionalCoefficients20261005
open YMEYM.FivePointFiniteParameters20261005 YMEYM.FivePointGermBound20261005
open YMEYM.FivePointFinite20261005

theorem uv_integral_product (f : ℝ → ℝ → ℂ) :
    (∫ t : Fin 2 → ℝ in uvCube, f (t 0) (t 1)) =
      ∫ p : ℝ × ℝ, f p.1 p.2 ∂unitMeasure.prod unitMeasure := by
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hp := (volume_preserving_finTwoArrow ℝ).restrict_preimage
    (s := (Ioo (0:ℝ) 1) ×ˢ (Ioo (0:ℝ) 1)) (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [Measure.prod_restrict]
  simpa [e,uvCube,Set.preimage,MeasureSpace.volume,Measure.prod.measureSpace] using hp.integral_comp' (fun p : ℝ × ℝ => f p.1 p.2)

theorem actual_five_seed_eq_J (q : CommonParameter 2) (a : ℂ)
    (ha : a∈Good (fiveNaturalTable q)) : actualPeriod (a • q) fiveHamilton=J (fiveNaturalTable q) a := by
  rw [actual_five_seed_substitution,uv_integral_product]
  exact (full_J_eq_square _ a ha).symm

theorem actual_five_seed_line_eventually_eq (q : CommonParameter 2) :
    (fun a : ℝ => (a:ℂ)^2*actualPeriod ((a:ℂ) • q) fiveHamilton) =ᶠ[𝓝[>] (0:ℝ)]
      (fun a : ℝ => (a:ℂ)^2*J (fiveNaturalTable q) (a:ℂ)) := by
  have ha : Tendsto (fun a : ℝ => (a:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [ha.eventually (good_mem_nhds (fiveNaturalTable q))] with a ha
  rw [actual_five_seed_eq_J q (a:ℂ) ha]

theorem five_finite_right_coefficients (q : ℕ → ℕ → ℂ) :
    HasRightCoefficients2 (fun a : ℝ => (a:ℂ)^2*J q (a:ℂ)) 0 0 (riemannZeta 2) := by
  have ha : Tendsto (fun a : ℝ => (a:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hj : Tendsto (fun a : ℝ => J q (a:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (riemannZeta 2)) := by
    simpa only [J_zero,Function.comp_def] using (J_continuousAt_zero q).tendsto.comp ha
  have hn : ∀ᶠ a : ℝ in 𝓝[>] 0, (a:ℂ)≠0 := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact ofReal_ne_zero.mpr (ne_of_gt ha)
  refine ⟨by simpa using (ha.pow 2).mul hj,?_,?_⟩
  · apply (show Tendsto (fun a : ℝ => (a:ℂ)*J q (a:ℂ)) (𝓝[>] 0) (𝓝 0) from by simpa using ha.mul hj).congr'
    filter_upwards [hn] with a ha
    simp only [sub_zero]
    field_simp
  · apply hj.congr'
    filter_upwards [hn] with a ha
    simp [ha]

theorem actual_five_seed_right_coefficients (q : CommonParameter 2) :
    HasRightCoefficients2 (fun a : ℝ => (a:ℂ)^2*actualPeriod ((a:ℂ) • q) fiveHamilton)
      0 0 (riemannZeta 2) :=
  rightCoefficients_congr (five_finite_right_coefficients (fiveNaturalTable q))
    (actual_five_seed_line_eventually_eq q).symm

theorem actual_five_finite_seed (q : CommonParameter 2) (hq : q∈convergenceCone 2) :
    actualC0 q fiveHamilton=0 ∧ actualC1 q fiveHamilton=0 ∧ actualC2 q fiveHamilton=riemannZeta 2 :=
  right_coefficients_unique (actualPeriod_hasRightCoefficients2 q fiveHamilton hq)
    (actual_five_seed_right_coefficients q)

end
end YMEYM.ActualFivePointSeed20261008