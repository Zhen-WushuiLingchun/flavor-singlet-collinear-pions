import YMEYM.LowPointIntegralDictionary20261008

/-! Actual original-period seeds, identified by uniqueness of proved right
coefficients after literal integral dictionaries. The raw integral at alpha=0
is never silently replaced by a meromorphic germ. -/
namespace YMEYM.LowPointCoefficientSeeds20261008
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open MeasureTheory Set Complex Filter Asymptotics
open scoped BigOperators Topology
open YMEYM.LowPointIntegralDictionary20261008
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007 YMEYM.ActualPeriodRightCoefficients20261007
open YMEYM.WorldsheetPeanoIdentities20261005 YMEYM.CornerDirectionalCoefficients20261005
open YMEYM.FourPointBeta20261005 YMEYM.FourPointOrderedSeeds20261005

theorem right_coefficients_unique {f : ℝ → ℂ} {c0 c1 c2 d0 d1 d2 : ℂ}
    (hc : HasRightCoefficients2 f c0 c1 c2) (hd : HasRightCoefficients2 f d0 d1 d2) :
    c0=d0 ∧ c1=d1 ∧ c2=d2 := by
  have h0 : c0=d0 := tendsto_nhds_unique hc.1 hd.1
  have h1 : c1=d1 := by
    rw [←h0] at hd
    exact tendsto_nhds_unique hc.2.1 hd.2.1
  have h2 : c2=d2 := by
    rw [←h0,←h1] at hd
    exact tendsto_nhds_unique hc.2.2 hd.2.2
  exact ⟨h0,h1,h2⟩

/-- An actual scalar analytic series yields three nested positive-ray limits. -/
theorem scalar_series_right_coefficients (f : ℂ → ℂ) (c : ℕ → ℂ)
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0) :
    HasRightCoefficients2 (fun a : ℝ => f (a:ℂ)) (c 0) (c 1) (c 2) := by
  have hb : (fun z : ℂ => f z-(c 0+z*c 1+z^2*c 2)) =O[𝓝 0] (fun z => ‖z‖^3) := by
    simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hf.isBigO_sub_partialSum_pow 3
  have ho := hb.trans_isLittleO (isLittleO_norm_pow_norm_pow (by norm_num : 2<3))
  have hden : (fun z : ℂ => ‖z‖^2) =O[𝓝 0] (fun z => z^2) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with z
    simp [norm_pow]
  have hr := (ho.trans_isBigO hden).tendsto_div_nhds_zero
  have ha : Tendsto (fun a : ℝ => (a:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact rightCoefficients_of_remainder _ _ _ _ (hr.comp ha)

theorem constant_right_coefficients (c : ℂ) : HasRightCoefficients2 (fun _ => c) c 0 0 := by
  simp only [HasRightCoefficients2, sub_self, mul_zero, zero_div]
  exact ⟨tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩

theorem actual_three_coefficients (q : CommonParameter 0) (Q : Equiv.Perm (CommonPoint 0)) :
    actualC0 q Q = threeOrientation Q ∧ actualC1 q Q=0 ∧ actualC2 q Q=0 := by
  apply right_coefficients_unique (actualPeriod_hasRightCoefficients2 q Q (zero_convergenceCone q))
  simpa only [pow_zero, one_mul, actualPeriod_zero] using constant_right_coefficients (threeOrientation Q)

theorem actualC1_three (q : CommonParameter 0) (Q : Equiv.Perm (CommonPoint 0)) :
    actualC1 q Q=0 := (actual_three_coefficients q Q).2.1

theorem gammaRatio_right_coefficients (s t : ℂ) :
    HasRightCoefficients2 (fun a : ℝ => gammaRatio s t (a:ℂ)) 1 0 (-riemannZeta 2*s*t) := by
  simpa only [gammaTaylorCoefficients_zero, gammaTaylorCoefficients_one, gammaTaylorCoefficients_two]
    using scalar_series_right_coefficients _ _ (gammaRatio_hasFPowerSeriesAt s t)

def fourLeading (q : CommonParameter 1) (Q : Equiv.Perm (CommonPoint 1)) : ℂ :=
  regularZ (fourWord Q) (q pair01) (q pair12) 0

theorem actual_four_line_eq_regular (q : CommonParameter 1)
    (Q : Equiv.Perm (CommonPoint 1)) (hq : q ∈ convergenceCone 1) (a : ℝ) (ha : 0<a) :
    (a:ℂ)^1 * actualPeriod ((a:ℂ) • q) Q = regularZ (fourWord Q) (q pair01) (q pair12) (a:ℂ) := by
  rw [pow_one, actualPeriod_one_orderedDisk]
  exact ordered_all_eq_regular _ (fourWord_perm Q) (one_cone_bothConvergent q hq a ha)

theorem actual_four_right_coefficients (q : CommonParameter 1)
    (Q : Equiv.Perm (CommonPoint 1)) (hq : q ∈ convergenceCone 1) :
    HasRightCoefficients2 (fun a : ℝ => (a:ℂ)^1 * actualPeriod ((a:ℂ) • q) Q)
      (fourLeading q Q) 0 (fourLeading q Q * (-riemannZeta 2*q pair01*q pair12)) := by
  have hc := coefficients_const_mul (fourLeading q Q) _ _ _ _ (gammaRatio_right_coefficients (q pair01) (q pair12))
  simp only [mul_one,mul_zero] at hc
  apply rightCoefficients_congr hc
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [actual_four_line_eq_regular q Q hq a ha]
  simp [fourLeading,regularZ,gammaRatio_zero]

theorem actual_four_coefficients (q : CommonParameter 1)
    (Q : Equiv.Perm (CommonPoint 1)) (hq : q ∈ convergenceCone 1) :
    actualC0 q Q=fourLeading q Q ∧ actualC1 q Q=0 ∧
      actualC2 q Q=fourLeading q Q * (-riemannZeta 2*q pair01*q pair12) :=
  right_coefficients_unique (actualPeriod_hasRightCoefficients2 q Q hq)
    (actual_four_right_coefficients q Q hq)

theorem actualC1_four (q : CommonParameter 1)
    (Q : Equiv.Perm (CommonPoint 1)) (hq : q ∈ convergenceCone 1) : actualC1 q Q=0 :=
  (actual_four_coefficients q Q hq).2.1

theorem actual_four_same_seed (q : CommonParameter 1) (Q : Equiv.Perm (CommonPoint 1))
    (hq : q ∈ convergenceCone 1) (hQ : fourWord Q=[1,2,3] ∨ fourWord Q=[3,2,1]) :
    actualC0 q Q=1/q pair01+1/q pair12 ∧ actualC1 q Q=0 ∧
      actualC2 q Q=-riemannZeta 2*(q pair01+q pair12) := by
  obtain ⟨hs,ht⟩ := one_cone_endpoint_positive q hq
  have hs0 : q pair01 ≠ 0 := fun h => by simp [h] at hs
  have ht0 : q pair12 ≠ 0 := fun h => by simp [h] at ht
  have hc := actual_four_coefficients q Q hq
  rcases hQ with hQ|hQ
  all_goals
    simp [fourLeading,regularZ,hQ,gammaRatio_zero] at hc
    refine ⟨by simpa only [one_div] using hc.1,hc.2.1,?_⟩
    rw [hc.2.2]
    field_simp
    ring

theorem actual_four_s_seed (q : CommonParameter 1) (Q : Equiv.Perm (CommonPoint 1))
    (hq : q ∈ convergenceCone 1) (hQ : fourWord Q=[3,1,2] ∨ fourWord Q=[2,1,3]) :
    actualC0 q Q=-1/q pair01 ∧ actualC1 q Q=0 ∧ actualC2 q Q=riemannZeta 2*q pair12 := by
  have hs := (one_cone_endpoint_positive q hq).1
  have hs0 : q pair01 ≠ 0 := fun h => by simp [h] at hs
  have hc := actual_four_coefficients q Q hq
  rcases hQ with hQ|hQ
  all_goals
    simp [fourLeading,regularZ,hQ,gammaRatio_zero] at hc
    refine ⟨by simpa only [one_div] using hc.1,hc.2.1,?_⟩
    rw [hc.2.2]
    field_simp

theorem actual_four_t_seed (q : CommonParameter 1) (Q : Equiv.Perm (CommonPoint 1))
    (hq : q ∈ convergenceCone 1) (hQ : fourWord Q=[1,3,2] ∨ fourWord Q=[2,3,1]) :
    actualC0 q Q=-1/q pair12 ∧ actualC1 q Q=0 ∧ actualC2 q Q=riemannZeta 2*q pair01 := by
  have ht := (one_cone_endpoint_positive q hq).2
  have ht0 : q pair12 ≠ 0 := fun h => by simp [h] at ht
  have hc := actual_four_coefficients q Q hq
  rcases hQ with hQ|hQ
  all_goals
    simp [fourLeading,regularZ,hQ,gammaRatio_zero] at hc
    refine ⟨by simpa only [one_div] using hc.1,hc.2.1,?_⟩
    rw [hc.2.2]
    field_simp


theorem actual_three_forward (q : CommonParameter 0) (Q : Equiv.Perm (CommonPoint 0)) (hQ : Q 0=0) :
    actualC0 q Q=-1 ∧ actualC1 q Q=0 ∧ actualC2 q Q=0 := by
  simpa [threeOrientation,hQ] using actual_three_coefficients q Q

theorem actual_three_reverse (q : CommonParameter 0) (Q : Equiv.Perm (CommonPoint 0)) (hQ : Q 0=1) :
    actualC0 q Q=1 ∧ actualC1 q Q=0 ∧ actualC2 q Q=0 := by
  simpa [threeOrientation,hQ] using actual_three_coefficients q Q

theorem actual_four_total_zero_coefficients (s t : ℂ) (Q : Equiv.Perm (CommonPoint 1))
    (hs : 0<s.re) (ht : 0<t.re) :
    actualC0 (fourTable s t) Q=regularZ (fourWord Q) s t 0 ∧ actualC1 (fourTable s t) Q=0 ∧
      actualC2 (fourTable s t) Q=regularZ (fourWord Q) s t 0 * (-riemannZeta 2*s*t) := by
  simpa [fourLeading,fourTable_pair01,fourTable_pair12] using
    actual_four_coefficients (fourTable s t) Q ((fourTable_convergenceCone_iff s t).mpr ⟨hs,ht⟩)
end
end YMEYM.LowPointCoefficientSeeds20261008