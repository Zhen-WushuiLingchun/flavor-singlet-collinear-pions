import YMEYM.JointEndpointFrechet20261005
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A finite joint Peano jet from the actual Frechet derivative and the
explicit exponential remainder. Full joint AnalyticAt is not assumed. -/

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
open YMEYM.MellinBoundary20261005 YMEYM.LocalKobaNielsen20261005
open YMEYM.JointEndpointFrechet20261005

namespace YMEYM.JointEndpointJet20261005

def mixedCoefficient (c : ℝ) : ℂ :=
  ∫ y : ℝ in (0 : ℝ)..1, localQuotientB c 0 y

theorem localQuotient_zero {c y : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hy : y ∈ Ioc (0 : ℝ) 1) : localQuotient c 0 y = 0 := by
  have h := localQuotient_factor_literal hc hc1 (Ioc_subset_Icc_self hy) (0 : ℂ)
  simp only [Complex.cpow_zero, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hy.1.ne')

theorem localQuotientB_zero_parameter {c y : ℝ} (_hc : 0 < c) (_hc1 : c < 1)
    (hy : y ∈ Ioc (0 : ℝ) 1) :
    localQuotientB c 0 y = (Real.log (1 - c * y) : ℂ) / (y : ℂ) := by
  have h := endpointQuotient_factor (localWeightS c 1 0) y
  have hS : localWeightS c 1 0 = fun x : ℝ => (Real.log (1 - c * x) : ℂ) := by
    funext x
    simp only [localWeightS, localWeight, spatialLog, one_mul, mul_zero,
      zero_mul, Complex.exp_zero, mul_one]
  rw [hS] at h
  simp only [mul_zero, sub_zero, Real.log_one, Complex.ofReal_zero] at h
  have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.1.ne'
  change endpointQuotient (localWeightS c 1 0) y = _
  rw [hS]
  apply (eq_div_iff hn).mpr
  simpa only [mul_comm] using h

theorem mixedCoefficient_eq_log_integral {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    mixedCoefficient c = ∫ y : ℝ in (0 : ℝ)..1,
      (Real.log (1 - c * y) : ℂ) / (y : ℂ) := by
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro y hy
  exact localQuotientB_zero_parameter hc hc1 (Ioo_subset_Ioc_self hy)

theorem jointShifted_at_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    jointShiftedIntegral (localQuotient c) (0 : ℂ × ℂ) = 0 := by
  unfold jointShiftedIntegral
  rw [← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1) (E := ℂ)]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro y hy
  change (y : ℂ) ^ (0 : ℂ) * localQuotient c 0 y = 0
  rw [localQuotient_zero hc hc1 (Ioo_subset_Ioc_self hy), mul_zero]

theorem jointShiftedDerivative_integral_at_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    (∫ y : ℝ in (0 : ℝ)..1,
      jointShiftedDerivative (localQuotient c) (localQuotientB c) (0 : ℂ × ℂ) y) =
      mixedCoefficient c • ContinuousLinearMap.snd ℂ ℂ ℂ := by
  calc
    _ = ∫ y : ℝ in (0 : ℝ)..1, localQuotientB c 0 y • ContinuousLinearMap.snd ℂ ℂ ℂ := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro y hy
      apply ContinuousLinearMap.ext
      intro v
      change (y : ℂ) ^ (0 : ℂ) *
        ((Real.log y : ℂ) * localQuotient c 0 y * v.1 + localQuotientB c 0 y * v.2) =
          localQuotientB c 0 y * v.2
      rw [localQuotient_zero hc hc1 (Ioo_subset_Ioc_self hy), Complex.cpow_zero]
      ring
    _ = _ := intervalIntegral.integral_smul_const _ _

theorem jointRemainder_hasFDerivAt_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    HasFDerivAt (jointRemainder c)
      (mixedCoefficient c • ContinuousLinearMap.snd ℂ ℂ ℂ) (0 : ℂ × ℂ) := by
  have hz : (0 : ℂ × ℂ) ∈ Metric.ball 0 ((1 : ℝ) / 2) := Metric.mem_ball_self (by norm_num)
  have hd := jointRemainder_hasFDerivAt hc hc1 (by norm_num : (1 : ℝ) / 2 < 1) hz
  have he : (c : ℂ) ^ (0 : ℂ) • (∫ y : ℝ in (0 : ℝ)..1,
      jointShiftedDerivative (localQuotient c) (localQuotientB c) (0 : ℂ × ℂ) y) +
      jointShiftedIntegral (localQuotient c) (0 : ℂ × ℂ) •
        (((c : ℂ) ^ (0 : ℂ) * Complex.log (c : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ) =
        mixedCoefficient c • ContinuousLinearMap.snd ℂ ℂ ℂ := by
    rw [jointShiftedDerivative_integral_at_zero hc hc1, jointShifted_at_zero hc hc1]
    apply ContinuousLinearMap.ext
    intro v
    change (c : ℂ) ^ (0 : ℂ) * (mixedCoefficient c * v.2) +
      (0 : ℂ) * (((c : ℂ) ^ (0 : ℂ) * Complex.log (c : ℂ)) * v.1) = mixedCoefficient c * v.2
    rw [Complex.cpow_zero]
    ring
  change HasFDerivAt (jointRemainder c) ((c : ℂ) ^ (0 : ℂ) • (∫ y : ℝ in (0 : ℝ)..1,
      jointShiftedDerivative (localQuotient c) (localQuotientB c) (0 : ℂ × ℂ) y) +
      jointShiftedIntegral (localQuotient c) (0 : ℂ × ℂ) •
        (((c : ℂ) ^ (0 : ℂ) * Complex.log (c : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ))
      (0 : ℂ × ℂ) at hd
  rwa [he] at hd

def quadraticJet (c : ℝ) (z : ℂ × ℂ) : ℂ :=
  1 + z.1 * (Real.log c : ℂ) + (z.1 * (Real.log c : ℂ)) ^ 2 / 2 +
    z.1 * z.2 * mixedCoefficient c

/-- Second-order joint Peano jet, with a little-o remainder for all independent
complex directions. This is not a full all-orders AnalyticAt theorem. -/
theorem jointRenormalized_quadraticJet {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    (fun z : ℂ × ℂ => jointRenormalized c z - quadraticJet c z) =o[𝓝 (0 : ℂ × ℂ)]
      (fun z : ℂ × ℂ => ‖z‖ ^ 2) := by
  have hR := (jointRemainder_hasFDerivAt_zero hc hc1).isLittleO.norm_right
  have hR0 : jointRemainder c (0 : ℂ × ℂ) = 0 := jointRemainder_at_second_zero c 0
  have hR' : (fun z : ℂ × ℂ => jointRemainder c z - mixedCoefficient c * z.2)
      =o[𝓝 (0 : ℂ × ℂ)] (fun z : ℂ × ℂ => ‖z‖) := by
    simpa only [hR0, sub_zero, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul] using hR
  have hfst : (fun z : ℂ × ℂ => z.1) =O[𝓝 (0 : ℂ × ℂ)] (fun z : ℂ × ℂ => ‖z‖) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun z => by simpa using norm_fst_le z)
  have hprod := hfst.mul_isLittleO hR'
  have hprod' : (fun z : ℂ × ℂ => z.1 * (jointRemainder c z - mixedCoefficient c * z.2))
      =o[𝓝 (0 : ℂ × ℂ)] (fun z : ℂ × ℂ => ‖z‖ ^ 2) := by
    simpa only [pow_two] using hprod
  have hmul : (fun z : ℂ × ℂ => z.1 * (Real.log c : ℂ))
      =O[𝓝 (0 : ℂ × ℂ)] (fun z : ℂ × ℂ => ‖z‖) := by
    apply IsBigO.of_bound ‖(Real.log c : ℂ)‖
    exact Eventually.of_forall fun z => by
      simp only [norm_mul, norm_norm]
      calc
        ‖z.1‖ * ‖(Real.log c : ℂ)‖ ≤ ‖z‖ * ‖(Real.log c : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (norm_fst_le z) (norm_nonneg _)
        _ = _ := mul_comm _ _
  have ht : Tendsto (fun z : ℂ × ℂ => z.1 * (Real.log c : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) := by
    simpa only [Prod.fst_zero, zero_mul] using (by fun_prop :
      ContinuousAt (fun z : ℂ × ℂ => z.1 * (Real.log c : ℂ)) 0).tendsto
  have hExp := ((Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto ht).trans_isBigO (hmul.pow 2)
  have hExp' : (fun z : ℂ × ℂ => Complex.exp (z.1 * (Real.log c : ℂ)) -
      (1 + z.1 * (Real.log c : ℂ) + (z.1 * (Real.log c : ℂ)) ^ 2 / 2))
      =o[𝓝 (0 : ℂ × ℂ)] (fun z : ℂ × ℂ => ‖z‖ ^ 2) := by
    simpa [Finset.sum_range_succ, Function.comp_def] using hExp
  have hsum := hExp'.add hprod'
  have hn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  apply hsum.congr_left
  intro z
  have he : (c : ℂ) ^ z.1 = Complex.exp (z.1 * (Real.log c : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log hc.le]
    congr 1
    ring
  simp only [jointRenormalized, quadraticJet, he]
  ring

end YMEYM.JointEndpointJet20261005
