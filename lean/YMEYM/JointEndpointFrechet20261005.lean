import YMEYM.LocalKobaNielsen20261005
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Independent complex endpoint and numerator parameters

Actual two-parameter complex Frechet differentiation under a dominated integral.
No ray specialization, Hartogs theorem or analyticity interface assumption.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open YMEYM.MellinBoundary20261005 YMEYM.MellinBoundaryParam20261005
open YMEYM.LocalEndpointFamily20261005 YMEYM.LocalKobaNielsen20261005

namespace YMEYM.JointEndpointFrechet20261005

def jointShiftedIntegral (g : ℂ → ℝ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ∫ y : ℝ in (0 : ℝ)..1, (y : ℂ) ^ z.1 * g z.2 y

def jointShiftedDerivative (g gB : ℂ → ℝ → ℂ) (z : ℂ × ℂ) (y : ℝ) :
    (ℂ × ℂ) →L[ℂ] ℂ :=
  (y : ℂ) ^ z.1 •
    (((Real.log y : ℂ) * g z.2 y) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      gB z.2 y • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem fst_mem_ball {z : ℂ × ℂ} {r : ℝ} (hz : z ∈ Metric.ball 0 r) :
    z.1 ∈ Metric.ball (0 : ℂ) r := by
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  exact (norm_fst_le z).trans_lt hz

theorem snd_mem_ball {z : ℂ × ℂ} {r : ℝ} (hz : z ∈ Metric.ball 0 r) :
    z.2 ∈ Metric.ball (0 : ℂ) r := by
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  exact (norm_snd_le z).trans_lt hz

theorem jointIntegrand_hasFDerivAt {g gB : ℂ → ℝ → ℂ} {z : ℂ × ℂ} {y : ℝ}
    (hy : 0 < y) (hg : HasDerivAt (fun b : ℂ => g b y) (gB z.2 y) z.2) :
    HasFDerivAt (fun w : ℂ × ℂ => (y : ℂ) ^ w.1 * g w.2 y)
      (jointShiftedDerivative g gB z y) z := by
  have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hp : HasFDerivAt (fun w : ℂ × ℂ => (y : ℂ) ^ w.1)
      (((y : ℂ) ^ z.1 * Complex.log (y : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ) z :=
    (hasFDerivAt_fst (𝕜 := ℂ) (p := z)).const_cpow (c := (y : ℂ)) (Or.inl hn)
  have hb : HasFDerivAt (fun w : ℂ × ℂ => g w.2 y)
      (gB z.2 y • ContinuousLinearMap.snd ℂ ℂ ℂ) z :=
    hg.comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℂ) (p := z))
  have heq : jointShiftedDerivative g gB z y =
      (y : ℂ) ^ z.1 • (gB z.2 y • ContinuousLinearMap.snd ℂ ℂ ℂ) +
        g z.2 y • (((y : ℂ) ^ z.1 * Complex.log (y : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ) := by
    apply ContinuousLinearMap.ext
    intro v
    change (y : ℂ) ^ z.1 * ((Real.log y : ℂ) * g z.2 y * v.1 + gB z.2 y * v.2) =
      (y : ℂ) ^ z.1 * (gB z.2 y * v.2) + g z.2 y * (((y : ℂ) ^ z.1 * Complex.log (y : ℂ)) * v.1)
    rw [← Complex.ofReal_log hy.le]
    ring
  rw [heq]
  simpa only [Pi.mul_apply] using! hp.mul hb

theorem jointDerivative_uniform_bound {g gB : ℂ → ℝ → ℂ} {z : ℂ × ℂ} {y r C : ℝ}
    (hz : z ∈ Metric.ball 0 r) (hy : y ∈ Ioc (0 : ℝ) 1)
    (hg : ‖g z.2 y‖ ≤ C) (hB : ‖gB z.2 y‖ ≤ C) :
    ‖jointShiftedDerivative g gB z y‖ ≤
      C * (y ^ (-r) * |Real.log y| + y ^ (-r)) := by
  have hpow : ‖(y : ℂ) ^ z.1‖ ≤ y ^ (-r) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy.1]
    exact Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2 (halfplane_of_ball (fst_mem_ball hz)).le
  have hinner : ‖((Real.log y : ℂ) * g z.2 y) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      gB z.2 y • ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤
      |Real.log y| * ‖g z.2 y‖ + ‖gB z.2 y‖ := by
    calc
      _ ≤ ‖((Real.log y : ℂ) * g z.2 y) • ContinuousLinearMap.fst ℂ ℂ ℂ‖ +
          ‖gB z.2 y • ContinuousLinearMap.snd ℂ ℂ ℂ‖ := norm_add_le _ _
      _ ≤ ‖(Real.log y : ℂ) * g z.2 y‖ * 1 + ‖gB z.2 y‖ * 1 := by
        simp only [norm_smul]
        gcongr
        · exact ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ
        · exact ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ
      _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_one]
  calc
    _ ≤ ‖(y : ℂ) ^ z.1‖ * (|Real.log y| * ‖g z.2 y‖ + ‖gB z.2 y‖) := by
      simpa only [jointShiftedDerivative, norm_smul] using
        mul_le_mul_of_nonneg_left hinner (norm_nonneg ((y : ℂ) ^ z.1))
    _ ≤ y ^ (-r) * (|Real.log y| * C + C) := by
      gcongr
      exact Real.rpow_nonneg hy.1.le _
    _ = _ := by ring

/-- Genuine complex Frechet derivative for two independent parameters. -/
theorem jointShifted_hasFDerivAt {g gB : ℂ → ℝ → ℂ} {r C : ℝ} {z0 : ℂ × ℂ}
    (hr1 : r < 1) (hz0 : z0 ∈ Metric.ball 0 r)
    (hg : ∀ b ∈ Metric.ball (0 : ℂ) r, ContinuousOn (g b) (Icc (0 : ℝ) 1))
    (hB : ∀ b ∈ Metric.ball (0 : ℂ) r, ContinuousOn (gB b) (Icc (0 : ℝ) 1))
    (hp : ∀ b ∈ Metric.ball (0 : ℂ) r, ∀ y ∈ Ioc (0 : ℝ) 1,
      HasDerivAt (fun a : ℂ => g a y) (gB b y) b)
    (hb : ∀ b ∈ Metric.ball (0 : ℂ) r, ∀ y ∈ Ioc (0 : ℝ) 1, ‖g b y‖ ≤ C)
    (hBb : ∀ b ∈ Metric.ball (0 : ℂ) r, ∀ y ∈ Ioc (0 : ℝ) 1, ‖gB b y‖ ≤ C) :
    HasFDerivAt (jointShiftedIntegral g)
      (∫ y : ℝ in (0 : ℝ)..1, jointShiftedDerivative g gB z0 y) z0 := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let F : (ℂ × ℂ) → ℝ → ℂ := fun z y => (y : ℂ) ^ z.1 * g z.2 y
  let bound : ℝ → ℝ := fun y => C * (y ^ (-r) * |Real.log y| + y ^ (-r))
  have hhalf : ∀ z ∈ Metric.ball (0 : ℂ × ℂ) r, -1 < z.1.re := by
    intro z hz
    have h := halfplane_of_ball (fst_mem_ball hz)
    linarith
  have hmeas : ∀ᶠ z : ℂ × ℂ in 𝓝 z0, AEStronglyMeasurable (F z) μ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz0] with z hz
    exact (shiftedIntegrand_integrable (hg z.2 (snd_mem_ball hz)) (hhalf z hz)).aestronglyMeasurable
  have hint : Integrable (F z0) μ :=
    shiftedIntegrand_integrable (hg z0.2 (snd_mem_ball hz0)) (hhalf z0 hz0)
  have hDmeas : AEStronglyMeasurable (jointShiftedDerivative g gB z0) μ := by
    have hpow : ContinuousOn (fun y : ℝ => (y : ℂ) ^ z0.1) (Ioc (0 : ℝ) 1) :=
      continuousOn_of_forall_continuousAt fun y hy =>
        Complex.continuousAt_ofReal_cpow_const y z0.1 (Or.inr hy.1.ne')
    have hlog : ContinuousOn (fun y : ℝ => (Real.log y : ℂ)) (Ioc (0 : ℝ) 1) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono (fun y hy => hy.1.ne'))
    have hD : ContinuousOn (jointShiftedDerivative g gB z0) (Ioc (0 : ℝ) 1) :=
      hpow.smul (((hlog.mul ((hg z0.2 (snd_mem_ball hz0)).mono Ioc_subset_Icc_self)).smul
        continuousOn_const).add (((hB z0.2 (snd_mem_ball hz0)).mono Ioc_subset_Icc_self).smul
          continuousOn_const))
    exact hD.aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ y : ℝ ∂μ, ∀ z ∈ Metric.ball (0 : ℂ × ℂ) r,
      ‖jointShiftedDerivative g gB z y‖ ≤ bound y := by
    apply (ae_restrict_mem measurableSet_Ioc).mono
    intro y hy z hz
    exact jointDerivative_uniform_bound hz hy (hb z.2 (snd_mem_ball hz) y hy)
      (hBb z.2 (snd_mem_ball hz) y hy)
  have hboundint : Integrable bound μ := by
    have hi : IntegrableOn (fun y : ℝ => y ^ (-r)) (Ioc (0 : ℝ) 1) volume := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -r) (by linarith)).def'
      simpa only [uIoc_of_le zero_le_one] using h
    exact ((logWeight_integrable (a := -r) (by linarith)).add hi).const_mul C
  have hdiff : ∀ᵐ y : ℝ ∂μ, ∀ z ∈ Metric.ball (0 : ℂ × ℂ) r,
      HasFDerivAt (fun w => F w y) (jointShiftedDerivative g gB z y) z := by
    apply (ae_restrict_mem measurableSet_Ioc).mono
    intro y hy z hz
    exact jointIntegrand_hasFDerivAt hy.1 (hp z.2 (snd_mem_ball hz) y hy)
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.isOpen_ball.mem_nhds hz0) hmeas hint hDmeas hbound hboundint hdiff
  have he : (fun z : ℂ × ℂ => ∫ y : ℝ, F z y ∂μ) = jointShiftedIntegral g := by
    funext z
    exact (intervalIntegral.integral_of_le zero_le_one).symm
  rw [he] at hd
  simpa only [μ, intervalIntegral.integral_of_le zero_le_one] using hd

def localQuotient (c : ℝ) (b : ℂ) : ℝ → ℂ := endpointQuotient (localWeight c 1 b)
def localQuotientB (c : ℝ) (b : ℂ) : ℝ → ℂ := endpointQuotient (localWeightS c 1 b)

def jointIntegral (c : ℝ) (z : ℂ × ℂ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..c, (x : ℂ) ^ (z.1 - 1) * (((1 - x : ℝ) : ℂ) ^ z.2)

def jointRemainder (c : ℝ) (z : ℂ × ℂ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..c, (x : ℂ) ^ (z.1 - 1) * ((((1 - x : ℝ) : ℂ) ^ z.2) - 1)

theorem jointIntegrand_integrable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (z : ℂ × ℂ) (hs : 0 < z.1.re) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (z.1 - 1) *
      (((1 - x : ℝ) : ℂ) ^ z.2)) volume 0 c := by
  have hp : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (z.1 - 1)) volume 0 c :=
    intervalIntegral.intervalIntegrable_cpow' (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  apply hp.mul_continuousOn
  have hb : ContinuousOn (fun x : ℝ => ((1 - x : ℝ) : ℂ)) (uIcc (0 : ℝ) c) := by fun_prop
  apply hb.cpow_const
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) c := by simpa [uIcc_of_le hc.le] using hx
  exact Complex.ofReal_mem_slitPlane.mpr (by linarith [hx'.2])

theorem localQuotient_factor_literal {c y : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (b : ℂ) :
    (y : ℂ) * localQuotient c b y = (((1 - c * y : ℝ) : ℂ) ^ b) - 1 := by
  have h := endpointQuotient_factor (localWeight c 1 b) y
  have hw := localWeight_eq_cpow hc hc1 hy 1 b
  simp only [one_mul] at hw
  have hw0 : localWeight c 1 b 0 = 1 := by
    simp only [localWeight, spatialLog, one_mul, mul_zero, sub_zero,
      Real.log_one, Complex.ofReal_zero, Complex.exp_zero]
  rw [hw, hw0] at h
  exact h

/-- Subtraction genuinely improves convergence by one power, for independent b. -/
theorem jointRemainder_integrable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (z : ℂ × ℂ) (hs : -1 < z.1.re) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (z.1 - 1) *
      ((((1 - x : ℝ) : ℂ) ^ z.2) - 1)) volume 0 c := by
  have hf : ContinuousOn (localWeight c 1 z.2) (Icc (0 : ℝ) 1) :=
    fun y hy => (localWeight_spatial_derivative 1 z.2 (local_base_pos hc hc1 hy).ne').continuousAt.continuousWithinAt
  have hd : DifferentiableAt ℝ (localWeight c 1 z.2) 0 :=
    (localWeight_spatial_derivative 1 z.2 (by simp)).differentiableAt
  have hi := (shiftedRemainder_integrable hf hd hs).const_mul ((c : ℂ) ^ (z.1 - 1))
  have hj : IntervalIntegrable (fun y : ℝ => (↑(c * y) : ℂ) ^ (z.1 - 1) *
      ((((1 - c * y : ℝ) : ℂ) ^ z.2) - 1)) volume 0 1 := by
    apply hi.congr_uIoo
    intro y hy
    rw [uIoo_of_le zero_le_one] at hy
    change (c : ℂ) ^ (z.1 - 1) * ((y : ℂ) ^ z.1 * localQuotient c z.2 y) =
      (↑(c * y) : ℂ) ^ (z.1 - 1) * ((((1 - c * y : ℝ) : ℂ) ^ z.2) - 1)
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hy.1.le,
      ← localQuotient_factor_literal hc hc1 (Ioo_subset_Icc_self hy) z.2]
    have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.1.ne'
    have hm := Complex.cpow_add (z.1 - 1) 1 hn
    simp only [sub_add_cancel, Complex.cpow_one] at hm
    rw [hm]
    ring
  apply (IntervalIntegrable.comp_mul_left_iff (f := fun x : ℝ =>
    (x : ℂ) ^ (z.1 - 1) * ((((1 - x : ℝ) : ℂ) ^ z.2) - 1))
    (a := 0) (b := c) hc.ne').mp
  simpa [hc.ne'] using hj

theorem jointIntegral_rescale {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (z : ℂ × ℂ) :
    jointIntegral c z = (c : ℂ) ^ z.1 * endpointIntegral (localWeight c 1 z.2) z.1 := by
  have he : jointIntegral c z = localIntegral c
      (fun x : ℝ => Complex.exp (z.2 * (Real.log (1 - x) : ℂ))) z.1 := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) c := by simpa [uIcc_of_le hc.le] using hx
    have hp : 0 < 1 - x := by linarith [hx'.2]
    change (x : ℂ) ^ (z.1 - 1) * (((1 - x : ℝ) : ℂ) ^ z.2) =
      (x : ℂ) ^ (z.1 - 1) * Complex.exp (z.2 * (Real.log (1 - x) : ℂ))
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le]
    congr 2
    ring
  rw [he, localIntegral_rescale hc]
  have hw : (fun y : ℝ => Complex.exp (z.2 * (Real.log (1 - c * y) : ℂ))) =
      localWeight c 1 z.2 := by
    funext y
    simp only [localWeight, spatialLog, one_mul]
  rw [hw]

theorem jointRemainder_rescale {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (z : ℂ × ℂ) :
    jointRemainder c z = (c : ℂ) ^ z.1 * endpointRemainder (localWeight c 1 z.2) z.1 := by
  have he : jointRemainder c z = localIntegral c
      (fun x : ℝ => Complex.exp (z.2 * (Real.log (1 - x) : ℂ)) - 1) z.1 := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) c := by simpa [uIcc_of_le hc.le] using hx
    have hp : 0 < 1 - x := by linarith [hx'.2]
    change (x : ℂ) ^ (z.1 - 1) * ((((1 - x : ℝ) : ℂ) ^ z.2) - 1) =
      (x : ℂ) ^ (z.1 - 1) * (Complex.exp (z.2 * (Real.log (1 - x) : ℂ)) - 1)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le]
    congr 3
    ring
  rw [he, localIntegral_rescale hc]
  simp only [endpointIntegral, endpointRemainder, localWeight, spatialLog,
    one_mul, mul_zero, sub_zero, Real.log_one, Complex.ofReal_zero, Complex.exp_zero]

theorem jointRemainder_shift {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (z : ℂ × ℂ) :
    jointRemainder c z = (c : ℂ) ^ z.1 * jointShiftedIntegral (localQuotient c) z := by
  rw [jointRemainder_rescale hc hc1, endpoint_remainder_shift]
  rfl

/-- No derivative of the integral is assumed; all quotient controls come from
the proved literal localized weight derivatives and compactness. -/
theorem jointRemainder_hasFDerivAt {c r : ℝ} (hc : 0 < c) (hc1 : c < 1) (hr1 : r < 1)
    {z : ℂ × ℂ} (hz : z ∈ Metric.ball 0 r) :
    HasFDerivAt (jointRemainder c)
      ((c : ℂ) ^ z.1 • (∫ y : ℝ in (0 : ℝ)..1,
        jointShiftedDerivative (localQuotient c) (localQuotientB c) z y) +
        jointShiftedIntegral (localQuotient c) z •
          (((c : ℂ) ^ z.1 * Complex.log (c : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ)) z := by
  obtain ⟨C, h⟩ := localWeight_controlled (r := r) hc hc1 (1 : ℂ)
  have hg : ∀ b ∈ Metric.ball (0 : ℂ) r, ContinuousOn (localQuotient c b) (Icc (0 : ℝ) 1) := by
    intro b hb
    exact endpointQuotient_continuousOn (controlledFamily_continuousOn h hb)
      (h.2.1 b hb 0 (by norm_num)).differentiableAt
  have hB : ∀ b ∈ Metric.ball (0 : ℂ) r, ContinuousOn (localQuotientB c b) (Icc (0 : ℝ) 1) := by
    intro b hb
    exact endpointQuotient_continuousOn
      (fun x hx => (h.2.2.1 b hb x hx).continuousAt.continuousWithinAt)
      (h.2.2.1 b hb 0 (by norm_num)).differentiableAt
  have hp : ∀ b ∈ Metric.ball (0 : ℂ) r, ∀ y ∈ Ioc (0 : ℝ) 1,
      HasDerivAt (fun a : ℂ => localQuotient c a y) (localQuotientB c b y) b := by
    intro b hb y hy
    exact quotient_parameter_derivative hy.1.ne'
      (h.1 b hb y (Ioc_subset_Icc_self hy)) (h.1 b hb 0 (by norm_num))
  have hb : ∀ b ∈ Metric.ball (0 : ℂ) r, ∀ y ∈ Ioc (0 : ℝ) 1, ‖localQuotient c b y‖ ≤ C := by
    intro b hb y hy
    exact quotient_bound_of_spatial_derivative (h.2.1 b hb) (h.2.2.2.1 b hb) y (Ioc_subset_Icc_self hy)
  have hBb : ∀ b ∈ Metric.ball (0 : ℂ) r, ∀ y ∈ Ioc (0 : ℝ) 1, ‖localQuotientB c b y‖ ≤ C := by
    intro b hb y hy
    exact quotient_bound_of_spatial_derivative (h.2.2.1 b hb) (h.2.2.2.2 b hb) y (Ioc_subset_Icc_self hy)
  have hj := jointShifted_hasFDerivAt hr1 hz hg hB hp hb hBb
  have hn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hcP := (hasFDerivAt_fst (𝕜 := ℂ) (p := z)).const_cpow (c := (c : ℂ)) (Or.inl hn)
  have hd := hcP.mul hj
  have he : (fun w : ℂ × ℂ => (c : ℂ) ^ w.1 * jointShiftedIntegral (localQuotient c) w) =
      jointRemainder c := funext fun w => (jointRemainder_shift hc hc1 w).symm
  change HasFDerivAt (fun w : ℂ × ℂ => (c : ℂ) ^ w.1 * jointShiftedIntegral (localQuotient c) w)
    _ z at hd
  rw [he] at hd
  exact hd

theorem jointRemainder_differentiableOn {c r : ℝ} (hc : 0 < c) (hc1 : c < 1) (hr1 : r < 1) :
    DifferentiableOn ℂ (jointRemainder c) (Metric.ball (0 : ℂ × ℂ) r) :=
  fun _z hz => (jointRemainder_hasFDerivAt hc hc1 hr1 hz).differentiableAt.differentiableWithinAt

theorem jointIntegral_pole_decomposition {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (z : ℂ × ℂ) (hs : 0 < z.1.re) :
    jointIntegral c z = (c : ℂ) ^ z.1 / z.1 + jointRemainder c z := by
  have hf : ContinuousOn (localWeight c 1 z.2) (Icc (0 : ℝ) 1) :=
    fun y hy => (localWeight_spatial_derivative 1 z.2 (local_base_pos hc hc1 hy).ne').continuousAt.continuousWithinAt
  rw [jointIntegral_rescale hc hc1, jointRemainder_rescale hc hc1, endpoint_pole_decomposition hf hs]
  simp only [localWeight, spatialLog, mul_zero, sub_zero, Real.log_one,
    Complex.ofReal_zero, Complex.exp_zero]
  ring

def jointRenormalized (c : ℝ) (z : ℂ × ℂ) : ℂ :=
  (c : ℂ) ^ z.1 + z.1 * jointRemainder c z

theorem jointRenormalized_eq_integral {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (z : ℂ × ℂ) (hs : 0 < z.1.re) :
    z.1 * jointIntegral c z = jointRenormalized c z := by
  have hn : z.1 ≠ 0 := by intro he; simp [he] at hs
  rw [jointIntegral_pole_decomposition hc hc1 z hs]
  unfold jointRenormalized
  field_simp

theorem jointRenormalized_differentiableOn {c r : ℝ} (hc : 0 < c) (hc1 : c < 1) (hr1 : r < 1) :
    DifferentiableOn ℂ (jointRenormalized c) (Metric.ball (0 : ℂ × ℂ) r) := by
  intro z hz
  have hn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hp := (hasFDerivAt_fst (𝕜 := ℂ) (p := z)).const_cpow (c := (c : ℂ)) (Or.inl hn)
  exact (hp.add ((hasFDerivAt_fst (𝕜 := ℂ) (p := z)).mul
    (jointRemainder_hasFDerivAt hc hc1 hr1 hz))).differentiableAt.differentiableWithinAt

theorem jointRemainder_at_second_zero (c : ℝ) (s : ℂ) : jointRemainder c (s,0) = 0 := by
  simp only [jointRemainder, Complex.cpow_zero, sub_self, mul_zero, intervalIntegral.integral_zero]

theorem jointRenormalized_at_zero (c : ℝ) : jointRenormalized c 0 = 1 := by
  simp only [jointRenormalized, Prod.fst_zero, Complex.cpow_zero, zero_mul, add_zero]

/-- Actual first joint jet of the renormalized integral extension. -/
theorem jointRenormalized_hasFDerivAt_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    HasFDerivAt (jointRenormalized c)
      ((Real.log c : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) (0 : ℂ × ℂ) := by
  have hz : (0 : ℂ × ℂ) ∈ Metric.ball 0 ((1 : ℝ) / 2) := Metric.mem_ball_self (by norm_num)
  have hR := jointRemainder_hasFDerivAt hc hc1 (by norm_num : (1 : ℝ) / 2 < 1) hz
  have hn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hR0 : jointRemainder c (0 : ℂ × ℂ) = 0 := jointRemainder_at_second_zero c 0
  have hp : HasFDerivAt (fun z : ℂ × ℂ => (c : ℂ) ^ z.1)
      ((Real.log c : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) (0 : ℂ × ℂ) := by
    simpa only [Prod.fst_zero, Complex.cpow_zero, one_mul, ← Complex.ofReal_log hc.le] using!
      (hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).const_cpow (c := (c : ℂ)) (Or.inl hn)
  have hZ : HasFDerivAt (fun z : ℂ × ℂ => z.1 * jointRemainder c z)
      (0 : (ℂ × ℂ) →L[ℂ] ℂ) (0 : ℂ × ℂ) := by
    convert! (hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).mul hR using 1
    apply ContinuousLinearMap.ext
    intro v
    change (0 : ℂ) = (0 : ℂ) * _ + jointRemainder c (0 : ℂ × ℂ) * v.1
    rw [hR0]
    ring
  change HasFDerivAt (fun z : ℂ × ℂ => (c : ℂ) ^ z.1 + z.1 * jointRemainder c z)
    ((Real.log c : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) (0 : ℂ × ℂ)
  simpa only [add_zero] using! hp.add hZ

end YMEYM.JointEndpointFrechet20261005
