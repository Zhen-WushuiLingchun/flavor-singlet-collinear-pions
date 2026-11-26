import YMEYM.JointEndpointJet20261005

/-! Genuine dominated endpoint differentiation for an independent Banach
parameter. The scalar predecessor remains frozen. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open YMEYM.MellinBoundary20261005 YMEYM.MellinBoundaryParam20261005

namespace YMEYM.VectorEndpointFrechet20261005

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

def vectorShiftedIntegral (g : H → ℝ → ℂ) (z : ℂ × H) : ℂ :=
  ∫ y : ℝ in (0 : ℝ)..1, (y : ℂ) ^ z.1 * g z.2 y

def vectorShiftedDerivative (g : H → ℝ → ℂ) (gB : H → ℝ → H →L[ℂ] ℂ)
    (z : ℂ × H) (y : ℝ) : (ℂ × H) →L[ℂ] ℂ :=
  (y : ℂ) ^ z.1 •
    (((Real.log y : ℂ) * g z.2 y) • ContinuousLinearMap.fst ℂ ℂ H +
      (gB z.2 y).comp (ContinuousLinearMap.snd ℂ ℂ H))

theorem vector_fst_mem_ball {z : ℂ × H} {r : ℝ} (hz : z ∈ Metric.ball 0 r) :
    z.1 ∈ Metric.ball (0 : ℂ) r := by
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  exact (norm_fst_le z).trans_lt hz

theorem vector_snd_mem_ball {z : ℂ × H} {r : ℝ} (hz : z ∈ Metric.ball 0 r) :
    z.2 ∈ Metric.ball (0 : H) r := by
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  exact (norm_snd_le z).trans_lt hz

theorem vectorIntegrand_hasFDerivAt {g : H → ℝ → ℂ} {gB : H → ℝ → H →L[ℂ] ℂ}
    {z : ℂ × H} {y : ℝ} (hy : 0 < y)
    (hg : HasFDerivAt (fun b : H => g b y) (gB z.2 y) z.2) :
    HasFDerivAt (fun w : ℂ × H => (y : ℂ) ^ w.1 * g w.2 y)
      (vectorShiftedDerivative g gB z y) z := by
  have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hp := (hasFDerivAt_fst (𝕜 := ℂ) (p := z)).const_cpow
    (c := (y : ℂ)) (Or.inl hn)
  have hb := hg.comp z (hasFDerivAt_snd (𝕜 := ℂ) (p := z))
  have heq : vectorShiftedDerivative g gB z y =
      (y : ℂ) ^ z.1 • ((gB z.2 y).comp (ContinuousLinearMap.snd ℂ ℂ H)) +
        g z.2 y • (((y : ℂ) ^ z.1 * Complex.log (y : ℂ)) • ContinuousLinearMap.fst ℂ ℂ H) := by
    apply ContinuousLinearMap.ext
    intro v
    change (y : ℂ) ^ z.1 * ((Real.log y : ℂ) * g z.2 y * v.1 + gB z.2 y v.2) =
      (y : ℂ) ^ z.1 * gB z.2 y v.2 +
        g z.2 y * (((y : ℂ) ^ z.1 * Complex.log (y : ℂ)) * v.1)
    rw [← Complex.ofReal_log hy.le]
    ring
  rw [heq]
  simpa only [Pi.mul_apply] using! hp.mul hb

theorem vectorDerivative_uniform_bound {g : H → ℝ → ℂ} {gB : H → ℝ → H →L[ℂ] ℂ}
    {z : ℂ × H} {y r C : ℝ} (hz : z ∈ Metric.ball 0 r)
    (hy : y ∈ Ioc (0 : ℝ) 1) (hg : ‖g z.2 y‖ ≤ C) (hB : ‖gB z.2 y‖ ≤ C) :
    ‖vectorShiftedDerivative g gB z y‖ ≤
      C * (y ^ (-r) * |Real.log y| + y ^ (-r)) := by
  have hpow : ‖(y : ℂ) ^ z.1‖ ≤ y ^ (-r) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy.1]
    exact Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2
      (halfplane_of_ball (vector_fst_mem_ball hz)).le
  have hcomp : ‖(gB z.2 y).comp (ContinuousLinearMap.snd ℂ ℂ H)‖ ≤ ‖gB z.2 y‖ := by
    calc
      _ ≤ ‖gB z.2 y‖ * ‖ContinuousLinearMap.snd ℂ ℂ H‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖gB z.2 y‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_snd_le ℂ ℂ H
      _ = _ := mul_one _
  have hinner : ‖((Real.log y : ℂ) * g z.2 y) • ContinuousLinearMap.fst ℂ ℂ H +
      (gB z.2 y).comp (ContinuousLinearMap.snd ℂ ℂ H)‖ ≤
      |Real.log y| * ‖g z.2 y‖ + ‖gB z.2 y‖ := by
    calc
      _ ≤ ‖((Real.log y : ℂ) * g z.2 y) • ContinuousLinearMap.fst ℂ ℂ H‖ +
          ‖(gB z.2 y).comp (ContinuousLinearMap.snd ℂ ℂ H)‖ := norm_add_le _ _
      _ ≤ ‖(Real.log y : ℂ) * g z.2 y‖ * 1 + ‖gB z.2 y‖ := by
        simp only [norm_smul]
        gcongr
        exact ContinuousLinearMap.norm_fst_le ℂ ℂ H
      _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_one]
  calc
    _ ≤ ‖(y : ℂ) ^ z.1‖ * (|Real.log y| * ‖g z.2 y‖ + ‖gB z.2 y‖) := by
      simpa only [vectorShiftedDerivative, norm_smul] using
        mul_le_mul_of_nonneg_left hinner (norm_nonneg ((y : ℂ) ^ z.1))
    _ ≤ y ^ (-r) * (|Real.log y| * C + C) := by
      gcongr
      exact Real.rpow_nonneg hy.1.le _
    _ = _ := by ring

theorem vectorShifted_hasFDerivAt {g : H → ℝ → ℂ} {gB : H → ℝ → H →L[ℂ] ℂ}
    {r C : ℝ} {z0 : ℂ × H} (hr1 : r < 1) (hz0 : z0 ∈ Metric.ball 0 r)
    (hg : ∀ b ∈ Metric.ball (0 : H) r, ContinuousOn (g b) (Icc (0 : ℝ) 1))
    (hB : ∀ b ∈ Metric.ball (0 : H) r, ContinuousOn (gB b) (Icc (0 : ℝ) 1))
    (hp : ∀ b ∈ Metric.ball (0 : H) r, ∀ y ∈ Ioc (0 : ℝ) 1,
      HasFDerivAt (fun a : H => g a y) (gB b y) b)
    (hb : ∀ b ∈ Metric.ball (0 : H) r, ∀ y ∈ Ioc (0 : ℝ) 1, ‖g b y‖ ≤ C)
    (hBb : ∀ b ∈ Metric.ball (0 : H) r, ∀ y ∈ Ioc (0 : ℝ) 1, ‖gB b y‖ ≤ C) :
    HasFDerivAt (vectorShiftedIntegral g)
      (∫ y : ℝ in (0 : ℝ)..1, vectorShiftedDerivative g gB z0 y) z0 := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let F : (ℂ × H) → ℝ → ℂ := fun z y => (y : ℂ) ^ z.1 * g z.2 y
  let bound : ℝ → ℝ := fun y => C * (y ^ (-r) * |Real.log y| + y ^ (-r))
  have hhalf : ∀ z ∈ Metric.ball (0 : ℂ × H) r, -1 < z.1.re := by
    intro z hz
    have h := halfplane_of_ball (vector_fst_mem_ball hz)
    linarith
  have hmeas : ∀ᶠ z : ℂ × H in 𝓝 z0, AEStronglyMeasurable (F z) μ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz0] with z hz
    exact (shiftedIntegrand_integrable (hg z.2 (vector_snd_mem_ball hz)) (hhalf z hz)).aestronglyMeasurable
  have hint : Integrable (F z0) μ :=
    shiftedIntegrand_integrable (hg z0.2 (vector_snd_mem_ball hz0)) (hhalf z0 hz0)
  have hDmeas : AEStronglyMeasurable (vectorShiftedDerivative g gB z0) μ := by
    have hpow : ContinuousOn (fun y : ℝ => (y : ℂ) ^ z0.1) (Ioc (0 : ℝ) 1) :=
      continuousOn_of_forall_continuousAt fun y hy =>
        Complex.continuousAt_ofReal_cpow_const y z0.1 (Or.inr hy.1.ne')
    have hlog : ContinuousOn (fun y : ℝ => (Real.log y : ℂ)) (Ioc (0 : ℝ) 1) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono (fun y hy => hy.1.ne'))
    have hD : ContinuousOn (vectorShiftedDerivative g gB z0) (Ioc (0 : ℝ) 1) :=
      hpow.smul (((hlog.mul ((hg z0.2 (vector_snd_mem_ball hz0)).mono Ioc_subset_Icc_self)).smul
        continuousOn_const).add (((hB z0.2 (vector_snd_mem_ball hz0)).mono Ioc_subset_Icc_self).clm_comp
          continuousOn_const))
    exact hD.aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ y : ℝ ∂μ, ∀ z ∈ Metric.ball (0 : ℂ × H) r,
      ‖vectorShiftedDerivative g gB z y‖ ≤ bound y := by
    apply (ae_restrict_mem measurableSet_Ioc).mono
    intro y hy z hz
    exact vectorDerivative_uniform_bound hz hy (hb z.2 (vector_snd_mem_ball hz) y hy)
      (hBb z.2 (vector_snd_mem_ball hz) y hy)
  have hboundint : Integrable bound μ := by
    have hi : IntegrableOn (fun y : ℝ => y ^ (-r)) (Ioc (0 : ℝ) 1) volume := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -r) (by linarith)).def'
      simpa only [uIoc_of_le zero_le_one] using h
    exact ((logWeight_integrable (a := -r) (by linarith)).add hi).const_mul C
  have hdiff : ∀ᵐ y : ℝ ∂μ, ∀ z ∈ Metric.ball (0 : ℂ × H) r,
      HasFDerivAt (fun w => F w y) (vectorShiftedDerivative g gB z y) z := by
    apply (ae_restrict_mem measurableSet_Ioc).mono
    intro y hy z hz
    exact vectorIntegrand_hasFDerivAt hy.1 (hp z.2 (vector_snd_mem_ball hz) y hy)
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.isOpen_ball.mem_nhds hz0) hmeas hint hDmeas hbound hboundint hdiff
  have he : (fun z : ℂ × H => ∫ y : ℝ, F z y ∂μ) = vectorShiftedIntegral g := by
    funext z
    exact (intervalIntegral.integral_of_le zero_le_one).symm
  rw [he] at hd
  simpa only [μ, intervalIntegral.integral_of_le zero_le_one] using hd

end YMEYM.VectorEndpointFrechet20261005
