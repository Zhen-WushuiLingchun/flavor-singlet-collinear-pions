import YMEYM.MellinBoundary20261005

/-!
# Parameter-dependent scalar endpoint integration

Successor of the fixed-numerator analytic model. The parameter derivative
of the numerator is retained inside the dominated integral. Hypotheses
concern the actual numerator and its spatial and parameter derivatives,
not the analyticity or residue of an integral.
-/

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology
open YMEYM.MellinBoundary20261005

namespace YMEYM.MellinBoundaryParam20261005

/-- Actual remainder with the numerator depending on the Mellin parameter. -/
def familyRemainder (f : ℂ → ℝ → ℂ) (s : ℂ) : ℂ := endpointRemainder (f s) s

/-- The shifted integral for a parameter-dependent removable quotient. -/
def shiftedFamilyIntegral (g : ℂ → ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ s * g s x

/-- The genuine parameter derivative of the shifted integrand. -/
def shiftedFamilyDerivative (g gS : ℂ → ℝ → ℂ) (s : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ s * ((Real.log x : ℂ) * g s x + gS s x)

theorem logWeight_integrable {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun x : ℝ => x ^ a * |Real.log x|) (Ioc (0 : ℝ) 1) volume := by
  let g : ℝ → ℂ := fun _ => 1
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) := continuousOn_const
  have hlocal : LocallyIntegrableOn (endpointCutoff g) (Ioi (0 : ℝ)) :=
    (endpointCutoff_integrable hg).locallyIntegrable.locallyIntegrableOn _
  have hm := (mellin_hasDerivAt_of_isBigO_rpow (s := ((a + 1 : ℝ) : ℂ))
    (a := a + 2) (b := 0) hlocal (endpointCutoff_isBigO_top g (a + 2))
    (by simp only [Complex.ofReal_re]; linarith)
    (by simpa using endpointCutoff_isBigO_zero hg)
    (by simp only [Complex.ofReal_re]; linarith)).1
  let F : ℝ → ℂ := fun x => (x : ℂ) ^ (((a + 1 : ℝ) : ℂ) - 1) •
    (Real.log x • endpointCutoff g x)
  have hi : IntegrableOn F (Ioi (0 : ℝ)) volume := hm
  have hnorm0 : IntegrableOn (fun x => ‖F x‖) (Ioi (0 : ℝ)) volume := hi.norm
  have hnorm : IntegrableOn (fun x => ‖F x‖) (Ioc (0 : ℝ) 1) volume :=
    hnorm0.mono_set Ioc_subset_Ioi_self
  apply (integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioc).mp hnorm
  simp only [F, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
    Complex.sub_re, Complex.ofReal_re, Complex.one_re, add_sub_cancel_right]
  simp [endpointCutoff, indicator_of_mem hx, g, Real.norm_eq_abs]

theorem quotient_bound_of_spatial_derivative {f fX : ℝ → ℂ} {C : ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (fX x) x)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖fX x‖ ≤ C) :
    ∀ x ∈ Icc (0 : ℝ) 1, ‖endpointQuotient f x‖ ≤ C := by
  intro x hx
  by_cases hn : x = 0
  · subst x
    simpa [endpointQuotient, (hf 0 (by norm_num)).deriv] using hb 0 (by norm_num)
  · have hdiff : ‖f x - f 0‖ ≤ C * x := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (f' := fX) (x := 0) (y := x)
        (fun y hy => (hf y hy).hasDerivWithinAt) hb (convex_Icc 0 1) (by norm_num) hx
      simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using h
    have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hn)
    have hfactor := endpointQuotient_factor f x
    have hnorm : x * ‖endpointQuotient f x‖ = ‖f x - f 0‖ := by
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1] using congrArg norm hfactor
    nlinarith

theorem quotient_parameter_derivative {f fS : ℂ → ℝ → ℂ} {s : ℂ} {x : ℝ}
    (hx : x ≠ 0)
    (hp : HasDerivAt (fun z : ℂ => f z x) (fS s x) s)
    (h0 : HasDerivAt (fun z : ℂ => f z 0) (fS s 0) s) :
    HasDerivAt (fun z : ℂ => endpointQuotient (f z) x) (endpointQuotient (fS s) x) s := by
  have h := (hp.sub h0).const_mul ((x : ℂ)⁻¹)
  simpa only [endpointQuotient, dslope_of_ne _ hx, slope_def_module, sub_zero,
    Complex.real_smul, Complex.ofReal_inv, Pi.sub_apply] using h

theorem shiftedIntegrand_parameter_derivative {g gS : ℂ → ℝ → ℂ} {s : ℂ} {x : ℝ}
    (hx : 0 < x) (hg : HasDerivAt (fun z : ℂ => g z x) (gS s x) s) :
    HasDerivAt (fun z : ℂ => (x : ℂ) ^ z * g z x) (shiftedFamilyDerivative g gS s x) s := by
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hp := (hasDerivAt_id' s).const_cpow (Or.inl hn)
  have h := hp.mul hg
  convert h using 1
  simp only [shiftedFamilyDerivative]
  rw [Complex.ofReal_log hx.le]
  ring

theorem halfplane_of_ball {s : ℂ} {r : ℝ} (hs : s ∈ Metric.ball (0 : ℂ) r) : -r < s.re := by
  rw [Metric.mem_ball, dist_zero_right] at hs
  have h := Complex.re_le_norm (-s)
  simp only [Complex.neg_re, norm_neg] at h
  linarith

theorem shiftedDerivative_uniform_bound {g gS : ℂ → ℝ → ℂ} {s : ℂ} {x r C : ℝ}
    (hs : s ∈ Metric.ball (0 : ℂ) r) (hx : x ∈ Ioc (0 : ℝ) 1)
    (hg : ‖g s x‖ ≤ C) (hS : ‖gS s x‖ ≤ C) :
    ‖shiftedFamilyDerivative g gS s x‖ ≤ C * (x ^ (-r) * |Real.log x| + x ^ (-r)) := by
  have hpow : ‖(x : ℂ) ^ s‖ ≤ x ^ (-r) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (halfplane_of_ball hs).le
  calc
    ‖shiftedFamilyDerivative g gS s x‖ ≤
        ‖(x : ℂ) ^ s‖ * (|Real.log x| * ‖g s x‖ + ‖gS s x‖) := by
      simp only [shiftedFamilyDerivative, norm_mul]
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left (norm_add_le ((Real.log x : ℂ) * g s x) (gS s x))
          (norm_nonneg ((x : ℂ) ^ s))
    _ ≤ x ^ (-r) * (|Real.log x| * C + C) := by
      gcongr
      exact Real.rpow_nonneg hx.1.le _
    _ = C * (x ^ (-r) * |Real.log x| + x ^ (-r)) := by ring

theorem shiftedIntegrand_integrable {g : ℝ → ℂ} {s : ℂ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) (hs : -1 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ s * g x) (Ioc (0 : ℝ) 1) volume := by
  have hi := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) hs).mul_continuousOn
    (show ContinuousOn g (uIcc (0 : ℝ) 1) by simpa using hg)
  simpa only [uIoc_of_le zero_le_one] using hi.def'

/-- Differentiation of the actual variable-numerator integral on a fixed local
disk. The only bounds concern the numerator quotient and its derivative. -/
theorem shiftedFamily_hasDerivAt
    {g gS : ℂ → ℝ → ℂ} {s0 : ℂ} {r C : ℝ}
    (_hr : 0 < r) (hr1 : r < 1) (hs0 : s0 ∈ Metric.ball (0 : ℂ) r)
    (hg : ∀ s ∈ Metric.ball (0 : ℂ) r, ContinuousOn (g s) (Icc (0 : ℝ) 1))
    (hS : ∀ s ∈ Metric.ball (0 : ℂ) r, ContinuousOn (gS s) (Icc (0 : ℝ) 1))
    (hp : ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ x ∈ Ioc (0 : ℝ) 1,
      HasDerivAt (fun z : ℂ => g z x) (gS s x) s)
    (hb : ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ x ∈ Ioc (0 : ℝ) 1, ‖g s x‖ ≤ C)
    (hSb : ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ x ∈ Ioc (0 : ℝ) 1, ‖gS s x‖ ≤ C) :
    HasDerivAt (shiftedFamilyIntegral g)
      (∫ x : ℝ in (0 : ℝ)..1, shiftedFamilyDerivative g gS s0 x) s0 := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let F : ℂ → ℝ → ℂ := fun s x => (x : ℂ) ^ s * g s x
  let bound : ℝ → ℝ := fun x => C * (x ^ (-r) * |Real.log x| + x ^ (-r))
  have hhalf : ∀ s ∈ Metric.ball (0 : ℂ) r, -1 < s.re := by
    intro s hs
    have h := halfplane_of_ball hs
    linarith
  have hmeas : ∀ᶠ s : ℂ in 𝓝 s0, AEStronglyMeasurable (F s) μ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hs0] with s hs
    exact (shiftedIntegrand_integrable (hg s hs) (hhalf s hs)).aestronglyMeasurable
  have hint : Integrable (F s0) μ := shiftedIntegrand_integrable (hg s0 hs0) (hhalf s0 hs0)
  have hSmeas : AEStronglyMeasurable (shiftedFamilyDerivative g gS s0) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    have hpow : ContinuousOn (fun x : ℝ => (x : ℂ) ^ s0) (Ioc (0 : ℝ) 1) :=
      continuousOn_of_forall_continuousAt fun x hx =>
        Complex.continuousAt_ofReal_cpow_const x s0 (Or.inr hx.1.ne')
    have hlog : ContinuousOn (fun x : ℝ => (Real.log x : ℂ)) (Ioc (0 : ℝ) 1) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono (fun x hx => hx.1.ne'))
    exact hpow.mul ((hlog.mul ((hg s0 hs0).mono Ioc_subset_Icc_self)).add
      ((hS s0 hs0).mono Ioc_subset_Icc_self))
  have hbound : ∀ᵐ x : ℝ ∂μ, ∀ s ∈ Metric.ball (0 : ℂ) r,
      ‖shiftedFamilyDerivative g gS s x‖ ≤ bound x := by
    apply (ae_restrict_mem measurableSet_Ioc).mono
    intro x hx s hs
    exact shiftedDerivative_uniform_bound hs hx (hb s hs x hx) (hSb s hs x hx)
  have hboundint : Integrable bound μ := by
    have hp : IntegrableOn (fun x : ℝ => x ^ (-r)) (Ioc (0 : ℝ) 1) volume := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -r) (by linarith)).def'
      simpa only [uIoc_of_le zero_le_one] using h
    exact ((logWeight_integrable (a := -r) (by linarith)).add hp).const_mul C
  have hder : ∀ᵐ x : ℝ ∂μ, ∀ s ∈ Metric.ball (0 : ℂ) r,
      HasDerivAt (fun z : ℂ => F z x) (shiftedFamilyDerivative g gS s x) s := by
    apply (ae_restrict_mem measurableSet_Ioc).mono
    intro x hx s hs
    exact shiftedIntegrand_parameter_derivative hx.1 (hp s hs x hx)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds hs0) hmeas hint hSmeas hbound hboundint hder).2
  have he : (fun s : ℂ => ∫ x : ℝ, F s x ∂μ) = shiftedFamilyIntegral g := by
    funext s
    exact (intervalIntegral.integral_of_le zero_le_one).symm
  rw [he] at h
  simpa only [μ, intervalIntegral.integral_of_le zero_le_one] using h

end YMEYM.MellinBoundaryParam20261005
