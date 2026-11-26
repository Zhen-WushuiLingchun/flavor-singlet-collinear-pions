import YMEYM.MellinBoundaryParam20261005

/-!
# Actual parameter-family endpoint residue and localization

This successor preserves the frozen endpoint modules and closes their
actual divided-difference application. Inputs are pointwise derivatives
of the numerator and uniformly bounded spatial/mixed derivatives.
Neither integral differentiability nor a target residue is a hypothesis.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open YMEYM.MellinBoundary20261005 YMEYM.MellinBoundaryParam20261005

namespace YMEYM.LocalEndpointFamily20261005

/-- Explicit controls on the actual numerator, its complex parameter derivative,
its real spatial derivative and the spatial derivative of the parameter derivative.
Real derivatives are two-sided at the endpoint. -/
def ControlledEndpointFamily (f fS fX fSX : ℂ → ℝ → ℂ) (r C : ℝ) : Prop :=
  (∀ s ∈ Metric.ball (0 : ℂ) r, ∀ x ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun z : ℂ => f z x) (fS s x) s) ∧
  (∀ s ∈ Metric.ball (0 : ℂ) r, ∀ x ∈ Icc (0 : ℝ) 1,
    HasDerivAt (f s) (fX s x) x) ∧
  (∀ s ∈ Metric.ball (0 : ℂ) r, ∀ x ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fS s) (fSX s x) x) ∧
  (∀ s ∈ Metric.ball (0 : ℂ) r, ∀ x ∈ Icc (0 : ℝ) 1, ‖fX s x‖ ≤ C) ∧
  (∀ s ∈ Metric.ball (0 : ℂ) r, ∀ x ∈ Icc (0 : ℝ) 1, ‖fSX s x‖ ≤ C)

theorem controlledFamily_continuousOn {f fS fX fSX : ℂ → ℝ → ℂ} {r C : ℝ}
    (h : ControlledEndpointFamily f fS fX fSX r C) {s : ℂ}
    (hs : s ∈ Metric.ball (0 : ℂ) r) : ContinuousOn (f s) (Icc (0 : ℝ) 1) :=
  fun x hx => (h.2.1 s hs x hx).continuousAt.continuousWithinAt

theorem familyRemainder_hasDerivAt {f fS fX fSX : ℂ → ℝ → ℂ} {r C : ℝ} {s0 : ℂ}
    (hr : 0 < r) (hr1 : r < 1) (hs0 : s0 ∈ Metric.ball (0 : ℂ) r)
    (h : ControlledEndpointFamily f fS fX fSX r C) :
    HasDerivAt (familyRemainder f)
      (∫ x : ℝ in (0 : ℝ)..1,
        shiftedFamilyDerivative (fun s => endpointQuotient (f s))
          (fun s => endpointQuotient (fS s)) s0 x) s0 := by
  let g : ℂ → ℝ → ℂ := fun s => endpointQuotient (f s)
  let gS : ℂ → ℝ → ℂ := fun s => endpointQuotient (fS s)
  have hg : ∀ s ∈ Metric.ball (0 : ℂ) r, ContinuousOn (g s) (Icc (0 : ℝ) 1) := by
    intro s hs
    exact endpointQuotient_continuousOn (controlledFamily_continuousOn h hs)
      (h.2.1 s hs 0 (by norm_num)).differentiableAt
  have hS : ∀ s ∈ Metric.ball (0 : ℂ) r, ContinuousOn (gS s) (Icc (0 : ℝ) 1) := by
    intro s hs
    exact endpointQuotient_continuousOn
      (fun x hx => (h.2.2.1 s hs x hx).continuousAt.continuousWithinAt)
      (h.2.2.1 s hs 0 (by norm_num)).differentiableAt
  have hp : ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ x ∈ Ioc (0 : ℝ) 1,
      HasDerivAt (fun z : ℂ => g z x) (gS s x) s := by
    intro s hs x hx
    exact quotient_parameter_derivative hx.1.ne'
      (h.1 s hs x (Ioc_subset_Icc_self hx)) (h.1 s hs 0 (by norm_num))
  have hb : ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ x ∈ Ioc (0 : ℝ) 1, ‖g s x‖ ≤ C := by
    intro s hs x hx
    exact quotient_bound_of_spatial_derivative (h.2.1 s hs) (h.2.2.2.1 s hs) x (Ioc_subset_Icc_self hx)
  have hSb : ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ x ∈ Ioc (0 : ℝ) 1, ‖gS s x‖ ≤ C := by
    intro s hs x hx
    exact quotient_bound_of_spatial_derivative (h.2.2.1 s hs) (h.2.2.2.2 s hs) x (Ioc_subset_Icc_self hx)
  have hd := shiftedFamily_hasDerivAt hr hr1 hs0 hg hS hp hb hSb
  have he : shiftedFamilyIntegral g = familyRemainder f := by
    funext s
    exact (endpoint_remainder_shift (f s) s).symm
  rw [he] at hd
  exact hd

/-- The actual numerator family has residue f(0,0) through the nonempty
right-half-plane convergence domain. -/
theorem family_residue_limit {f fS fX fSX : ℂ → ℝ → ℂ} {r C : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (h : ControlledEndpointFamily f fS fX fSX r C) :
    Tendsto (fun s : ℂ => s * endpointIntegral (f s) s)
      (𝓝[{s : ℂ | 0 < s.re}] (0 : ℂ)) (𝓝 (f 0 0)) := by
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hcR := (familyRemainder_hasDerivAt hr hr1 hz h).continuousAt
  have hcf := (h.1 0 hz 0 (by norm_num)).continuousAt
  have ht : Tendsto (fun s : ℂ => f s 0 + s * familyRemainder f s)
      (𝓝[{s : ℂ | 0 < s.re}] (0 : ℂ)) (𝓝 (f 0 0)) := by
    simpa using (hcf.tendsto.add (tendsto_id.mul hcR.tendsto)).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  have hball : ∀ᶠ s : ℂ in 𝓝[{s : ℂ | 0 < s.re}] (0 : ℂ), s ∈ Metric.ball (0 : ℂ) r :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)
  filter_upwards [self_mem_nhdsWithin,
    hball] with s hs hsb
  have hn : s ≠ 0 := by intro he; simp [he] at hs
  rw [endpoint_pole_decomposition (controlledFamily_continuousOn h hsb) hs]
  simp only [familyRemainder]
  field_simp

/-- The literal localized integral before any analytic continuation. -/
def localIntegral (c : ℝ) (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..c, (x : ℂ) ^ (s - 1) * f x

def rescaledFamily (c : ℝ) (f : ℂ → ℝ → ℂ) : ℂ → ℝ → ℂ :=
  fun s y => f s (c * y)

/-- Localization preserves genuine endpoint convergence, not only the totalized
value of the integral. -/
theorem localIntegrand_integrable {c : ℝ} (hc : 0 < c) {f : ℝ → ℂ} {s : ℂ}
    (hf : ContinuousOn (fun y : ℝ => f (c * y)) (Icc (0 : ℝ) 1))
    (hs : 0 < s.re) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * f x) volume 0 c := by
  have hi := (endpointIntegrand_integrable hf hs).const_mul ((c : ℂ) ^ (s - 1))
  have hj : IntervalIntegrable (fun y : ℝ => (↑(c * y) : ℂ) ^ (s - 1) * f (c * y))
      volume 0 1 := by
    apply hi.congr_uIoo
    intro y hy
    rw [uIoo_of_le zero_le_one] at hy
    change (c : ℂ) ^ (s - 1) * ((y : ℂ) ^ (s - 1) * f (c * y)) =
      (↑(c * y) : ℂ) ^ (s - 1) * f (c * y)
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hy.1.le]
    ring
  apply (IntervalIntegrable.comp_mul_left_iff (f := fun x : ℝ =>
    (x : ℂ) ^ (s - 1) * f x) (a := 0) (b := c) hc.ne').mp
  simpa [hc.ne'] using hj

theorem localIntegral_rescale {c : ℝ} (hc : 0 < c) (f : ℝ → ℂ) (s : ℂ) :
    localIntegral c f s = (c : ℂ) ^ s * endpointIntegral (fun y : ℝ => f (c * y)) s := by
  have hchange := intervalIntegral.smul_integral_comp_mul_left
    (fun x : ℝ => (x : ℂ) ^ (s - 1) * f x) c (a := 0) (b := 1)
  simp only [mul_zero, mul_one, Complex.real_smul] at hchange
  unfold localIntegral
  rw [← hchange]
  have he : (∫ y : ℝ in (0 : ℝ)..1, (↑(c * y) : ℂ) ^ (s - 1) * f (c * y)) =
      (c : ℂ) ^ (s - 1) * endpointIntegral (fun y : ℝ => f (c * y)) s := by
    unfold endpointIntegral
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro y hy
    change (↑(c * y) : ℂ) ^ (s - 1) * f (c * y) =
      (c : ℂ) ^ (s - 1) * ((y : ℂ) ^ (s - 1) * f (c * y))
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hy.1.le]
    ring
  rw [he, ← mul_assoc]
  have hn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hp := Complex.cpow_add (s - 1) 1 hn
  simp only [sub_add_cancel, Complex.cpow_one] at hp
  rw [mul_comm (c : ℂ), ← hp]

theorem local_family_residue_limit {f fS fX fSX : ℂ → ℝ → ℂ} {r C c : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hr1 : r < 1)
    (h : ControlledEndpointFamily (rescaledFamily c f) fS fX fSX r C) :
    Tendsto (fun s : ℂ => s * localIntegral c (f s) s)
      (𝓝[{s : ℂ | 0 < s.re}] (0 : ℂ)) (𝓝 (f 0 0)) := by
  have hn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hp : ContinuousAt (fun s : ℂ => (c : ℂ) ^ s) 0 :=
    ((hasDerivAt_id' (0 : ℂ)).const_cpow (Or.inl hn)).continuousAt
  have ht := (hp.tendsto.mono_left nhdsWithin_le_nhds).mul (family_residue_limit hr hr1 h)
  simp only [Complex.cpow_zero, one_mul, rescaledFamily, mul_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun s => by
    change (c : ℂ) ^ s * (s * endpointIntegral (rescaledFamily c f s) s) =
      s * localIntegral c (f s) s
    rw [localIntegral_rescale hc]
    change (c : ℂ) ^ s * (s * endpointIntegral (fun y => f s (c * y)) s) =
      s * ((c : ℂ) ^ s * endpointIntegral (fun y => f s (c * y)) s)
    ring

end YMEYM.LocalEndpointFamily20261005
