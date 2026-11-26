import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Calculus.DSlope

/-!
# A scalar analytic endpoint model for an ordered disk boundary

This module uses actual complex powers and Lebesgue interval integrals.
It is a local analytic ingredient for the boundary coordinate in
`eq:gd-z-residue` of manuscript v1.16; it does not identify a disk integral
with a Berends--Giele recursion or supply a multivariable factorization.
-/

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace YMEYM.MellinBoundary20261005

/-- The literal endpoint Mellin integral, with the principal complex power. -/
def endpointIntegral (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * f x

/-- Subtract the endpoint value before integrating. -/
def endpointRemainder (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * (f x - f 0)

/-- The removable divided difference uses the actual real derivative at 0. -/
def endpointQuotient (f : ℝ → ℂ) : ℝ → ℂ := dslope f 0

theorem endpointQuotient_factor (f : ℝ → ℂ) (x : ℝ) :
    (x : ℂ) * endpointQuotient f x = f x - f 0 := by
  simpa [endpointQuotient, Complex.real_smul] using sub_smul_dslope f 0 x

theorem endpointQuotient_continuousOn {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hd : DifferentiableAt ℝ f 0) :
    ContinuousOn (endpointQuotient f) (Icc (0 : ℝ) 1) := by
  intro x hx
  by_cases h : x = 0
  · subst x
    exact (continuousAt_dslope_same.mpr hd).continuousWithinAt
  · exact (continuousWithinAt_dslope_of_ne h).mpr (hf x hx)

theorem endpointIntegrand_integrable {f : ℝ → ℂ} {s : ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hs : 0 < s.re) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * f x) volume 0 1 := by
  apply (intervalIntegral.intervalIntegrable_cpow' (r := s - 1) ?_).mul_continuousOn
  · simpa using hf
  · simp only [Complex.sub_re, Complex.one_re]
    linarith

theorem endpoint_power_integral {s : ℂ} (hs : 0 < s.re) :
    (∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (s - 1)) = 1 / s := by
  have h : -1 < (s - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hn : s ≠ 0 := by intro he; simp [he] at hs
  rw [integral_cpow (Or.inl h), sub_add_cancel]
  simp [hn]

/-- Pole extraction on the genuine convergence half-plane. No residue hypothesis
is supplied: the constant endpoint integral is evaluated analytically. -/
theorem endpoint_pole_decomposition {f : ℝ → ℂ} {s : ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hs : 0 < s.re) :
    endpointIntegral f s = f 0 / s + endpointRemainder f s := by
  have hp : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow' (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have hr : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ (s - 1) * (f x - f 0)) volume 0 1 :=
    endpointIntegrand_integrable (hf.sub continuousOn_const) hs
  have he : (fun x : ℝ => (x : ℂ) ^ (s - 1) * f x) =
      fun x : ℝ => (x : ℂ) ^ (s - 1) * f 0 + (x : ℂ) ^ (s - 1) * (f x - f 0) := by
    funext x; ring
  unfold endpointIntegral endpointRemainder
  rw [he, intervalIntegral.integral_add (hp.mul_const (f 0)) hr,
    intervalIntegral.integral_mul_const, endpoint_power_integral hs]
  ring

/-- Exact shift of the subtracted integrand, ignoring only the null endpoint. -/
theorem endpoint_remainder_shift (f : ℝ → ℂ) (s : ℂ) :
    endpointRemainder f s =
      ∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ s * endpointQuotient f x := by
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  change (x : ℂ) ^ (s - 1) * (f x - f 0) = (x : ℂ) ^ s * endpointQuotient f x
  rw [← endpointQuotient_factor f x, ← mul_assoc]
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx.1)
  have hm := Complex.cpow_add (s - 1) 1 hn
  simp only [sub_add_cancel, Complex.cpow_one] at hm
  rw [← hm]

/-- Subtraction improves the endpoint convergence domain by one full power. -/
theorem shiftedRemainder_integrable {f : ℝ → ℂ} {s : ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hd : DifferentiableAt ℝ f 0)
    (hs : -1 < s.re) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ s * endpointQuotient f x) volume 0 1 := by
  apply (intervalIntegral.intervalIntegrable_cpow' hs).mul_continuousOn
  simpa using endpointQuotient_continuousOn hf hd

theorem endpointRemainder_integrable {f : ℝ → ℂ} {s : ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hd : DifferentiableAt ℝ f 0)
    (hs : -1 < s.re) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * (f x - f 0)) volume 0 1 := by
  apply (shiftedRemainder_integrable hf hd hs).congr_uIoo
  intro x hx
  rw [uIoo_of_le zero_le_one] at hx
  change (x : ℂ) ^ s * endpointQuotient f x = (x : ℂ) ^ (s - 1) * (f x - f 0)
  rw [← endpointQuotient_factor f x, ← mul_assoc]
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx.1)
  have hm := Complex.cpow_add (s - 1) 1 hn
  simp only [sub_add_cancel, Complex.cpow_one] at hm
  rw [← hm]

/-- Compact cutoff used to apply Mathlib's analytic Mellin theorem. -/
def endpointCutoff (g : ℝ → ℂ) : ℝ → ℂ := indicator (Ioc (0 : ℝ) 1) g

theorem endpointCutoff_integrable {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) : Integrable (endpointCutoff g) volume := by
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem endpointCutoff_bounded {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖endpointCutoff g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simpa [endpointCutoff, indicator_of_mem hx] using
      (hC x (Ioc_subset_Icc_self hx)).trans (le_max_left C 0)
  · simp only [endpointCutoff, indicator_of_notMem hx, norm_zero]
    exact le_max_right C 0

theorem endpointCutoff_isBigO_zero {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    endpointCutoff g =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (0 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := endpointCutoff_bounded hg
  apply IsBigO.of_bound C
  exact Eventually.of_forall fun x => by simpa using hC x

theorem endpointCutoff_isBigO_top (g : ℝ → ℂ) (a : ℝ) :
    endpointCutoff g =O[atTop] (fun x : ℝ => x ^ (-a)) := by
  apply IsBigO.of_bound 0
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hn : x ∉ Ioc (0 : ℝ) 1 := fun h => (not_le_of_gt hx) h.2
  simp [endpointCutoff, indicator_of_notMem hn]

theorem endpointCutoff_mellin_eq (g : ℝ → ℂ) (s : ℂ) :
    mellin (endpointCutoff g) s = endpointIntegral g s := by
  unfold mellin endpointCutoff endpointIntegral
  simp_rw [← indicator_smul, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self, smul_eq_mul]
  rw [intervalIntegral.integral_of_le zero_le_one]

theorem endpointIntegral_differentiableAt {g : ℝ → ℂ} {s : ℂ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) (hs : 0 < s.re) :
    DifferentiableAt ℂ (endpointIntegral g) s := by
  have hlocal : LocallyIntegrableOn (endpointCutoff g) (Ioi (0 : ℝ)) :=
    (endpointCutoff_integrable hg).locallyIntegrable.locallyIntegrableOn _
  have hdiff := mellin_differentiableAt_of_isBigO_rpow
    (a := s.re + 1) (b := 0) hlocal (endpointCutoff_isBigO_top g (s.re + 1))
    (by linarith) (by simpa using endpointCutoff_isBigO_zero hg) hs
  have he : mellin (endpointCutoff g) = endpointIntegral g :=
    funext fun z => endpointCutoff_mellin_eq g z
  rwa [he] at hdiff

theorem endpoint_remainder_as_shiftedMellin (f : ℝ → ℂ) (s : ℂ) :
    endpointRemainder f s = endpointIntegral (endpointQuotient f) (s + 1) := by
  rw [endpoint_remainder_shift]
  simp only [endpointIntegral, add_sub_cancel_right]

/-- The subtracted remainder is holomorphic on the larger half-plane
`Re(s) > -1`; it is not postulated to have a residue or a regular value. -/
theorem endpointRemainder_differentiableAt {f : ℝ → ℂ} {s : ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hd : DifferentiableAt ℝ f 0)
    (hs : -1 < s.re) : DifferentiableAt ℂ (endpointRemainder f) s := by
  have hs' : 0 < (s + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have h := (endpointIntegral_differentiableAt (endpointQuotient_continuousOn hf hd) hs').comp s
    (differentiableAt_id.add_const (1 : ℂ))
  have he : (fun z : ℂ => endpointIntegral (endpointQuotient f) (z + 1)) = endpointRemainder f :=
    funext fun z => (endpoint_remainder_as_shiftedMellin f z).symm
  change DifferentiableAt ℂ (fun z : ℂ => endpointIntegral (endpointQuotient f) (z + 1)) s at h
  rwa [he] at h

/-- The actual convergent integral has residue `f(0)` when approached through
the convergence half-plane. This follows from the regular remainder. -/
theorem endpoint_residue_limit {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hd : DifferentiableAt ℝ f 0) :
    Tendsto (fun s : ℂ => s * endpointIntegral f s)
      (𝓝[{s : ℂ | 0 < s.re}] (0 : ℂ)) (𝓝 (f 0)) := by
  have hc : ContinuousAt (endpointRemainder f) (0 : ℂ) :=
    (endpointRemainder_differentiableAt hf hd (by norm_num)).continuousAt
  have ht : Tendsto (fun s : ℂ => f 0 + s * endpointRemainder f s)
      (𝓝[{s : ℂ | 0 < s.re}] (0 : ℂ)) (𝓝 (f 0)) := by
    simpa using (tendsto_const_nhds.add (tendsto_id.mul hc.tendsto)).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s ≠ 0 := by intro he; simp [he] at hs
  rw [endpoint_pole_decomposition hf hs]
  field_simp

end YMEYM.MellinBoundary20261005
