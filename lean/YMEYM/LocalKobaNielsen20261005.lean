import YMEYM.LocalEndpointFamily20261005
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Local Koba--Nielsen numerator on [0,c], 0<c<1

The exponential representation is proved equal to the literal complex power
on the declared region. The other endpoint x=1 is excluded, not assumed regular.
Uniform bounds come from continuity on a genuine compact product region.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open YMEYM.MellinBoundary20261005 YMEYM.MellinBoundaryParam20261005
open YMEYM.LocalEndpointFamily20261005

namespace YMEYM.LocalKobaNielsen20261005

def spatialLog (c y : ℝ) : ℂ := (Real.log (1 - c * y) : ℝ)
def spatialLogDerivative (c y : ℝ) : ℂ := (-c / (1 - c * y) : ℝ)

def localWeight (c : ℝ) (α s : ℂ) (y : ℝ) : ℂ :=
  Complex.exp ((α * s) * spatialLog c y)

def localWeightS (c : ℝ) (α s : ℂ) (y : ℝ) : ℂ :=
  (α * spatialLog c y) * localWeight c α s y

def localWeightX (c : ℝ) (α s : ℂ) (y : ℝ) : ℂ :=
  ((α * s) * spatialLogDerivative c y) * localWeight c α s y

def localWeightSX (c : ℝ) (α s : ℂ) (y : ℝ) : ℂ :=
  (α * spatialLogDerivative c y) * localWeight c α s y +
    (α * spatialLog c y) * localWeightX c α s y

theorem local_base_pos {c y : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : 0 < 1 - c * y := by
  nlinarith [mul_le_mul_of_nonneg_left hy.2 hc.le]

theorem localWeight_eq_cpow {c y : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (α s : ℂ) :
    localWeight c α s y = ((1 - c * y : ℝ) : ℂ) ^ (α * s) := by
  have hp := local_base_pos hc hc1 hy
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')]
  rw [← Complex.ofReal_log hp.le]
  unfold localWeight spatialLog
  congr 1
  ring

theorem spatialLog_hasDerivAt {c y : ℝ} (h : 1 - c * y ≠ 0) :
    HasDerivAt (spatialLog c) (spatialLogDerivative c y) y := by
  have hb : HasDerivAt (fun x : ℝ => 1 - c * x) (-c) y := by
    simpa using! (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).const_mul c)
  exact (hb.log h).ofReal_comp

theorem localWeight_parameter_derivative (c : ℝ) (α s : ℂ) (y : ℝ) :
    HasDerivAt (fun z : ℂ => localWeight c α z y) (localWeightS c α s y) s := by
  have h := (((hasDerivAt_id s).const_mul α).mul_const (spatialLog c y)).cexp
  simpa [localWeightS, localWeight, mul_assoc, mul_comm, mul_left_comm] using! h

theorem local_cpow_parameter_derivative {c y : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (α s : ℂ) :
    HasDerivAt (fun z : ℂ => ((1 - c * y : ℝ) : ℂ) ^ (α * z))
      ((α * (Real.log (1 - c * y) : ℂ)) *
        (((1 - c * y : ℝ) : ℂ) ^ (α * s))) s := by
  have he : (fun z : ℂ => localWeight c α z y) =
      (fun z : ℂ => ((1 - c * y : ℝ) : ℂ) ^ (α * z)) :=
    funext fun z => localWeight_eq_cpow hc hc1 hy α z
  have hd := localWeight_parameter_derivative c α s y
  rw [he] at hd
  simpa only [localWeightS, spatialLog, localWeight_eq_cpow hc hc1 hy α s] using hd

theorem localWeight_spatial_derivative {c y : ℝ} (α s : ℂ) (h : 1 - c * y ≠ 0) :
    HasDerivAt (localWeight c α s) (localWeightX c α s y) y := by
  change HasDerivAt (fun x : ℝ => Complex.exp ((α * s) * spatialLog c x))
    (((α * s) * spatialLogDerivative c y) * Complex.exp ((α * s) * spatialLog c y)) y
  have hd := ((spatialLog_hasDerivAt h).const_mul (α * s)).cexp
  simpa [mul_assoc, mul_comm, mul_left_comm] using! hd

theorem localWeight_mixed_derivative {c y : ℝ} (α s : ℂ) (h : 1 - c * y ≠ 0) :
    HasDerivAt (localWeightS c α s) (localWeightSX c α s y) y := by
  exact ((spatialLog_hasDerivAt h).const_mul α).mul (localWeight_spatial_derivative α s h)

theorem localWeight_continuousOn {c r : ℝ} (hc : 0 < c) (hc1 : c < 1) (α : ℂ) :
    ContinuousOn (fun p : ℂ × ℝ => localWeight c α p.1 p.2)
      (Metric.closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1) := by
  intro p hp
  have hn := (local_base_pos hc hc1 hp.2).ne'
  have hb : ContinuousAt (fun q : ℂ × ℝ => 1 - c * q.2) p := by fun_prop
  have hL : ContinuousAt (fun q : ℂ × ℝ => spatialLog c q.2) p :=
    Complex.continuous_ofReal.continuousAt.comp (hb.log hn)
  have hA : ContinuousAt (fun q : ℂ × ℝ => α * q.1) p := by fun_prop
  exact (Complex.continuous_exp.continuousAt.comp (hA.mul hL)).continuousWithinAt

theorem localWeightS_continuousOn {c r : ℝ} (hc : 0 < c) (hc1 : c < 1) (α : ℂ) :
    ContinuousOn (fun p : ℂ × ℝ => localWeightS c α p.1 p.2)
      (Metric.closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1) := by
  have hL : ContinuousOn (fun p : ℂ × ℝ => spatialLog c p.2)
      (Metric.closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1) := by
    intro p hp
    have hn := (local_base_pos hc hc1 hp.2).ne'
    have hb : ContinuousAt (fun q : ℂ × ℝ => 1 - c * q.2) p := by fun_prop
    exact (Complex.continuous_ofReal.continuousAt.comp (hb.log hn)).continuousWithinAt
  exact (continuousOn_const.mul hL).mul (localWeight_continuousOn hc hc1 α)

/-- Uniform bounds for the literal complex-power numerator and its parameter
derivative, on the localized interval and a full complex parameter disk. -/
theorem local_cpow_uniform_bounds {c r : ℝ} (hc : 0 < c) (hc1 : c < 1) (α : ℂ) :
    ∃ C : ℝ, ∀ s ∈ Metric.closedBall (0 : ℂ) r, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖((1 - c * y : ℝ) : ℂ) ^ (α * s)‖ ≤ C ∧
      ‖(α * (Real.log (1 - c * y) : ℂ)) *
        (((1 - c * y : ℝ) : ℂ) ^ (α * s))‖ ≤ C := by
  have hk : IsCompact (Metric.closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall (0 : ℂ) r).prod isCompact_Icc
  obtain ⟨CW, hCW⟩ := hk.exists_bound_of_continuousOn (localWeight_continuousOn hc hc1 α)
  obtain ⟨CS, hCS⟩ := hk.exists_bound_of_continuousOn (localWeightS_continuousOn hc hc1 α)
  refine ⟨max CW CS, ?_⟩
  intro s hs y hy
  simp only [← localWeight_eq_cpow hc hc1 hy α s]
  exact ⟨(hCW (s,y) ⟨hs,hy⟩).trans (le_max_left CW CS),
    (hCS (s,y) ⟨hs,hy⟩).trans (le_max_right CW CS)⟩

theorem localWeightX_continuousOn {c r : ℝ} (hc : 0 < c) (hc1 : c < 1) (α : ℂ) :
    ContinuousOn (fun p : ℂ × ℝ => localWeightX c α p.1 p.2)
      (Metric.closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1) := by
  intro p hp
  have hn := (local_base_pos hc hc1 hp.2).ne'
  have hb : ContinuousAt (fun q : ℂ × ℝ => 1 - c * q.2) p := by fun_prop
  have hL : ContinuousAt (fun q : ℂ × ℝ => spatialLog c q.2) p :=
    Complex.continuous_ofReal.continuousAt.comp (hb.log hn)
  have hLX : ContinuousAt (fun q : ℂ × ℝ => spatialLogDerivative c q.2) p :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.div hb hn)
  have hA : ContinuousAt (fun q : ℂ × ℝ => α * q.1) p := by fun_prop
  have hW : ContinuousAt (fun q : ℂ × ℝ => localWeight c α q.1 q.2) p :=
    Complex.continuous_exp.continuousAt.comp (hA.mul hL)
  exact ((hA.mul hLX).mul hW).continuousWithinAt

theorem localWeightSX_continuousOn {c r : ℝ} (hc : 0 < c) (hc1 : c < 1) (α : ℂ) :
    ContinuousOn (fun p : ℂ × ℝ => localWeightSX c α p.1 p.2)
      (Metric.closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1) := by
  intro p hp
  have hn := (local_base_pos hc hc1 hp.2).ne'
  have hb : ContinuousAt (fun q : ℂ × ℝ => 1 - c * q.2) p := by fun_prop
  have hL : ContinuousAt (fun q : ℂ × ℝ => spatialLog c q.2) p :=
    Complex.continuous_ofReal.continuousAt.comp (hb.log hn)
  have hLX : ContinuousAt (fun q : ℂ × ℝ => spatialLogDerivative c q.2) p :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.div hb hn)
  have hA : ContinuousAt (fun q : ℂ × ℝ => α * q.1) p := by fun_prop
  have hW : ContinuousAt (fun q : ℂ × ℝ => localWeight c α q.1 q.2) p :=
    Complex.continuous_exp.continuousAt.comp (hA.mul hL)
  have hX : ContinuousAt (fun q : ℂ × ℝ => localWeightX c α q.1 q.2) p := (hA.mul hLX).mul hW
  exact (((continuousAt_const.mul hLX).mul hW).add
    ((continuousAt_const.mul hL).mul hX)).continuousWithinAt

/-- Actual derivative bounds, derived from compactness away from x=1. -/
theorem localWeight_controlled {c r : ℝ} (hc : 0 < c) (hc1 : c < 1) (α : ℂ) :
    ∃ C : ℝ, ControlledEndpointFamily (localWeight c α) (localWeightS c α)
      (localWeightX c α) (localWeightSX c α) r C := by
  have hk : IsCompact (Metric.closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall (0 : ℂ) r).prod isCompact_Icc
  obtain ⟨CX, hCX⟩ := hk.exists_bound_of_continuousOn (localWeightX_continuousOn hc hc1 α)
  obtain ⟨CSX, hCSX⟩ := hk.exists_bound_of_continuousOn (localWeightSX_continuousOn hc hc1 α)
  refine ⟨max CX CSX, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs y hy
    exact localWeight_parameter_derivative c α s y
  · intro s hs y hy
    exact localWeight_spatial_derivative α s (local_base_pos hc hc1 hy).ne'
  · intro s hs y hy
    exact localWeight_mixed_derivative α s (local_base_pos hc hc1 hy).ne'
  · intro s hs y hy
    have hclosed : s ∈ Metric.closedBall (0 : ℂ) r := Metric.mem_closedBall.mpr (Metric.mem_ball.mp hs).le
    exact (hCX (s,y) ⟨hclosed,hy⟩).trans (le_max_left CX CSX)
  · intro s hs y hy
    have hclosed : s ∈ Metric.closedBall (0 : ℂ) r := Metric.mem_closedBall.mpr (Metric.mem_ball.mp hs).le
    exact (hCSX (s,y) ⟨hclosed,hy⟩).trans (le_max_right CX CSX)

/-- The literal localized integral is genuinely convergent for Re(s)>0. -/
theorem local_cpow_integrable {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (α s : ℂ)
    (hs : 0 < s.re) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) *
      (((1 - x : ℝ) : ℂ) ^ (α * s))) volume 0 c := by
  have hp : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1)) volume 0 c :=
    intervalIntegral.intervalIntegrable_cpow' (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  apply hp.mul_continuousOn
  have hb : ContinuousOn (fun x : ℝ => ((1 - x : ℝ) : ℂ)) (uIcc (0 : ℝ) c) := by fun_prop
  apply hb.cpow_const
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) c := by simpa [uIcc_of_le hc.le] using hx
  exact Complex.ofReal_mem_slitPlane.mpr (by linarith [hx'.2])

/-- The endpoint-localized literal complex-power integral has residue one. -/
theorem local_cpow_residue {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (α : ℂ) :
    Tendsto (fun s : ℂ => s * ∫ x : ℝ in (0 : ℝ)..c,
      (x : ℂ) ^ (s - 1) * (((1 - x : ℝ) : ℂ) ^ (α * s)))
      (𝓝[{s : ℂ | 0 < s.re}] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
  obtain ⟨C, hC⟩ := localWeight_controlled (r := (1 : ℝ) / 2) hc hc1 α
  let f : ℂ → ℝ → ℂ := fun s x => Complex.exp ((α * s) * (Real.log (1 - x) : ℂ))
  have he : rescaledFamily c f = localWeight c α := rfl
  have hlocal : ControlledEndpointFamily (rescaledFamily c f) (localWeightS c α)
      (localWeightX c α) (localWeightSX c α) (1 / 2) C := by rwa [he]
  have ht := local_family_residue_limit hc (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1) hlocal
  simp only [f, mul_zero, zero_mul, Complex.exp_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall fun s => congrArg (fun z : ℂ => s * z) ?_
  unfold localIntegral
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) c := by simpa [uIcc_of_le hc.le] using hx
  have hp : 0 < 1 - x := by linarith [hx'.2]
  change (x : ℂ) ^ (s - 1) * Complex.exp ((α * s) * (Real.log (1 - x) : ℂ)) =
    (x : ℂ) ^ (s - 1) * (((1 - x : ℝ) : ℂ) ^ (α * s))
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le]
  congr 2
  ring

/-- Physical ray convention: the Mellin variable is sigma=alphaPrime*sI.
This scalar ray result does not assert a joint expansion in independent channels. -/
theorem local_alpha_residue {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {sI t : ℂ}
    (hsI : sI ≠ 0) :
    Tendsto (fun a : ℂ => a * ∫ x : ℝ in (0 : ℝ)..c,
      (x : ℂ) ^ (a * sI - 1) * (((1 - x : ℝ) : ℂ) ^ (a * t)))
      (𝓝[{a : ℂ | 0 < (a * sI).re}] (0 : ℂ)) (𝓝 (1 / sI)) := by
  have hcA : ContinuousAt (fun a : ℂ => a * sI) 0 := by fun_prop
  have hA : Tendsto (fun a : ℂ => a * sI)
      (𝓝[{a : ℂ | 0 < (a * sI).re}] (0 : ℂ)) (𝓝[{s : ℂ | 0 < s.re}] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, self_mem_nhdsWithin⟩
    simpa only [zero_mul] using hcA.tendsto.mono_left nhdsWithin_le_nhds
  have ht := ((local_cpow_residue hc hc1 (t / sI)).comp hA).div_const sI
  apply ht.congr'
  refine Eventually.of_forall fun a => ?_
  have he : (t / sI) * (a * sI) = a * t := by field_simp
  change (a * sI * ∫ x : ℝ in (0 : ℝ)..c,
    (x : ℂ) ^ (a * sI - 1) * (((1 - x : ℝ) : ℂ) ^ ((t / sI) * (a * sI)))) / sI =
    a * ∫ x : ℝ in (0 : ℝ)..c,
      (x : ℂ) ^ (a * sI - 1) * (((1 - x : ℝ) : ℂ) ^ (a * t))
  rw [he]
  field_simp

end YMEYM.LocalKobaNielsen20261005
