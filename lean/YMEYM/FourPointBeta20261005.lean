import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

/-!
# The oriented four-point disk integral

The worldsheet object below is an interval integral, not a Gamma-ratio definition.
Its domain is `Re (a*s) > 0` and `Re (1+a*t) > 0`. The Gamma ratio is proved equal
to its oriented pairing on that domain and is separately a regular germ at `a=0`.
The raw, totalized integral has value zero at `a=0`; its regular germ has value one.

The source dictionary is manuscript v1.16 Appendix B.1, `eq:gd-z-normalization`,
and R71v2 Eqs. (2.1)--(2.5), (3.1), (3.3), (3.7). The gauge-fixing and the
Parke--Taylor sign are documented in the concordance; the integral itself is literal.
-/

namespace YMEYM.FourPointBeta20261005

-- Elaboration may unfold the equivalent self-module instance paths. This does
-- not change the theorem statement, kernel trust, or any mathematical input.
set_option backward.isDefEq.respectTransparency false

open Complex Filter Set MeasureTheory
open scoped Topology Real

noncomputable section

/-- Gauge-fixed Koba--Nielsen/dual Parke--Taylor integrand for `(1234|1243)`,
with the overall minus sign kept in `orientedDisk`. -/
def diskIntegrand (a s t : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (a * s - 1) * (1 - (x : ℂ)) ^ (a * t)

/-- Koba--Nielsen factors times the literal dual Parke--Taylor factor `-1/x`
after fixing `(z₁,z₃,z₄)=(0,1,∞)`. -/
def gaugeFixedIntegrand (a s t : ℂ) (x : ℝ) : ℂ :=
  (-1 / (x : ℂ)) * (x : ℂ) ^ (a * s) * (1 - (x : ℂ)) ^ (a * t)

def gaugeFixedDisk (a s t : ℂ) : ℂ :=
  a * ∫ x : ℝ in 0..1, gaugeFixedIntegrand a s t x

theorem gaugeFixedIntegrand_eq {x : ℝ} (hx : 0 < x) (a s t : ℂ) :
    gaugeFixedIntegrand a s t x = -diskIntegrand a s t x := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  unfold gaugeFixedIntegrand diskIntegrand
  rw [cpow_sub _ _ hxc, cpow_one]
  ring

/-- The actual oriented scalar disk integral; the factor `a` is the four-point
specialization of the normalized factor `a^(n-3)`. -/
def orientedDisk (a s t : ℂ) : ℂ :=
  -a * ∫ x : ℝ in 0..1, diskIntegrand a s t x

/-- The inverse of the oriented leading double-partial `m₄=-1/s`. -/
def orientedKernel (s : ℂ) : ℂ := -s

/-- Actual integral paired with the oriented kernel. -/
def diskPairing (a s t : ℂ) : ℂ := orientedDisk a s t * orientedKernel s

/-- Convergence assumptions for the literal disk integral. -/
def Convergent (a s t : ℂ) : Prop :=
  0 < (a * s).re ∧ 0 < (1 + a * t).re

/-- The meromorphic Gamma expression, used only after proving the integral bridge. -/
def gammaRatio (s t : ℂ) (a : ℂ) : ℂ :=
  Gamma (1 + a * s) * Gamma (1 + a * t) / Gamma (1 + a * (s + t))

theorem gaugeFixedDisk_eq_orientedDisk (a s t : ℂ) :
    gaugeFixedDisk a s t = orientedDisk a s t := by
  unfold gaugeFixedDisk orientedDisk
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
    (fun x hx => gaugeFixedIntegrand_eq hx.1 a s t), intervalIntegral.integral_neg]
  ring

theorem disk_integrable {a s t : ℂ} (h : Convergent a s t) :
    IntervalIntegrable (diskIntegrand a s t) volume 0 1 := by
  convert betaIntegral_convergent h.1 h.2 using 1
  ext x
  simp [diskIntegrand]

theorem gaugeFixed_disk_integrable {a s t : ℂ} (h : Convergent a s t) :
    IntervalIntegrable (gaugeFixedIntegrand a s t) volume 0 1 := by
  apply (disk_integrable h).neg.congr_uIoo
  rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  intro x hx
  exact (gaugeFixedIntegrand_eq hx.1 a s t).symm

theorem disk_integral_eq_beta (a s t : ℂ) :
    (∫ x : ℝ in 0..1, diskIntegrand a s t x) = betaIntegral (a * s) (1 + a * t) := by
  simp [diskIntegrand, betaIntegral]

theorem disk_pairing_eq_gammaRatio {a s t : ℂ} (h : Convergent a s t) :
    diskPairing a s t = gammaRatio s t a := by
  have has : a * s ≠ 0 := by
    intro hz
    simpa [hz] using h.1
  rw [diskPairing, orientedDisk, orientedKernel, disk_integral_eq_beta,
    betaIntegral_eq_Gamma_mul_div _ _ h.1 h.2]
  unfold gammaRatio
  rw [show 1 + a * s = a * s + 1 by ring, Gamma_add_one _ has]
  rw [show a * s + (1 + a * t) = 1 + a * (s + t) by ring]
  ring

/-- R71 uses `a_R=2a`, `s_R=s/2`, and the manuscript scales `Z_R` by `1/2`. -/
theorem disk_normalization_scale (a s t : ℂ) :
    (1 / 2 : ℂ) * orientedDisk (2 * a) (s / 2) (t / 2) = orientedDisk a s t := by
  unfold orientedDisk diskIntegrand
  have hs : 2 * a * (s / 2) = a * s := by ring
  have ht : 2 * a * (t / 2) = a * t := by ring
  rw [hs, ht]
  ring

theorem kernel_normalization_scale (s : ℂ) :
    2 * orientedKernel (s / 2) = orientedKernel s := by
  unfold orientedKernel
  ring

theorem gammaRatio_normalization_scale (a s t : ℂ) :
    gammaRatio (s / 2) (t / 2) (2 * a) = gammaRatio s t a := by
  unfold gammaRatio
  rw [show 2 * a * (s / 2) = a * s by ring,
    show 2 * a * (t / 2) = a * t by ring,
    show 2 * a * (s / 2 + t / 2) = a * (s + t) by ring]

/-- Mathlib totalizes a nonconvergent Bochner integral. This value must not be
confused with the regular analytic continuation at the expansion point. -/
theorem raw_disk_pairing_zero (s t : ℂ) : diskPairing 0 s t = 0 := by
  simp [diskPairing, orientedDisk]

theorem gammaRatio_zero (s t : ℂ) : gammaRatio s t 0 = 1 := by
  simp [gammaRatio, Gamma_one]

theorem analyticAt_Gamma_one : AnalyticAt ℂ Gamma 1 := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  filter_upwards [hopen.mem_nhds (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})] with z hz
  exact (hasDerivAt_Gamma_of_re_pos hz).differentiableAt

theorem analyticAt_gammaAffine_zero (c : ℂ) :
    AnalyticAt ℂ (fun a : ℂ => Gamma (1 + a * c)) 0 :=
  analyticAt_Gamma_one.fun_comp_of_eq (by fun_prop) (by simp)

theorem hasDerivAt_gammaAffine_zero (c : ℂ) :
    HasDerivAt (fun a : ℂ => Gamma (1 + a * c)) (deriv Gamma 1 * c) 0 := by
  convert analyticAt_Gamma_one.differentiableAt.hasDerivAt.scomp_of_eq (x := 0)
    (((hasDerivAt_id (0 : ℂ)).mul_const c).const_add 1) (by simp) using 1
  · rfl
  · simp [smul_eq_mul, mul_comm]

theorem analyticAt_gammaRatio_zero (s t : ℂ) : AnalyticAt ℂ (gammaRatio s t) 0 := by
  exact (analyticAt_gammaAffine_zero s).mul (analyticAt_gammaAffine_zero t) |>.div
    (analyticAt_gammaAffine_zero (s + t)) (by simp [Gamma_one])

/-- The linear term vanishes without any assumption on the kinematic values. -/
theorem hasDerivAt_gammaRatio_zero (s t : ℂ) :
    HasDerivAt (gammaRatio s t) 0 0 := by
  convert ((hasDerivAt_gammaAffine_zero s).mul (hasDerivAt_gammaAffine_zero t)).div
    (hasDerivAt_gammaAffine_zero (s + t)) (by simp [Gamma_one]) using 1
  · rfl
  · simp [Gamma_one]
    ring

/-- Gamma reflection after removing its removable zero at `z=0`. This is a
literal germ identity; no value of a Gamma second derivative is assumed. -/
theorem gamma_reflection_germ :
    (fun z : ℂ => Gamma (1 + z) * Gamma (1 - z) * sin ((Real.pi : ℂ) * z))
      =ᶠ[𝓝 0] (fun z : ℂ => (Real.pi : ℂ) * z) := by
  have hplus : ∀ᶠ z : ℂ in 𝓝 0, 0 < (1 + z).re := by
    have hopen : IsOpen {z : ℂ | 0 < (1 + z).re} := isOpen_lt continuous_const (by fun_prop)
    exact hopen.mem_nhds (by simp)
  have hminus : ∀ᶠ z : ℂ in 𝓝 0, 0 < (1 - z).re := by
    have hopen : IsOpen {z : ℂ | 0 < (1 - z).re} := isOpen_lt continuous_const (by fun_prop)
    exact hopen.mem_nhds (by simp)
  filter_upwards [hplus, hminus] with z hp hm
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hgplus := Gamma_ne_zero_of_re_pos hp
  have hgminus := Gamma_ne_zero_of_re_pos hm
  have hg : Gamma z ≠ 0 := by
    intro hzero
    rw [show 1 + z = z + 1 by ring, Gamma_add_one z hz, hzero, mul_zero] at hgplus
    exact hgplus rfl
  have hsin : sin ((Real.pi : ℂ) * z) ≠ 0 := by
    intro hzero
    have hreflection := Gamma_mul_Gamma_one_sub z
    rw [hzero, div_zero] at hreflection
    exact mul_ne_zero hg hgminus hreflection
  rw [show 1 + z = z + 1 by ring, Gamma_add_one z hz]
  calc
    z * Gamma z * Gamma (1 - z) * sin ((Real.pi : ℂ) * z) =
        z * (Gamma z * Gamma (1 - z)) * sin ((Real.pi : ℂ) * z) := by ring
    _ = z * ((Real.pi : ℂ) / sin ((Real.pi : ℂ) * z)) * sin ((Real.pi : ℂ) * z) := by
      rw [Gamma_mul_Gamma_one_sub]
    _ = (Real.pi : ℂ) * z := by
      rw [mul_assoc, div_mul_cancel₀ _ hsin]
      ring

/-- The exact Gamma second-derivative combination needed by the four-point
Taylor coefficient, derived from the third derivative of the reflection germ. -/
theorem gamma_second_variance :
    iteratedDeriv 2 Gamma 1 - (deriv Gamma 1) ^ 2 = (Real.pi : ℂ) ^ 2 / 6 := by
  have hg : AnalyticAt ℂ (fun z : ℂ => Gamma (1 + z)) 0 :=
    analyticAt_Gamma_one.fun_comp_of_eq (by fun_prop) (by simp)
  have hgm : AnalyticAt ℂ (fun z : ℂ => Gamma (1 - z)) 0 :=
    analyticAt_Gamma_one.fun_comp_of_eq (by fun_prop) (by simp)
  have href := gamma_reflection_germ.iteratedDeriv_eq 3
  rw [iteratedDeriv_fun_mul (f := fun z : ℂ => Gamma (1 + z) * Gamma (1 - z))
    (g := fun z : ℂ => sin ((Real.pi : ℂ) * z)) (hg.mul hgm).contDiffAt (by fun_prop)] at href
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_self, Nat.choose_two_right, Nat.cast_one, Nat.cast_ofNat] at href
  have hs (n : ℕ) : iteratedDeriv n (fun z : ℂ => sin ((Real.pi : ℂ) * z)) 0 =
      (Real.pi : ℂ) ^ n * iteratedDeriv n sin 0 := by
    rw [iteratedDeriv_comp_const_mul Complex.contDiff_sin]
    simp
  have ht (n : ℕ) : iteratedDeriv n (fun z : ℂ => Gamma (1 + z)) 0 =
      iteratedDeriv n Gamma 1 := by
    rw [iteratedDeriv_comp_const_add]
    simp
  have htm (n : ℕ) : iteratedDeriv n (fun z : ℂ => Gamma (1 - z)) 0 =
      (-1 : ℂ) ^ n * iteratedDeriv n Gamma 1 := by
    change iteratedDeriv n (fun z : ℂ => (fun w : ℂ => Gamma (1 + w)) (-z)) 0 = _
    convert iteratedDeriv_comp_neg n (fun w : ℂ => Gamma (1 + w)) (0 : ℂ) using 1
    simp [smul_eq_mul, ht]
  have hprod : iteratedDeriv 2 (fun z : ℂ => Gamma (1 + z) * Gamma (1 - z)) 0 =
      2 * (iteratedDeriv 2 Gamma 1 - (deriv Gamma 1) ^ 2) := by
    rw [iteratedDeriv_fun_mul hg.contDiffAt hgm.contDiffAt]
    simp [Finset.sum_range_succ, ht, htm, Gamma_one, iteratedDeriv_one]
    ring
  have hlin : iteratedDeriv 3 (fun z : ℂ => (Real.pi : ℂ) * z) 0 = 0 := by
    convert iteratedDeriv_const_mul_field (n := 3) (x := (0 : ℂ))
      (Real.pi : ℂ) (fun z : ℂ => z) using 1
    simp [iteratedDeriv_fun_id]
  simp [hs, hprod, Gamma_one, hlin] at href
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply (mul_left_cancel₀ hpi)
  linear_combination href / 6

theorem gammaAffine_second_derivative (c : ℂ) :
    iteratedDeriv 2 (fun a : ℂ => Gamma (1 + a * c)) 0 = iteratedDeriv 2 Gamma 1 * c ^ 2 := by
  have heq : deriv (fun a : ℂ => Gamma (1 + a * c))
      =ᶠ[𝓝 0] (fun a : ℂ => deriv Gamma (1 + a * c) * c) := by
    have haff : ContinuousAt (fun a : ℂ => 1 + a * c) 0 := by fun_prop
    have hnear : ∀ᶠ z : ℂ in 𝓝 (1 + (0 : ℂ) * c), AnalyticAt ℂ Gamma z := by
      simpa using analyticAt_Gamma_one.eventually_analyticAt
    filter_upwards [haff.tendsto.eventually hnear] with a ha
    convert (ha.differentiableAt.hasDerivAt.scomp a
      (((hasDerivAt_id a).mul_const c).const_add 1)).deriv using 1
    · rfl
    · simp [smul_eq_mul, mul_comm]
  have hsecond : HasDerivAt (fun a : ℂ => deriv Gamma (1 + a * c) * c)
      (iteratedDeriv 2 Gamma 1 * c ^ 2) 0 := by
    convert (analyticAt_Gamma_one.deriv.differentiableAt.hasDerivAt.scomp_of_eq (x := 0)
      (((hasDerivAt_id (0 : ℂ)).mul_const c).const_add 1) (by simp)).mul_const c using 1
    · rfl
    · simp [iteratedDeriv_succ', smul_eq_mul]
      ring
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  exact (hsecond.congr_of_eventuallyEq heq).deriv

/-- A proof of the actual analytic second coefficient. The equality is obtained
from a convergent integral bridge, analytic regularity, and Gamma reflection,
not from an assumed low-energy formula. -/
theorem gammaRatio_second_coefficient (s t : ℂ) :
    iteratedDeriv 2 (gammaRatio s t) 0 / 2 = -riemannZeta 2 * s * t := by
  have heq : (fun a : ℂ => gammaRatio s t a * Gamma (1 + a * (s + t)))
      =ᶠ[𝓝 0] (fun a : ℂ => Gamma (1 + a * s) * Gamma (1 + a * t)) := by
    have hnear : ∀ᶠ a : ℂ in 𝓝 0, Gamma (1 + a * (s + t)) ≠ 0 :=
      (analyticAt_gammaAffine_zero (s + t)).continuousAt.eventually_ne (by simp [Gamma_one])
    filter_upwards [hnear] with a ha
    exact div_mul_cancel₀ _ ha
  have h2 := heq.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_mul (f := gammaRatio s t)
      (g := fun a : ℂ => Gamma (1 + a * (s + t)))
      (analyticAt_gammaRatio_zero s t).contDiffAt (analyticAt_gammaAffine_zero (s + t)).contDiffAt,
    iteratedDeriv_fun_mul (analyticAt_gammaAffine_zero s).contDiffAt
      (analyticAt_gammaAffine_zero t).contDiffAt] at h2
  simp [Finset.sum_range_succ, gammaRatio_zero, hasDerivAt_gammaRatio_zero s t |>.deriv,
    iteratedDeriv_one, gammaAffine_second_derivative, hasDerivAt_gammaAffine_zero s |>.deriv,
    hasDerivAt_gammaAffine_zero t |>.deriv, Gamma_one] at h2
  rw [riemannZeta_two, ← gamma_second_variance]
  linear_combination h2 / 2

/-- Scalar coefficients of the genuine analytic Taylor series, including all
higher coefficients through their derivatives. -/
def gammaTaylorCoefficients (s t : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (gammaRatio s t) 0 / n.factorial

theorem gammaRatio_hasFPowerSeriesAt (s t : ℂ) :
    HasFPowerSeriesAt (gammaRatio s t)
      (FormalMultilinearSeries.ofScalars ℂ (gammaTaylorCoefficients s t)) 0 :=
  (analyticAt_gammaRatio_zero s t).hasFPowerSeriesAt

theorem gammaTaylorCoefficients_zero (s t : ℂ) : gammaTaylorCoefficients s t 0 = 1 := by
  simp [gammaTaylorCoefficients, gammaRatio_zero]

theorem gammaTaylorCoefficients_one (s t : ℂ) : gammaTaylorCoefficients s t 1 = 0 := by
  simp [gammaTaylorCoefficients, hasDerivAt_gammaRatio_zero s t |>.deriv]

theorem gammaTaylorCoefficients_two (s t : ℂ) :
    gammaTaylorCoefficients s t 2 = -riemannZeta 2 * s * t := by
  simpa [gammaTaylorCoefficients] using gammaRatio_second_coefficient s t

/-- An actual extension and power series exist. Integral equality is required
only in its declared convergence domain; the raw value at zero is not replaced. -/
theorem exists_regular_extension (s t : ℂ) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 1 ∧ HasDerivAt f 0 0 ∧
      iteratedDeriv 2 f 0 / 2 = -riemannZeta 2 * s * t ∧
      ∀ a : ℂ, Convergent a s t → diskPairing a s t = f a := by
  exact ⟨gammaRatio s t, analyticAt_gammaRatio_zero s t, gammaRatio_zero s t,
    hasDerivAt_gammaRatio_zero s t, gammaRatio_second_coefficient s t,
    fun _ h => disk_pairing_eq_gammaRatio h⟩

end

end YMEYM.FourPointBeta20261005
