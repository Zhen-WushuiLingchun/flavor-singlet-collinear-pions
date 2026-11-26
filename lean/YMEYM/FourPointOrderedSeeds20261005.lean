import YMEYM.FourPointBeta20261005
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Literal four-point Parke--Taylor seeds

Domain `(1234)` is fixed at `(z1,z3,z4)=(0,1,infinity)` and `z2=x`.
The six words below are actual finite open chains, with the infinity leg last.
Their integrals are defined before any Gamma expressions.  This successor does
not assert that totalized integrals equal regular germs at alpha zero.
-/

namespace YMEYM.FourPointOrderedSeeds20261005

set_option backward.isDefEq.respectTransparency false
open Complex Filter Set MeasureTheory
open scoped Topology Real
open YMEYM.FourPointBeta20261005

noncomputable section

/-- Three finite punctures in the declared gauge. Only labels 1,2,3 are used. -/
def puncture (x : ℝ) (i : ℕ) : ℂ :=
  if i = 1 then 0 else if i = 2 then (x : ℂ) else if i = 3 then 1 else 0

/-- Literal open-chain PT factor after removing the last infinity leg. -/
def openChainPT (x : ℝ) : List ℕ → ℂ
  | [i,j,k] => 1 / ((puncture x i - puncture x j) * (puncture x j - puncture x k))
  | _ => 0

def orderedIntegrand (w : List ℕ) (a s t : ℂ) (x : ℝ) : ℂ :=
  openChainPT x w * (x : ℂ) ^ (a * s) * (1 - (x : ℂ)) ^ (a * t)

/-- Actual normalized disk integral for an infinity-last PT ordering. -/
def orderedDisk (w : List ℕ) (a s t : ℂ) : ℂ :=
  a * ∫ x : ℝ in 0..1, orderedIntegrand w a s t x

theorem pt_same (x : ℝ) : openChainPT x [1,2,3] = 1 / ((x : ℂ) * (1-x)) := by
  change 1 / ((0-(x : ℂ))*((x : ℂ)-1)) = 1 / ((x : ℂ)*(1-(x : ℂ)))
  congr 1
  ring

theorem pt_s (x : ℝ) : openChainPT x [3,1,2] = -1 / (x : ℂ) := by
  change 1 / ((1-0)*(0-(x : ℂ))) = -1 / (x : ℂ)
  simp [div_eq_mul_inv]

theorem pt_t (x : ℝ) : openChainPT x [1,3,2] = -1 / (1-(x : ℂ)) := by
  change 1 / ((0-1)*(1-(x : ℂ))) = -1 / (1-(x : ℂ))
  rw [show (0-1)*(1-(x : ℂ)) = -(1-(x : ℂ)) by ring]
  rw [div_neg, neg_div]

theorem pt_reverse (x : ℝ) (i j k : ℕ) :
    openChainPT x [k,j,i] = openChainPT x [i,j,k] := by
  unfold openChainPT
  ring

theorem orderedDisk_reverse (i j k : ℕ) (a s t : ℂ) :
    orderedDisk [k,j,i] a s t = orderedDisk [i,j,k] a s t := by
  simp only [orderedDisk, orderedIntegrand, pt_reverse]

theorem orderedIntegrand_reverse (i j k : ℕ) (a s t : ℂ) :
    orderedIntegrand [k,j,i] a s t = orderedIntegrand [i,j,k] a s t := by
  funext x
  simp only [orderedIntegrand, pt_reverse]

theorem ordered_s_eq_previous (a s t : ℂ) :
    orderedDisk [3,1,2] a s t = orientedDisk a s t := by
  rw [← gaugeFixedDisk_eq_orientedDisk]
  simp [orderedDisk, orderedIntegrand, pt_s, gaugeFixedDisk, gaugeFixedIntegrand]

theorem ordered_s_integrable {a s t : ℂ} (h : Convergent a s t) :
    IntervalIntegrable (orderedIntegrand [3,1,2] a s t) volume 0 1 := by
  convert gaugeFixed_disk_integrable h using 1
  ext x
  rw [orderedIntegrand, pt_s]
  rfl

theorem ordered_t_integrand {x : ℝ} (hx : x < 1) (a s t : ℂ) :
    orderedIntegrand [1,3,2] a s t x =
      -((x : ℂ) ^ (a * s) * (1-(x : ℂ)) ^ (a * t - 1)) := by
  have hxc : 1-(x : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hx).ne'
  simp only [orderedIntegrand, pt_t, cpow_sub _ _ hxc, cpow_one]
  ring

theorem ordered_t_integrable {a s t : ℂ} (h : Convergent a t s) :
    IntervalIntegrable (orderedIntegrand [1,3,2] a s t) volume 0 1 := by
  have hh : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ (a*s) * (1-(x : ℂ)) ^ (a*t-1)) volume 0 1 := by
    convert betaIntegral_convergent h.2 h.1 using 1
    ext x
    simp
  apply hh.neg.congr_uIoo
  rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  intro x hx
  exact (ordered_t_integrand hx.2 a s t).symm

theorem ordered_t_eq_previous (a s t : ℂ) :
    orderedDisk [1,3,2] a s t = orientedDisk a t s := by
  unfold orderedDisk orientedDisk
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
    (fun x hx => ordered_t_integrand hx.2 a s t), intervalIntegral.integral_neg]
  have hb : (∫ x : ℝ in 0..1,
      (x : ℂ) ^ (a*s) * (1-(x : ℂ)) ^ (a*t-1)) = betaIntegral (1+a*s) (a*t) := by
    simp [betaIntegral]
  rw [hb, betaIntegral_symm (a*t) (1+a*s), disk_integral_eq_beta]
  ring

theorem gammaRatio_symm (s t a : ℂ) : gammaRatio t s a = gammaRatio s t a := by
  simp only [gammaRatio, add_comm t s, mul_comm (Gamma (1+a*t))]

/-- A regular Z candidate, whose identification with the integral is proved below. -/
def regularZ (w : List ℕ) (s t : ℂ) (a : ℂ) : ℂ :=
  (if w = [1,2,3] ∨ w = [3,2,1] then 1/s + 1/t
   else if w = [3,1,2] ∨ w = [2,1,3] then -1/s
   else if w = [1,3,2] ∨ w = [2,3,1] then -1/t else 0) * gammaRatio s t a

theorem ordered_s_eq_regular {a s t : ℂ} (h : Convergent a s t) :
    orderedDisk [3,1,2] a s t = regularZ [3,1,2] s t a := by
  have hs : s ≠ 0 := by
    intro hz
    simpa [hz] using h.1
  have he := disk_pairing_eq_gammaRatio h
  rw [diskPairing, orientedKernel] at he
  rw [ordered_s_eq_previous]
  change orientedDisk a s t = (-1/s)*gammaRatio s t a
  apply (mul_right_cancel₀ (neg_ne_zero.mpr hs))
  rw [he]
  field_simp

theorem ordered_t_eq_regular {a s t : ℂ} (h : Convergent a t s) :
    orderedDisk [1,3,2] a s t = regularZ [1,3,2] s t a := by
  have ht : t ≠ 0 := by
    intro hz
    simpa [hz] using h.1
  have he := disk_pairing_eq_gammaRatio h
  rw [diskPairing, orientedKernel, gammaRatio_symm] at he
  rw [ordered_t_eq_previous]
  change orientedDisk a t s = (-1/t)*gammaRatio s t a
  apply (mul_right_cancel₀ (neg_ne_zero.mpr ht))
  rw [he]
  field_simp

/-- Both endpoint poles of the same ordering must be integrable. -/
def BothConvergent (a s t : ℂ) : Prop := 0 < (a*s).re ∧ 0 < (a*t).re

theorem both_left {a s t : ℂ} (h : BothConvergent a s t) : Convergent a s t := by
  exact ⟨h.1, by simpa using (show 0 < 1 + (a*t).re by linarith [h.2])⟩

theorem both_right {a s t : ℂ} (h : BothConvergent a s t) : Convergent a t s := by
  exact ⟨h.2, by simpa using (show 0 < 1 + (a*s).re by linarith [h.1])⟩

theorem same_integrand_sum {x : ℝ} (hx : x ∈ Ioo 0 1) (a s t : ℂ) :
    orderedIntegrand [1,2,3] a s t x =
      -(orderedIntegrand [3,1,2] a s t x + orderedIntegrand [1,3,2] a s t x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have hx1 : 1-(x : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hx.2).ne'
  simp only [orderedIntegrand, pt_same, pt_s, pt_t]
  field_simp
  ring

theorem same_integral_sum {a s t : ℂ} (h : BothConvergent a s t) :
    orderedDisk [1,2,3] a s t =
      -(orderedDisk [3,1,2] a s t + orderedDisk [1,3,2] a s t) := by
  have hi : IntervalIntegrable (orderedIntegrand [3,1,2] a s t) volume 0 1 := by
    convert gaugeFixed_disk_integrable (both_left h) using 1
    ext x
    rw [orderedIntegrand, pt_s]
    rfl
  unfold orderedDisk
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
    (fun x hx => same_integrand_sum hx a s t), intervalIntegral.integral_neg,
    intervalIntegral.integral_add hi (ordered_t_integrable (both_right h))]
  ring

theorem ordered_same_integrable {a s t : ℂ} (h : BothConvergent a s t) :
    IntervalIntegrable (orderedIntegrand [1,2,3] a s t) volume 0 1 := by
  apply ((ordered_s_integrable (both_left h)).add
    (ordered_t_integrable (both_right h))).neg.congr_uIoo
  rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  intro x hx
  exact (same_integrand_sum hx a s t).symm

theorem ordered_same_eq_regular {a s t : ℂ} (h : BothConvergent a s t) :
    orderedDisk [1,2,3] a s t = regularZ [1,2,3] s t a := by
  rw [same_integral_sum h, ordered_s_eq_regular (both_left h),
    ordered_t_eq_regular (both_right h)]
  norm_num [regularZ]
  ring

theorem analyticAt_regularZ (w : List ℕ) (s t : ℂ) : AnalyticAt ℂ (regularZ w s t) 0 := by
  exact analyticAt_const.mul (analyticAt_gammaRatio_zero s t)

/-- Coefficients are derivatives of the regular analytic function, not target values. -/
def zTaylorCoefficients (w : List ℕ) (s t : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (regularZ w s t) 0 / n.factorial

theorem regularZ_hasFPowerSeriesAt (w : List ℕ) (s t : ℂ) :
    HasFPowerSeriesAt (regularZ w s t)
      (FormalMultilinearSeries.ofScalars ℂ (zTaylorCoefficients w s t)) 0 :=
  (analyticAt_regularZ w s t).hasFPowerSeriesAt

theorem zTaylorCoefficients_scaling (w : List ℕ) (s t : ℂ) (n : ℕ) :
    zTaylorCoefficients w s t n = regularZ w s t 0 * gammaTaylorCoefficients s t n := by
  unfold zTaylorCoefficients regularZ gammaTaylorCoefficients
  rw [iteratedDeriv_const_mul_field, gammaRatio_zero]
  ring

theorem zTaylor_one (w : List ℕ) (s t : ℂ) : zTaylorCoefficients w s t 1 = 0 := by
  rw [zTaylorCoefficients_scaling, gammaTaylorCoefficients_one, mul_zero]

theorem zTaylor_s_zero (s t : ℂ) : zTaylorCoefficients [3,1,2] s t 0 = -1/s := by
  simp [zTaylorCoefficients_scaling, regularZ, gammaRatio_zero, gammaTaylorCoefficients_zero]

theorem zTaylor_s_two (s t : ℂ) (hs : s ≠ 0) :
    zTaylorCoefficients [3,1,2] s t 2 = riemannZeta 2 * t := by
  rw [zTaylorCoefficients_scaling, gammaTaylorCoefficients_two]
  norm_num [regularZ, gammaRatio_zero]
  field_simp

theorem zTaylor_t_zero (s t : ℂ) : zTaylorCoefficients [1,3,2] s t 0 = -1/t := by
  simp [zTaylorCoefficients_scaling, regularZ, gammaRatio_zero, gammaTaylorCoefficients_zero]

theorem zTaylor_t_two (s t : ℂ) (ht : t ≠ 0) :
    zTaylorCoefficients [1,3,2] s t 2 = riemannZeta 2 * s := by
  rw [zTaylorCoefficients_scaling, gammaTaylorCoefficients_two]
  norm_num [regularZ, gammaRatio_zero]
  field_simp

theorem zTaylor_same_zero (s t : ℂ) :
    zTaylorCoefficients [1,2,3] s t 0 = 1/s + 1/t := by
  simp [zTaylorCoefficients_scaling, regularZ, gammaRatio_zero, gammaTaylorCoefficients_zero]

theorem zTaylor_same_two (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) :
    zTaylorCoefficients [1,2,3] s t 2 = -riemannZeta 2 * (s+t) := by
  rw [zTaylorCoefficients_scaling, gammaTaylorCoefficients_two]
  norm_num [regularZ, gammaRatio_zero]
  field_simp
  ring

/-- Exhaustive infinity-last ordering classification, proved by list permutation. -/
theorem prefix_cases (w : List ℕ) (hw : w.Perm [1,2,3]) :
    w = [1,2,3] ∨ w = [1,3,2] ∨ w = [2,1,3] ∨
      w = [2,3,1] ∨ w = [3,1,2] ∨ w = [3,2,1] := by
  have hm := List.mem_permutations.mpr hw
  simp [List.permutations] at hm
  tauto

theorem regularZ_reverse_s (s t : ℂ) : regularZ [2,1,3] s t = regularZ [3,1,2] s t := by
  funext a
  norm_num [regularZ]

theorem regularZ_reverse_t (s t : ℂ) : regularZ [2,3,1] s t = regularZ [1,3,2] s t := by
  funext a
  norm_num [regularZ]

theorem regularZ_reverse_same (s t : ℂ) : regularZ [3,2,1] s t = regularZ [1,2,3] s t := by
  funext a
  norm_num [regularZ]

/-- All six PT integrals on a common convergence domain, without a basis-shape restriction. -/
theorem ordered_all_eq_regular (w : List ℕ) (hw : w.Perm [1,2,3])
    {a s t : ℂ} (h : BothConvergent a s t) :
    orderedDisk w a s t = regularZ w s t a := by
  rcases prefix_cases w hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordered_same_eq_regular h
  · exact ordered_t_eq_regular (both_right h)
  · rw [orderedDisk_reverse, regularZ_reverse_s]
    exact ordered_s_eq_regular (both_left h)
  · rw [orderedDisk_reverse, regularZ_reverse_t]
    exact ordered_t_eq_regular (both_right h)
  · exact ordered_s_eq_regular (both_left h)
  · rw [orderedDisk_reverse, regularZ_reverse_same]
    exact ordered_same_eq_regular h

theorem ordered_all_integrable (w : List ℕ) (hw : w.Perm [1,2,3])
    {a s t : ℂ} (h : BothConvergent a s t) :
    IntervalIntegrable (orderedIntegrand w a s t) volume 0 1 := by
  rcases prefix_cases w hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordered_same_integrable h
  · exact ordered_t_integrable (both_right h)
  · rw [orderedIntegrand_reverse]
    exact ordered_s_integrable (both_left h)
  · rw [orderedIntegrand_reverse]
    exact ordered_t_integrable (both_right h)
  · exact ordered_s_integrable (both_left h)
  · rw [orderedIntegrand_reverse]
    exact ordered_same_integrable h

/-- For s=0 the old one-endpoint convergence domain is empty. -/
theorem not_convergent_zero_s (a t : ℂ) : ¬ Convergent a 0 t := by
  simp [Convergent]

/-- A nonzero s gives an actual punctured accumulation set, not a vacuous extension. -/
theorem frequently_convergent (s t : ℂ) (hs : s ≠ 0) :
    ∃ᶠ a : ℂ in 𝓝[≠] 0, Convergent a s t := by
  have hc : Tendsto (fun e : ℝ => (e : ℂ)/s) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    have hc0 : ContinuousAt (fun e : ℝ => (e : ℂ)/s) 0 := by fun_prop
    have hh : Tendsto (fun e : ℝ => (e : ℂ)/s) (𝓝 0) (𝓝 (0 : ℂ)) := by
      simpa using hc0.tendsto
    exact hh.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := by
    exact self_mem_nhdsWithin
  have hpunct : Tendsto (fun e : ℝ => (e : ℂ)/s) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hc, hp.mono ?_⟩
    intro e he
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact div_ne_zero (by exact_mod_cast he.ne') hs
  have hright : ∀ᶠ a : ℂ in 𝓝 0, 0 < (1+a*t).re := by
    exact (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp)
  apply hpunct.frequently
  apply Filter.Eventually.frequently
  filter_upwards [hp, hc.eventually hright] with e he ht
  refine ⟨?_, ht⟩
  simpa [div_mul_cancel₀ _ hs] using he

/-- Any analytic extension agreeing with the actual s-channel integral is the same germ. -/
theorem unique_s_extension (s t : ℂ) (hs : s ≠ 0) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0)
    (he : ∀ᶠ a : ℂ in 𝓝 0, Convergent a s t → orderedDisk [3,1,2] a s t = f a) :
    f =ᶠ[𝓝 0] regularZ [3,1,2] s t := by
  apply (hf.frequently_eq_iff_eventually_eq (analyticAt_regularZ _ s t)).mp
  apply (frequently_convergent s t hs).mp
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with a ha hconv
  exact (ha hconv).symm.trans (ordered_s_eq_regular hconv)

theorem unique_t_extension (s t : ℂ) (ht : t ≠ 0) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0)
    (he : ∀ᶠ a : ℂ in 𝓝 0, Convergent a t s → orderedDisk [1,3,2] a s t = f a) :
    f =ᶠ[𝓝 0] regularZ [1,3,2] s t := by
  apply (hf.frequently_eq_iff_eventually_eq (analyticAt_regularZ _ s t)).mp
  apply (frequently_convergent t s ht).mp
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with a ha hconv
  exact (ha hconv).symm.trans (ordered_t_eq_regular hconv)

/-- Generic-s uniqueness for the previously accepted F-level pairing as well. -/
theorem unique_pairing_extension (s t : ℂ) (hs : s ≠ 0) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0)
    (he : ∀ᶠ a : ℂ in 𝓝 0, Convergent a s t → diskPairing a s t = f a) :
    f =ᶠ[𝓝 0] gammaRatio s t := by
  apply (hf.frequently_eq_iff_eventually_eq (analyticAt_gammaRatio_zero s t)).mp
  apply (frequently_convergent s t hs).mp
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with a ha hconv
  exact (ha hconv).symm.trans (disk_pairing_eq_gammaRatio hconv)

/-- The same-order convergence cone, when nonempty, accumulates at alpha zero. -/
theorem frequently_both_convergent (s t b : ℂ) (hb : BothConvergent b s t) :
    ∃ᶠ a : ℂ in 𝓝[≠] 0, BothConvergent a s t := by
  have hb0 : b ≠ 0 := by
    intro hz
    simp [BothConvergent, hz] at hb
  have hc0 : ContinuousAt (fun e : ℝ => (e : ℂ)*b) 0 := by fun_prop
  have hc : Tendsto (fun e : ℝ => (e : ℂ)*b) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    have hh : Tendsto (fun e : ℝ => (e : ℂ)*b) (𝓝 0) (𝓝 (0 : ℂ)) := by
      simpa using hc0.tendsto
    exact hh.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hpunct : Tendsto (fun e : ℝ => (e : ℂ)*b) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hc, hp.mono ?_⟩
    intro e he
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact mul_ne_zero (by exact_mod_cast he.ne') hb0
  apply hpunct.frequently
  apply Filter.Eventually.frequently
  filter_upwards [hp] with e he
  constructor
  · simpa [mul_assoc] using mul_pos he hb.1
  · simpa [mul_assoc] using mul_pos he hb.2

theorem unique_all_extension (w : List ℕ) (hw : w.Perm [1,2,3])
    (s t b : ℂ) (hb : BothConvergent b s t) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0)
    (he : ∀ᶠ a : ℂ in 𝓝 0, BothConvergent a s t → orderedDisk w a s t = f a) :
    f =ᶠ[𝓝 0] regularZ w s t := by
  apply (hf.frequently_eq_iff_eventually_eq (analyticAt_regularZ _ s t)).mp
  apply (frequently_both_convergent s t b hb).mp
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with a ha hconv
  exact (ha hconv).symm.trans (ordered_all_eq_regular w hw hconv)

/-- Even nonzero s,t do not imply same-order convergence: t=-s is excluded. -/
theorem not_both_convergent_opposite (a s : ℂ) : ¬ BothConvergent a s (-s) := by
  simp only [BothConvergent, mul_neg, neg_re]
  rintro ⟨hs, ht⟩
  linarith

theorem ordered_normalization_scale (w : List ℕ) (a s t : ℂ) :
    (1/2 : ℂ) * orderedDisk w (2*a) (s/2) (t/2) = orderedDisk w a s t := by
  unfold orderedDisk orderedIntegrand
  rw [show 2*a*(s/2) = a*s by ring, show 2*a*(t/2) = a*t by ring]
  ring

theorem raw_orderedDisk_zero (w : List ℕ) (s t : ℂ) : orderedDisk w 0 s t = 0 := by
  simp [orderedDisk]

end
end YMEYM.FourPointOrderedSeeds20261005
