import YMEYM.FivePointFiniteParameters20261005
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! A full complex neighborhood for the unchanged literal five-point chart
density.  Bounds below are proved from its powers, not assumed interfaces. -/

namespace YMEYM.FivePointGermBound20261005

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open MeasureTheory Set Filter Complex
open scoped Topology
open YMEYM.FivePointFinite20261005 YMEYM.FivePointFiniteParameters20261005
noncomputable section

def Good (q : ℕ → ℕ → ℂ) : Set ℂ := {a |
  -(1/8:ℝ) < (a*q 1 2).re ∧ -(1/8:ℝ) < (a*s123 q).re ∧
  -(1/8:ℝ) < (a*q 2 3).re ∧ -(1/8:ℝ) < (a*q 3 4).re ∧ -(1/8:ℝ) < (a*q 2 4).re}

theorem good_isOpen (q : ℕ → ℕ → ℂ) : IsOpen (Good q) := by
  have h (c : ℂ) : IsOpen {a : ℂ | -(1/8:ℝ) < (a*c).re} :=
    isOpen_lt continuous_const (show Continuous (fun a : ℂ => (a*c).re) by fun_prop)
  exact (h (q 1 2)).inter ((h (s123 q)).inter ((h (q 2 3)).inter
    ((h (q 3 4)).inter (h (q 2 4)))))

theorem zero_mem_good (q : ℕ → ℕ → ℂ) : (0:ℂ) ∈ Good q := by
  norm_num [Good]

theorem good_mem_nhds (q : ℕ → ℕ → ℂ) : Good q ∈ 𝓝 (0:ℂ) :=
  (good_isOpen q).mem_nhds (zero_mem_good q)

def betaWeight (x : ℝ) : ℝ := x^(-(1/8:ℝ)) * (1-x)^(-(11/16:ℝ))
def betaBound (p : ℝ × ℝ) : ℝ := betaWeight p.1 * betaWeight p.2

/-- Corner control by the product of endpoint distances, without an assumed
analytic or integrability bound. -/
theorem corner_rpow_bound (u v : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    (1-u*v)^(-(9/8:ℝ)) ≤ (1-u)^(-(9/16:ℝ)) * (1-v)^(-(9/16:ℝ)) := by
  have hd : 0 < 1-u*v := one_div_pos.mp (kernel_pos _ _ hu hv)
  have hU : 0 < 1-u := by linarith [hu.2]
  have hV : 0 < 1-v := by linarith [hv.2]
  have hu0 := hu.1
  have hv0 := hv.1
  have hdu : 1-u ≤ 1-u*v := by nlinarith [mul_pos hu.1 hV]
  have hdv : 1-v ≤ 1-u*v := by nlinarith [mul_pos hv.1 hU]
  have hsq : (1-u)*(1-v) ≤ (1-u*v)^2 := by
    simpa [pow_two] using mul_le_mul hdu hdv hV.le hd.le
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos hU hV) hsq
    (show -(9/16:ℝ) ≤ 0 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, Real.mul_rpow hU.le hV.le] at h
  norm_num at h
  exact h

theorem density_bound (q : ℕ → ℕ → ℂ) (a : ℂ) (ha : a ∈ Good q) (u v : ℝ)
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    ‖density q a u v‖ ≤ betaBound (u,v) := by
  have hd : 0 < 1-u*v := one_div_pos.mp (kernel_pos _ _ hu hv)
  have hU : 0 < 1-u := by linarith [hu.2]
  have hV : 0 < 1-v := by linarith [hv.2]
  have hu0 := hu.1
  have hv0 := hv.1
  have h1 := Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le ha.1.le
  have h2 := Real.rpow_le_rpow_of_exponent_ge hv.1 hv.2.le ha.2.1.le
  have h3 := Real.rpow_le_rpow_of_exponent_ge hU (by linarith [hu.1]) ha.2.2.1.le
  have h4 := Real.rpow_le_rpow_of_exponent_ge hV (by linarith [hv.1]) ha.2.2.2.1.le
  have h5 : (1-u*v)^((a*q 2 4-1).re) ≤ (1-u*v)^(-(9/8:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge hd (by nlinarith [hu.1,hv.1])
    simp only [sub_re, one_re]
    linarith [ha.2.2.2.2]
  have hn : ‖density q a u v‖ =
      u^((a*q 1 2).re)*v^((a*s123 q).re)*(1-u)^((a*q 2 3).re)*
        (1-v)^((a*q 3 4).re)*(1-u*v)^((a*q 2 4-1).re) := by
    unfold density
    simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos hu.1,
      norm_cpow_eq_rpow_re_of_pos hv.1, norm_cpow_eq_rpow_re_of_pos hU,
      norm_cpow_eq_rpow_re_of_pos hV, norm_cpow_eq_rpow_re_of_pos hd]
  rw [hn]
  calc
    _ ≤ u^(-(1/8:ℝ))*v^(-(1/8:ℝ))*(1-u)^(-(1/8:ℝ))*
        (1-v)^(-(1/8:ℝ))*(1-u*v)^(-(9/8:ℝ)) := by
      gcongr
    _ ≤ u^(-(1/8:ℝ))*v^(-(1/8:ℝ))*(1-u)^(-(1/8:ℝ))*
        (1-v)^(-(1/8:ℝ))*((1-u)^(-(9/16:ℝ))*(1-v)^(-(9/16:ℝ))) := by
      exact mul_le_mul_of_nonneg_left (corner_rpow_bound u v hu hv) (by positivity)
    _ = betaBound (u,v) := by
      have hU' : (1-u)^(-(11/16:ℝ)) =
          (1-u)^(-(1/8:ℝ))*(1-u)^(-(9/16:ℝ)) := by
        convert Real.rpow_add hU (-(1/8:ℝ)) (-(9/16:ℝ)) using 1
        norm_num
      have hV' : (1-v)^(-(11/16:ℝ)) =
          (1-v)^(-(1/8:ℝ))*(1-v)^(-(9/16:ℝ)) := by
        convert Real.rpow_add hV (-(1/8:ℝ)) (-(9/16:ℝ)) using 1
        norm_num
      unfold betaBound betaWeight
      rw [hU', hV']
      ring

theorem betaWeight_integrable : Integrable betaWeight unitMeasure := by
  have hB : IntervalIntegrable (fun x : ℝ =>
      (x:ℂ)^(-(1/8:ℂ))*((1-x:ℝ):ℂ)^(-(11/16:ℂ))) volume 0 1 := by
    convert betaIntegral_convergent (u := (7/8:ℂ)) (v := (5/16:ℂ))
      (by norm_num) (by norm_num) using 1
    norm_num
  apply (integrable_unit_iff _).mpr
  apply hB.norm.congr_uIoo
  rw [uIoo_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  intro x hx
  have hx1 : 0 < 1-x := by linarith [hx.2]
  simp only [betaWeight, norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1,
    norm_cpow_eq_rpow_re_of_pos hx1]
  norm_num

theorem betaBound_integrable : Integrable betaBound (unitMeasure.prod unitMeasure) :=
  betaWeight_integrable.mul_prod betaWeight_integrable

theorem full_density_integrable (q : ℕ → ℕ → ℂ) (a : ℂ) (ha : a ∈ Good q) :
    Integrable (fun p : ℝ × ℝ => density q a p.1 p.2) (unitMeasure.prod unitMeasure) := by
  apply betaBound_integrable.mono' (density_measurable q a)
  exact ae_square.mono (fun p hp => density_bound q a ha p.1 p.2 hp.1 hp.2)

theorem full_J_eq_square (q : ℕ → ℕ → ℂ) (a : ℂ) (ha : a ∈ Good q) :
    J q a = ∫ p : ℝ × ℝ, density q a p.1 p.2 ∂unitMeasure.prod unitMeasure := by
  rw [integral_prod_symm _ (full_density_integrable q a ha), integral_unit]
  unfold J
  congr 1
  funext v
  exact (integral_unit _).symm

theorem J_continuousAt_zero (q : ℕ → ℕ → ℂ) : ContinuousAt (J q) 0 := by
  have hae : ∀ᶠ a in 𝓝 (0:ℂ), a ∈ Good q := good_mem_nhds q
  have ht := tendsto_integral_filter_of_dominated_convergence betaBound
    (Eventually.of_forall (fun a => density_measurable q a))
    (hae.mono (fun a ha => ae_square.mono
      (fun p hp => density_bound q a ha p.1 p.2 hp.1 hp.2)))
    betaBound_integrable (ae_square.mono (fun p hp =>
      (density_parameter_continuousAt q p.1 p.2 hp.1 hp.2).tendsto))
  have he : (fun a => ∫ p : ℝ × ℝ, density q a p.1 p.2 ∂unitMeasure.prod unitMeasure)
      =ᶠ[𝓝 (0:ℂ)] J q :=
    hae.mono (fun a ha => (full_J_eq_square q a ha).symm)
  rw [← full_J_eq_square q 0 (zero_mem_good q)] at ht
  exact ht.congr' he

theorem positiveChartPeriod_full_quadratic_limit (q : ℕ → ℕ → ℂ) :
    Tendsto (fun a => positiveChartPeriod q a / a^2) (𝓝[≠] (0:ℂ)) (𝓝 (riemannZeta 2)) := by
  have ht : Tendsto (J q) (𝓝[≠] (0:ℂ)) (𝓝 (J q 0)) :=
    (J_continuousAt_zero q).tendsto.mono_left nhdsWithin_le_nhds
  rw [J_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [positiveChartPeriod, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha)]

end
end YMEYM.FivePointGermBound20261005
