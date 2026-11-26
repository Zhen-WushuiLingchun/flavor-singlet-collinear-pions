import YMEYM.FivePointFiniteBG20261005
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The actual complex powered chart density.  The zero-parameter theorem is
an integral theorem, not yet a complex-neighborhood Taylor theorem. -/

namespace YMEYM.FivePointFiniteParameters20261005

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Complex
open scoped Topology
open YMEYM.FivePointFinite20261005 YMEYM.FivePointFiniteBG20261005
noncomputable section

def s123 (q : ℕ → ℕ → ℂ) : ℂ := q 1 2 + q 1 3 + q 2 3

/-- Literal positive-measure PT/Jacobian density after the positive-chart KN products. -/
def density (q : ℕ → ℕ → ℂ) (a : ℂ) (u v : ℝ) : ℂ :=
  (u:ℂ)^(a*q 1 2) * (v:ℂ)^(a*s123 q) *
  (1-u:ℝ)^(a*q 2 3) * (1-v:ℝ)^(a*q 3 4) *
  (1-u*v:ℝ)^(a*q 2 4-1)

def J (q : ℕ → ℕ → ℂ) (a : ℂ) : ℂ :=
  ∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..1, density q a u v

def positiveChartPeriod (q : ℕ → ℕ → ℂ) (a : ℂ) : ℂ := a^2 * J q a

/-- The finite distance products before collecting powers in the chart.
The fixed pair 14 has distance one; infinity factors use the source gauge dictionary. -/
def chartKN (q : ℕ → ℕ → ℂ) (a : ℂ) (u v : ℝ) : ℂ :=
  (u*v:ℝ)^(a*q 1 2) * (v:ℂ)^(a*q 1 3) *
  (v*(1-u):ℝ)^(a*q 2 3) * (1-u*v:ℝ)^(a*q 2 4) * (1-v:ℝ)^(a*q 3 4)

theorem chartKN_PT_eq_density (q : ℕ → ℕ → ℂ) (a : ℂ) (u v : ℝ)
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    (chartJacobian u v / ptDen u v : ℝ) * chartKN q a u v = density q a u v := by
  have hvC : (v:ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.1.ne'
  have hdC : ((1-u*v:ℝ):ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (one_div_pos.mp (kernel_pos u v hu hv)).ne'
  have hu1 : 0 ≤ 1-u := by linarith [hu.2]
  rw [chart_PT_Jacobian u v hv.1.ne']
  unfold chartKN density kernel s123
  simp only [ofReal_mul]
  rw [mul_cpow_ofReal_nonneg hu.1.le hv.1.le,
    mul_cpow_ofReal_nonneg hv.1.le hu1,
    show a*(q 1 2+q 1 3+q 2 3) = a*q 1 2+a*q 1 3+a*q 2 3 by ring,
    cpow_add _ _ hvC, cpow_add _ _ hvC, cpow_sub _ _ hdC, cpow_one]
  push_cast
  ring

theorem density_zero (q : ℕ → ℕ → ℂ) (u v : ℝ)
    (_hu : u ∈ Ioo (0:ℝ) 1) (_hv : v ∈ Ioo (0:ℝ) 1) :
    density q 0 u v = (kernel u v : ℂ) := by
  simp only [density, zero_mul, cpow_zero, one_mul, zero_sub]
  rw [cpow_neg _ 1, cpow_one]
  simp [kernel]

theorem J_zero (q : ℕ → ℕ → ℂ) : J q 0 = riemannZeta 2 := by
  unfold J
  have hi : (∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..1, density q 0 u v) =
      (J0 : ℂ) := by
    unfold J0
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro v hv
    dsimp only
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro u hu
    exact density_zero q u v hu hv
  exact hi.trans J0_complex_eq_zeta

theorem J_zero_BG_residual (q : ℕ → ℕ → ℂ) :
    J q 0 - riemannZeta 2 * (DiskPeriodBG.numer q [1,2,3,4] [2,4,1,3]).2 =
      2 * riemannZeta 2 := by
  rw [J_zero, numer_2413]
  ring

theorem positiveChartPeriod_zero (q : ℕ → ℕ → ℂ) : positiveChartPeriod q 0 = 0 := by
  simp [positiveChartPeriod]

/-- The manuscript's full rescaling identity, before any coefficient extraction. -/
theorem positiveChartPeriod_normalization (q : ℕ → ℕ → ℂ) (a : ℂ) :
    (1/4:ℂ) * positiveChartPeriod (fun i j => q i j / 2) (2*a) = positiveChartPeriod q a := by
  have hJ : J (fun i j => q i j / 2) (2*a) = J q a := by
    unfold J
    congr 1
    funext v
    congr 1
    funext u
    unfold density s123
    have hpair : ∀ z : ℂ, 2*a*(z/2) = a*z := by intro z; ring
    have hsum : 2*a*(q 1 2/2 + q 1 3/2 + q 2 3/2) =
        a*(q 1 2 + q 1 3 + q 2 3) := by ring
    rw [hsum]
    simp only [hpair]
  rw [positiveChartPeriod, positiveChartPeriod, hJ]
  ring

/-- The constant KN table gives an actual entire polynomial, without any
inference from integrability at only one parameter value. -/
theorem density_zero_table (a : ℂ) (u v : ℝ) :
    density (fun _ _ => 0) a u v = (kernel u v : ℂ) := by
  simp [density, s123, kernel, cpow_neg_one]

theorem positiveChartPeriod_zero_table (a : ℂ) :
    positiveChartPeriod (fun _ _ => 0) a = a^2 * riemannZeta 2 := by
  have hJ : J (fun _ _ => 0) a = J (fun _ _ => 0) 0 := by
    unfold J
    simp_rw [density_zero_table]
  rw [positiveChartPeriod, hJ, J_zero]

theorem zero_table_hasDerivAt (a : ℂ) :
    HasDerivAt (positiveChartPeriod (fun _ _ => 0)) (2*a*riemannZeta 2) a := by
  rw [show positiveChartPeriod (fun _ _ => 0) = fun a => a^2 * riemannZeta 2 from
    funext positiveChartPeriod_zero_table]
  convert ((hasDerivAt_id a).pow 2).mul_const (riemannZeta 2) using 1 <;> simp

theorem zero_table_second_coefficient :
    deriv (deriv (positiveChartPeriod (fun _ _ => 0))) 0 / 2 = riemannZeta 2 := by
  have hd : deriv (positiveChartPeriod (fun _ _ => 0)) = fun a => 2*a*riemannZeta 2 := by
    funext a
    exact (zero_table_hasDerivAt a).deriv
  rw [hd]
  have hh : HasDerivAt (fun a : ℂ => 2*a*riemannZeta 2) (2*riemannZeta 2) 0 := by
    convert ((hasDerivAt_id (0:ℂ)).const_mul 2).mul_const (riemannZeta 2) using 1 <;> simp
  rw [hh.deriv]
  ring

theorem zero_table_second_coefficient_BG_residual :
    deriv (deriv (positiveChartPeriod (fun _ _ => 0))) 0 / 2 -
      riemannZeta 2 * (DiskPeriodBG.numer (fun _ _ => (0:ℂ)) [1,2,3,4] [2,4,1,3]).2 =
        2*riemannZeta 2 := by
  rw [zero_table_second_coefficient, numer_2413]
  ring

/-- A genuine complex parameter cone on which the unchanged powered density
is dominated by the integrable zero-parameter kernel. -/
def NonnegativeExponents (q : ℕ → ℕ → ℂ) (a : ℂ) : Prop :=
  0 ≤ (a*q 1 2).re ∧ 0 ≤ (a*s123 q).re ∧ 0 ≤ (a*q 2 3).re ∧
  0 ≤ (a*q 3 4).re ∧ 0 ≤ (a*q 2 4).re

theorem nonnegative_zero (q : ℕ → ℕ → ℂ) : NonnegativeExponents q 0 := by
  simp [NonnegativeExponents]

theorem norm_cpow_le_one (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1)
    (e : ℂ) (he : 0 ≤ e.re) : ‖(x:ℂ)^e‖ ≤ 1 := by
  rw [norm_cpow_eq_rpow_re_of_pos hx0]
  exact Real.rpow_le_one hx0.le hx1 he

theorem density_norm_bound (q : ℕ → ℕ → ℂ) (a : ℂ) (ha : NonnegativeExponents q a)
    (u v : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    ‖density q a u v‖ ≤ kernel u v := by
  have hd : 0 < 1-u*v := one_div_pos.mp (kernel_pos u v hu hv)
  have hu1 : 0 < 1-u := by linarith [hu.2]
  have hv1 : 0 < 1-v := by linarith [hv.2]
  have hdC : ((1-u*v:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  have h1 := norm_cpow_le_one u hu.1 hu.2.le _ ha.1
  have h2 := norm_cpow_le_one v hv.1 hv.2.le _ ha.2.1
  have h3 := norm_cpow_le_one (1-u) hu1 (by linarith [hu.1]) _ ha.2.2.1
  have h4 := norm_cpow_le_one (1-v) hv1 (by linarith [hv.1]) _ ha.2.2.2.1
  have h5 := norm_cpow_le_one (1-u*v) hd (by nlinarith [hu.1,hv.1]) _ ha.2.2.2.2
  have hp : ‖(u:ℂ)^(a*q 1 2) * (v:ℂ)^(a*s123 q) *
      (1-u:ℝ)^(a*q 2 3) * (1-v:ℝ)^(a*q 3 4) * (1-u*v:ℝ)^(a*q 2 4)‖ ≤ 1 := by
    simp only [norm_mul]
    have hm {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x*y ≤ 1 :=
      (mul_le_mul_of_nonneg_right hx hy0).trans (by simpa using hy)
    exact hm (hm (hm (hm h1 (norm_nonneg _) h2) (norm_nonneg _) h3)
      (norm_nonneg _) h4) (norm_nonneg _) h5
  unfold density
  rw [cpow_sub _ _ hdC, cpow_one, ← mul_div_assoc, norm_div]
  rw [norm_real, Real.norm_of_nonneg hd.le]
  exact div_le_div_of_nonneg_right hp hd.le

theorem ae_square : ∀ᵐ p : ℝ × ℝ ∂unitMeasure.prod unitMeasure,
    p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

theorem density_space_continuousAt (q : ℕ → ℕ → ℂ) (a : ℂ) (p : ℝ × ℝ)
    (hp : p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ => density q a p.1 p.2) p := by
  have hc (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hpos : 0 < f p) (e : ℂ) :
      ContinuousAt (fun p => (f p : ℂ)^e) p :=
    (continuousAt_ofReal_cpow_const (f p) e (Or.inr hpos.ne')).comp hf.continuousAt
  have h1 := hc Prod.fst continuous_fst hp.1.1 (a*q 1 2)
  have h2 := hc Prod.snd continuous_snd hp.2.1 (a*s123 q)
  have h3 := hc (fun p => 1-p.1) (by fun_prop) (by linarith [hp.1.2]) (a*q 2 3)
  have h4 := hc (fun p => 1-p.2) (by fun_prop) (by linarith [hp.2.2]) (a*q 3 4)
  have h5 := hc (fun p => 1-p.1*p.2) (by fun_prop)
    (one_div_pos.mp (kernel_pos _ _ hp.1 hp.2)) (a*q 2 4-1)
  exact (((h1.mul h2).mul h3).mul h4).mul h5

theorem density_measurable (q : ℕ → ℕ → ℂ) (a : ℂ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => density q a p.1 p.2)
      (unitMeasure.prod unitMeasure) := by
  rw [Measure.prod_restrict]
  apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioo.prod measurableSet_Ioo)
  intro p hp
  exact (density_space_continuousAt q a p hp).continuousWithinAt

theorem density_integrable (q : ℕ → ℕ → ℂ) (a : ℂ) (ha : NonnegativeExponents q a) :
    Integrable (fun p : ℝ × ℝ => density q a p.1 p.2) (unitMeasure.prod unitMeasure) := by
  apply kernel_integrable.mono' (density_measurable q a)
  exact ae_square.mono (fun p hp => density_norm_bound q a ha p.1 p.2 hp.1 hp.2)

theorem J_eq_square (q : ℕ → ℕ → ℂ) (a : ℂ) (ha : NonnegativeExponents q a) :
    J q a = ∫ p : ℝ × ℝ, density q a p.1 p.2 ∂unitMeasure.prod unitMeasure := by
  rw [integral_prod_symm _ (density_integrable q a ha), integral_unit]
  unfold J
  congr 1
  funext v
  exact (integral_unit _).symm

theorem density_parameter_continuousAt (q : ℕ → ℕ → ℂ) (u v : ℝ)
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun a : ℂ => density q a u v) 0 := by
  have hc (x : ℝ) (hx : 0 < x) (f : ℂ → ℂ) (hf : Continuous f) :
      ContinuousAt (fun a => (x:ℂ)^(f a)) 0 :=
    (continuousAt_const_cpow (ofReal_ne_zero.mpr hx.ne')).comp hf.continuousAt
  have h1 := hc u hu.1 (fun a => a*q 1 2) (by fun_prop)
  have h2 := hc v hv.1 (fun a => a*s123 q) (by fun_prop)
  have h3 := hc (1-u) (by linarith [hu.2]) (fun a => a*q 2 3) (by fun_prop)
  have h4 := hc (1-v) (by linarith [hv.2]) (fun a => a*q 3 4) (by fun_prop)
  have h5 := hc (1-u*v) (one_div_pos.mp (kernel_pos _ _ hu hv))
    (fun a => a*q 2 4-1) (by fun_prop)
  exact (((h1.mul h2).mul h3).mul h4).mul h5

/-- Dominated convergence within the explicitly stated cone.  This is not
analyticity in a complex neighborhood; this filter can be trivial for some q. -/
theorem J_tendsto_zero_within (q : ℕ → ℕ → ℂ) :
    Tendsto (J q) (𝓝[{a | NonnegativeExponents q a}] 0) (𝓝 (riemannZeta 2)) := by
  have hae : ∀ᶠ a in 𝓝[{a | NonnegativeExponents q a}] 0,
      NonnegativeExponents q a := self_mem_nhdsWithin
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => kernel p.1 p.2)
    (Eventually.of_forall (fun a => density_measurable q a))
    (hae.mono (fun a ha => ae_square.mono
      (fun p hp => density_norm_bound q a ha p.1 p.2 hp.1 hp.2)))
    kernel_integrable (ae_square.mono (fun p hp =>
      (density_parameter_continuousAt q p.1 p.2 hp.1 hp.2).tendsto.mono_left nhdsWithin_le_nhds))
  have he : (fun a => ∫ p : ℝ × ℝ, density q a p.1 p.2 ∂unitMeasure.prod unitMeasure)
      =ᶠ[𝓝[{a | NonnegativeExponents q a}] 0] J q :=
    hae.mono (fun a ha => (J_eq_square q a ha).symm)
  rw [← J_eq_square q 0 (nonnegative_zero q), J_zero] at ht
  exact ht.congr' he

/-- The actual α² coefficient as a quotient limit on this convergent cone. -/
theorem positiveChartPeriod_quadratic_limit (q : ℕ → ℕ → ℂ) :
    Tendsto (fun a => positiveChartPeriod q a / a^2)
      (𝓝[{a | NonnegativeExponents q a ∧ a ≠ 0}] 0) (𝓝 (riemannZeta 2)) := by
  have ht := (J_tendsto_zero_within q).mono_left
    (nhdsWithin_mono (0:ℂ) (show {a | NonnegativeExponents q a ∧ a ≠ 0} ⊆
      {a | NonnegativeExponents q a} from fun _ h => h.1))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [positiveChartPeriod, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.2)]

/-- DEFINED CONVENTION: an overall phase chosen explicitly.  Its identification
with the canonical source orientation remains an obligation. -/
def phaseAdjustedPeriod (q : ℕ → ℕ → ℂ) (a : ℂ) : ℂ := -positiveChartPeriod q a

theorem phaseAdjustedPeriod_quadratic_limit (q : ℕ → ℕ → ℂ) :
    Tendsto (fun a => phaseAdjustedPeriod q a / a^2)
      (𝓝[{a | NonnegativeExponents q a ∧ a ≠ 0}] 0)
      (𝓝 (riemannZeta 2 * (DiskPeriodBG.numer q [1,2,3,4] [2,4,1,3]).2)) := by
  simpa [phaseAdjustedPeriod, numer_2413, neg_div] using
    (positiveChartPeriod_quadratic_limit q).neg

theorem all_ones_nonnegative (r : ℝ) (hr : 0 ≤ r) :
    NonnegativeExponents (fun _ _ => 1) (r:ℂ) := by
  norm_num [NonnegativeExponents, s123, Complex.mul_re, hr]

/-- An actual nontrivial positive-real approach, independent of possible empty
cones for other complex kinematics. -/
theorem all_ones_positive_real_limit :
    Tendsto (fun r : ℝ => positiveChartPeriod (fun _ _ => 1) (r:ℂ) / (r:ℂ)^2)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (riemannZeta 2)) := by
  apply (positiveChartPeriod_quadratic_limit (fun _ _ => 1)).comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have hr : ∀ᶠ r in 𝓝[Ioi (0:ℝ)] 0, 0 < r := self_mem_nhdsWithin
    exact hr.mono (fun r hr => ⟨all_ones_nonnegative r hr.le, ofReal_ne_zero.mpr hr.ne'⟩)

theorem all_ones_positive_sequence_limit :
    Tendsto (fun n : ℕ =>
      positiveChartPeriod (fun _ _ => 1) (((1:ℝ)/(n+1):ℝ):ℂ) /
        ((((1:ℝ)/(n+1):ℝ):ℂ)^2)) atTop (𝓝 (riemannZeta 2)) := by
  apply all_ones_positive_real_limit.comp
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall (fun n => by
      change 0 < (1:ℝ)/(n+1)
      positivity)⟩

theorem phaseAdjustedPeriod_zero_table_coefficient :
    deriv (deriv (phaseAdjustedPeriod (fun _ _ => 0))) 0 / 2 =
      riemannZeta 2 * (DiskPeriodBG.numer (fun _ _ => (0:ℂ)) [1,2,3,4] [2,4,1,3]).2 := by
  have hf : phaseAdjustedPeriod (fun _ _ => 0) =
      fun a => -(a^2 * riemannZeta 2) := by
    funext a
    rw [phaseAdjustedPeriod, positiveChartPeriod_zero_table]
  rw [hf, numer_2413]
  have hd : deriv (fun a : ℂ => -(a^2 * riemannZeta 2)) =
      fun a => -(2*a*riemannZeta 2) := by
    funext a
    convert (((hasDerivAt_id a).pow 2).mul_const (riemannZeta 2)).neg.deriv using 1 <;> simp
  rw [hd]
  have hh : HasDerivAt (fun a : ℂ => -(2*a*riemannZeta 2)) (-2*riemannZeta 2) 0 := by
    convert (((hasDerivAt_id (0:ℂ)).const_mul 2).mul_const (riemannZeta 2)).neg using 1
    · rfl
    · simp
  rw [hh.deriv]
  ring

end
end YMEYM.FivePointFiniteParameters20261005
