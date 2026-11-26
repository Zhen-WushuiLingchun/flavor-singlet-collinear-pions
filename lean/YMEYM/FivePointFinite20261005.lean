import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

/-! A literal finite five-point chart integral, not a definition by its BG target.
The domain word is 12345 and the integrand word is 24135.  Only the chart and
this one ordered pair are considered; the quotient/gauge fixing remains a
source dictionary. -/

namespace YMEYM.FivePointFinite20261005

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- The finite open PT denominator for Q=(2,4,1,3,5), with z5 at infinity. -/
def ptDen (u v : ℝ) : ℝ := (u * v - 1) * (1 - 0) * (0 - v)

theorem ptDen_eq (u v : ℝ) : ptDen u v = v * (1 - u * v) := by
  unfold ptDen
  ring

/-- The determinant of the differential of (u,v) ↦ (uv,v). -/
def chartJacobian (u v : ℝ) : ℝ := v * 1 - u * 0

theorem chartJacobian_eq (u v : ℝ) : chartJacobian u v = v := by
  simp [chartJacobian]

theorem chart_z2_partial_u (u v : ℝ) : HasDerivAt (fun x : ℝ => x*v) v u := by
  simpa using (hasDerivAt_id u).mul_const v

theorem chart_z2_partial_v (u v : ℝ) : HasDerivAt (fun y : ℝ => u*y) u v := by
  simpa using (hasDerivAt_id v).const_mul u

theorem chart_z3_partial_u (u v : ℝ) : HasDerivAt (fun _ : ℝ => v) 0 u :=
  hasDerivAt_const u v

theorem chart_z3_partial_v (v : ℝ) : HasDerivAt (fun y : ℝ => y) 1 v :=
  hasDerivAt_id v

theorem chart_interior (u v : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    0 < u*v ∧ u*v < v ∧ v < 1 :=
  ⟨mul_pos hu.1 hv.1, mul_lt_of_lt_one_left hv.1 hu.2, hv.2⟩

def kernel (u v : ℝ) : ℝ := 1 / (1 - u * v)

theorem chart_PT_Jacobian (u v : ℝ) (hv : v ≠ 0) :
    chartJacobian u v / ptDen u v = kernel u v := by
  rw [chartJacobian_eq, ptDen_eq]
  simp [kernel, div_mul_eq_div_mul_one_div, hv]

def J0 : ℝ := ∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..1, kernel u v

/-- An interval version of Mathlib's absolutely summable Bochner integral rule. -/
theorem interval_tsum (f : ℕ → ℝ → ℝ)
    (hi : ∀ n, IntervalIntegrable (f n) volume 0 1)
    (hs : Summable (fun n => ∫ x in (0:ℝ)..1, ‖f n x‖)) :
    (∫ x in (0:ℝ)..1, ∑' n, f n x) = ∑' n, ∫ x in (0:ℝ)..1, f n x := by
  simp only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hs ⊢
  exact (integral_tsum_of_summable_integral_norm (fun n => (hi n).1) hs).symm

theorem integral_monomial (n : ℕ) (c : ℝ) :
    (∫ u in (0:ℝ)..1, u ^ n * c) = c / (n + 1) := by
  rw [intervalIntegral.integral_mul_const, integral_pow]
  simp
  ring

theorem integral_norm_monomial (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∫ u in (0:ℝ)..1, ‖u ^ n * c‖) = c / (n + 1) := by
  rw [intervalIntegral.integral_congr_Ioo_of_le (show (0:ℝ) ≤ 1 by norm_num)
    (g := fun u => u ^ n * c)]
  · exact integral_monomial n c
  · intro u hu
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu.1.le _) hc)

theorem summable_inner (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    Summable (fun n : ℕ => v ^ n / (n + 1)) := by
  apply (summable_geometric_of_lt_one hv0 hv1).of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_self (pow_nonneg hv0 _) (by norm_num)

theorem inner_integral_eq_tsum (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
    (∫ u in (0:ℝ)..1, kernel u v) = ∑' n : ℕ, v ^ n / (n + 1) := by
  have hg : ∀ u ∈ Ioo (0:ℝ) 1, kernel u v = ∑' n : ℕ, u ^ n * v ^ n := by
    intro u hu
    have hnorm : ‖u * v‖ < 1 := by
      rw [Real.norm_of_nonneg (mul_nonneg hu.1.le hv.1.le)]
      exact (mul_lt_of_lt_one_right hu.1 hv.2).trans hu.2
    simpa [kernel, one_div, mul_pow] using
      (hasSum_geometric_of_norm_lt_one hnorm).tsum_eq.symm
  rw [intervalIntegral.integral_congr_Ioo_of_le (show (0:ℝ) ≤ 1 by norm_num) hg]
  rw [interval_tsum (fun n u => u ^ n * v ^ n)]
  · simp_rw [integral_monomial]
  · intro n
    exact (by fun_prop : Continuous (fun u : ℝ => u ^ n * v ^ n)).intervalIntegrable 0 1
  · simpa only [integral_norm_monomial _ _ (pow_nonneg hv.1.le _)] using
      summable_inner v hv.1.le hv.2

theorem summable_outer : Summable (fun n : ℕ => (1:ℝ) / (n + 1) ^ 2) := by
  have h : Summable (fun n : ℕ => (1:ℝ) / (n:ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

theorem J0_eq_tsum : J0 = ∑' n : ℕ, (1:ℝ) / (n + 1) ^ 2 := by
  unfold J0
  rw [intervalIntegral.integral_congr_Ioo_of_le (show (0:ℝ) ≤ 1 by norm_num)
    inner_integral_eq_tsum]
  rw [interval_tsum (fun n v => v ^ n / (n + 1))]
  · congr 1
    funext n
    simp_rw [div_eq_mul_inv]
    rw [integral_monomial]
    field_simp
  · intro n
    exact (by fun_prop : Continuous (fun v : ℝ => v ^ n / (n + 1))).intervalIntegrable 0 1
  · convert summable_outer using 1
    funext n
    simp_rw [div_eq_mul_inv]
    rw [integral_norm_monomial _ _ (by positivity)]
    field_simp

theorem J0_complex_eq_zeta : (J0 : ℂ) = riemannZeta 2 := by
  rw [J0_eq_tsum]
  change Complex.ofRealCLM (∑' n : ℕ, (1:ℝ) / (n + 1) ^ 2) = _
  rw [Complex.ofRealCLM.map_tsum summable_outer]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (s := (2:ℂ)) (by norm_num)]
  congr 1
  funext n
  simp

theorem J0_eq_pi : J0 = Real.pi ^ 2 / 6 := by
  have h := J0_complex_eq_zeta
  rw [riemannZeta_two] at h
  exact_mod_cast h

theorem J0_pos : 0 < J0 := by
  rw [J0_eq_pi]
  positivity

theorem inner_intervalIntegrable (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    IntervalIntegrable (fun u => kernel u v) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (show (0:ℝ) ≤ 1 by norm_num)
  apply continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
  intro u hu
  change 1 - u * v ≠ 0
  have h := mul_le_mul_of_nonneg_right hu.2 hv0
  linarith

theorem outer_intervalIntegrable :
    IntervalIntegrable (fun v => ∫ u in (0:ℝ)..1, kernel u v) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  exact J0_pos.ne'

abbrev unitMeasure : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

theorem integral_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ x, f x ∂unitMeasure) = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
    integral_Ioc_eq_integral_Ioo]

theorem integrable_unit_iff {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) : Integrable f unitMeasure ↔ IntervalIntegrable f volume 0 1 := by
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (show (0:ℝ) ≤ 1 by norm_num)).symm

theorem kernel_pos (u v : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    0 < kernel u v := by
  apply one_div_pos.mpr
  have h := (mul_lt_of_lt_one_right hu.1 hv.2).trans hu.2
  linarith

/-- Genuine absolute integrability on the open square, including its singular corner. -/
theorem kernel_integrable :
    Integrable (fun p : ℝ × ℝ => kernel p.1 p.2) (unitMeasure.prod unitMeasure) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => kernel p.1 p.2)
      (unitMeasure.prod unitMeasure) := by
    unfold kernel
    exact (measurable_const.div
      (measurable_const.sub (measurable_fst.mul measurable_snd))).aestronglyMeasurable
  apply (integrable_prod_iff' hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact (integrable_unit_iff _).mpr (inner_intervalIntegrable v hv.1.le hv.2)
  · apply ((integrable_unit_iff _).mpr outer_intervalIntegrable).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [integral_unit]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro u hu
    exact (Real.norm_of_nonneg (kernel_pos u v hu hv).le).symm

theorem square_integral :
    (∫ p : ℝ × ℝ, kernel p.1 p.2 ∂unitMeasure.prod unitMeasure) = J0 := by
  rw [integral_prod_symm _ kernel_integrable, integral_unit]
  congr 1
  funext v
  exact integral_unit _

end
end YMEYM.FivePointFinite20261005
