import YMEYM.WorldsheetGaugeChain20261005
import YMEYM.WorldsheetBCJEndpoint20261005
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Genuine distance-power integrability with endpoint exponents Re > 0.
The shifted derivative factor is integrable, not asserted continuous. -/

namespace YMEYM.WorldsheetGaugeIntegrability20261005

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology BigOperators
open YMEYM.WorldsheetKNCollision20261005 YMEYM.WorldsheetBCJKN20261005
open YMEYM.WorldsheetBCJEndpoint20261005

theorem distancePower_intervalIntegrable (z l r : ℝ) (b : ℂ) (hb : -1 < b.re) :
    IntervalIntegrable (fun y => distancePower (y-z) b) volume l r := by
  have hpos : ∀ c : ℝ, 0 < c → IntervalIntegrable (fun y => distancePower y b) volume 0 c := by
    intro c hc
    apply (intervalIntegral.intervalIntegrable_cpow' hb (a := 0) (b := c)).congr_uIoo
    rw [uIoo_of_le hc.le]
    intro y hy
    simp only [distancePower,abs_of_pos hy.1]
  have hfull : IntervalIntegrable (fun y => distancePower y b) volume (l-z) (r-z) :=
    intervalIntegrable_of_even (fun y => (distancePower_neg y b).symm) hpos
  simpa only [sub_add_cancel] using! hfull.comp_sub_right z

theorem actualKN_continuousOn_positive_endpoints {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (l r : ℝ)
    (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 0 < (a*w i).re) :
    ContinuousOn (actualKN z q w a) (Icc l r) := by
  have hs : ContinuousOn (softKN z w a) (Icc l r) := by
    unfold softKN
    apply continuousOn_finsetProd
    intro i _
    exact distanceFactor_continuousOn (z i) l r (a*w i) (hz i) (he i)
  exact hs.mul continuousOn_const

theorem softQuotientExtended_intervalIntegrable {m : ℕ} (z : Fin m → ℝ)
    (w : Fin m → ℂ) (a : ℂ) (l r : ℝ) (i : Fin m) (hab : l ≤ r)
    (hz : ∀ j, z j ≤ l ∨ r ≤ z j)
    (he : ∀ j, (z j=l ∨ z j=r) → 0 < (a*w j).re) :
    IntervalIntegrable (softQuotientExtended z w a l i) volume l r := by
  have hi : IntervalIntegrable (fun y => distancePower (y-z i) (a*w i-1)) volume l r := by
    by_cases hmark : z i=l ∨ z i=r
    · apply distancePower_intervalIntegrable
      have hh := he i hmark
      simp only [sub_re,one_re]
      linarith
    · have hc := distanceFactor_continuousOn (z i) l r (a*w i-1) (hz i)
        (fun h => (hmark h).elim)
      have hcu : ContinuousOn (fun y => distancePower (y-z i) (a*w i-1)) (uIcc l r) := by
        simpa only [uIcc_of_le hab] using hc
      exact hcu.intervalIntegrable
  have hp : ContinuousOn (fun y => ∏ j ∈ Finset.univ.erase i,
      distancePower (y-z j) (a*w j)) (uIcc l r) := by
    rw [uIcc_of_le hab]
    apply continuousOn_finsetProd
    intro j _
    exact distanceFactor_continuousOn (z j) l r (a*w j) (hz j) (he j)
  change IntervalIntegrable (fun y => sideSign l (z i)*distancePower (y-z i) (a*w i-1)*
    ∏ j ∈ Finset.univ.erase i, distancePower (y-z j) (a*w j)) volume l r
  simpa only [mul_assoc] using!
    (hi.mul_continuousOn hp).const_mul (sideSign l (z i))

def actualQuotient {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (i : Fin m) (y : ℝ) : ℂ :=
  actualKN z q w a y/((y:ℂ)-(z i:ℂ))

theorem actualQuotient_intervalIntegrable {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (l r : ℝ)
    (i : Fin m) (hab : l ≤ r) (hz : ∀ j, z j ≤ l ∨ r ≤ z j)
    (he : ∀ j, (z j=l ∨ z j=r) → 0 < (a*w j).re) :
    IntervalIntegrable (actualQuotient z q w a i) volume l r := by
  apply ((softQuotientExtended_intervalIntegrable z w a l r i hab hz he).mul_const
    (externalKN z q a)).congr_uIoo
  rw [uIoo_of_le hab]
  intro y hy
  change softQuotientExtended z w a l i y*externalKN z q a = actualQuotient z q w a i y
  rw [softQuotientExtended_eq z w a l r i y hy hz]
  unfold actualQuotient actualKN
  ring

theorem actualKN_rowReciprocal_intervalIntegrable {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (l r : ℝ)
    (hab : l ≤ r) (hz : ∀ j, z j ≤ l ∨ r ≤ z j)
    (he : ∀ j, (z j=l ∨ z j=r) → 0 < (a*w j).re) :
    IntervalIntegrable (fun y => actualKN z q w a y*rowReciprocal z w y) volume l r := by
  unfold rowReciprocal
  simp_rw [Finset.mul_sum]
  have hEach : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IntervalIntegrable (fun y => actualKN z q w a y*(w i/((y:ℂ)-(z i:ℂ)))) volume l r := by
    intro i _
    simpa only [actualQuotient,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using!
      (actualQuotient_intervalIntegrable z q w a l r i hab hz he).mul_const (w i)
  convert IntervalIntegrable.sum Finset.univ hEach using 1
  funext y
  simp only [Finset.sum_apply]

theorem actualKN_zero_at_positive_mark {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (y : ℝ)
    (i : Fin m) (hi : z i=y) (he : 0 < (a*w i).re) : actualKN z q w a y = 0 := by
  have hn : a*w i ≠ 0 := by intro h; rw [h] at he; norm_num at he
  have hf : distancePower (y-z i) (a*w i) = 0 := by simp [hi,distancePower,zero_cpow hn]
  have hp := Finset.mul_prod_erase Finset.univ
    (fun j => distancePower (y-z j) (a*w j)) (Finset.mem_univ i)
  rw [hf,zero_mul] at hp
  unfold actualKN softKN
  rw [← hp,zero_mul]

theorem scalar_nonzero_of_positive_endpoint {m : ℕ} (w : Fin m → ℂ) (a : ℂ)
    (i : Fin m) (he : 0 < (a*w i).re) : a ≠ 0 := by
  intro h
  rw [h,zero_mul,zero_re] at he
  exact lt_irrefl _ he

theorem noncollision_on_ordered_slice {m : ℕ} (z : Fin m → ℝ) (l r y : ℝ)
    (hz : ∀ i, z i ≤ l ∨ r ≤ z i) (hy : y ∈ Ioo l r) : ∀ i, y-z i ≠ 0 := by
  intro i h
  rcases hz i with hi | hi <;> linarith [hy.1,hy.2]

end
end YMEYM.WorldsheetGaugeIntegrability20261005
