import YMEYM.WorldsheetBCJKN20261005
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual finite noncollision ordered slices: integrability and FTC boundary
terms are derived, not supplied as an integrated-BCJ interface. -/

namespace YMEYM.WorldsheetBCJSlice20261005

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology BigOperators
open YMEYM.WorldsheetPTBoundary20261005 YMEYM.WorldsheetBCJPT20261005
open YMEYM.WorldsheetBCJKN20261005

def sliceIntegrand {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first last : Fin m) (M : List (Fin m)) (y : ℝ) : ℂ :=
  actualKN z q w a y * insertionSum (fun i => (z i:ℂ)) w (y:ℂ) first M last

def slicePrimitive {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first last : Fin m) (M : List (Fin m)) (y : ℝ) : ℂ :=
  literalPT ((hardWord first M last).map (fun i => (z i:ℂ))) * actualKN z q w a y

theorem sliceIntegrand_eq {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first last : Fin m) (M : List (Fin m)) (y : ℝ)
    (hperm : (hardWord first M last).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : cyclicDen ((hardWord first M last).map (fun i => (z i:ℂ))) ≠ 0)
    (hy : ∀ i, y-z i ≠ 0) (hrow : (∑ i, w i) = 0) :
    sliceIntegrand z q w a first last M y =
      -literalPT ((hardWord first M last).map (fun i => (z i:ℂ))) *
        actualKN z q w a y * rowReciprocal z w y := by
  have hw : ((hardWord first M last).map w).sum = 0 := by
    rw [hardWord_sum_eq_fin_sum first last M hperm]
    exact hrow
  have hx : ∀ i ∈ hardWord first M last, (y:ℂ)-(z i:ℂ) ≠ 0 := by
    intro i _
    simpa only [← ofReal_sub] using ofReal_ne_zero.mpr (hy i)
  unfold sliceIntegrand
  rw [insertionSum_eq_negative_logDerivative _ _ _ _ _ _ hbase hx hw,
    hardWord_sum_eq_fin_sum first last M hperm]
  unfold rowReciprocal
  ring

theorem rowReciprocal_continuousAt {m : ℕ} (z : Fin m → ℝ) (w : Fin m → ℂ)
    (y : ℝ) (hy : ∀ i, y-z i ≠ 0) : ContinuousAt (rowReciprocal z w) y := by
  unfold rowReciprocal
  apply tendsto_finsetSum
  intro i _
  have hc : (y:ℂ)-(z i:ℂ) ≠ 0 := by
    simpa only [← ofReal_sub] using ofReal_ne_zero.mpr (hy i)
  exact continuousAt_const.div (by fun_prop) hc

theorem sliceIntegrand_continuousOn {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first last : Fin m) (M : List (Fin m)) (l r : ℝ)
    (hperm : (hardWord first M last).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : cyclicDen ((hardWord first M last).map (fun i => (z i:ℂ))) ≠ 0)
    (haway : ∀ y ∈ uIcc l r, ∀ i, y-z i ≠ 0) (hrow : (∑ i, w i) = 0) :
    ContinuousOn (sliceIntegrand z q w a first last M) (uIcc l r) := by
  have hc : ContinuousOn (fun y =>
      -literalPT ((hardWord first M last).map (fun i => (z i:ℂ))) *
        actualKN z q w a y * rowReciprocal z w y) (uIcc l r) := by
    intro y hy
    exact ((continuousAt_const.mul (actualKN_hasDerivAt z q w a y (haway y hy)).continuousAt).mul
      (rowReciprocal_continuousAt z w y (haway y hy))).continuousWithinAt
  exact hc.congr (fun y hy => sliceIntegrand_eq z q w a first last M y hperm hbase (haway y hy) hrow)

theorem sliceIntegrand_intervalIntegrable {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first last : Fin m) (M : List (Fin m)) (l r : ℝ)
    (hperm : (hardWord first M last).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : cyclicDen ((hardWord first M last).map (fun i => (z i:ℂ))) ≠ 0)
    (haway : ∀ y ∈ uIcc l r, ∀ i, y-z i ≠ 0) (hrow : (∑ i, w i) = 0) :
    IntervalIntegrable (sliceIntegrand z q w a first last M) volume l r :=
  (sliceIntegrand_continuousOn z q w a first last M l r hperm hbase haway hrow).intervalIntegrable

theorem slicePrimitive_hasDerivAt {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first last : Fin m) (M : List (Fin m)) (y : ℝ)
    (hperm : (hardWord first M last).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : cyclicDen ((hardWord first M last).map (fun i => (z i:ℂ))) ≠ 0)
    (hy : ∀ i, y-z i ≠ 0) (hrow : (∑ i, w i) = 0) :
    HasDerivAt (slicePrimitive z q w a first last M)
      (-a*sliceIntegrand z q w a first last M y) y := by
  change HasDerivAt (fun u => literalPT ((hardWord first M last).map (fun i => (z i:ℂ))) *
    actualKN z q w a u) _ y
  rw [sliceIntegrand_eq z q w a first last M y hperm hbase hy hrow]
  convert (actualKN_hasDerivAt z q w a y hy).const_mul
    (literalPT ((hardWord first M last).map (fun i => (z i:ℂ)))) using 1
  ring

/-- Derived finite-truncation IBP, retaining its actual endpoint terms. -/
theorem finite_truncation_BCJ {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first last : Fin m) (M : List (Fin m)) (l r : ℝ)
    (hperm : (hardWord first M last).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : cyclicDen ((hardWord first M last).map (fun i => (z i:ℂ))) ≠ 0)
    (haway : ∀ y ∈ uIcc l r, ∀ i, y-z i ≠ 0) (hrow : (∑ i, w i) = 0) :
    a*(∫ y in l..r, sliceIntegrand z q w a first last M y) =
      -literalPT ((hardWord first M last).map (fun i => (z i:ℂ))) *
        (actualKN z q w a r-actualKN z q w a l) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => slicePrimitive_hasDerivAt z q w a first last M y hperm hbase (haway y hy) hrow)
    ((sliceIntegrand_intervalIntegrable z q w a first last M l r hperm hbase haway hrow).const_mul (-a))
  rw [intervalIntegral.integral_const_mul] at h
  unfold slicePrimitive at h
  linear_combination -h

/-- The literal finite FP for three hard marks is independent of the integrated soft mark. -/
def hardFP {m : ℕ} (z : Fin m → ℝ) (i j k : Fin m) : ℂ :=
  ((z i-z j:ℝ):ℂ)*((z i-z k:ℝ):ℂ)*((z j-z k:ℝ):ℂ)

theorem finite_truncation_BCJ_FP {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first last : Fin m) (M : List (Fin m)) (l r : ℝ)
    (i j k : Fin m)
    (hperm : (hardWord first M last).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : cyclicDen ((hardWord first M last).map (fun i => (z i:ℂ))) ≠ 0)
    (haway : ∀ y ∈ uIcc l r, ∀ i, y-z i ≠ 0) (hrow : (∑ i, w i) = 0) :
    a*(∫ y in l..r, hardFP z i j k*sliceIntegrand z q w a first last M y) =
      -hardFP z i j k*literalPT ((hardWord first M last).map (fun i => (z i:ℂ))) *
        (actualKN z q w a r-actualKN z q w a l) := by
  rw [intervalIntegral.integral_const_mul]
  have h := congrArg (fun v => hardFP z i j k*v)
    (finite_truncation_BCJ z q w a first last M l r hperm hbase haway hrow)
  convert h using 1 <;> ring

end
end YMEYM.WorldsheetBCJSlice20261005
