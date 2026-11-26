/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-gram-realization-20261003/ActualGramRealization20261003.lean`.
Original SHA-256 `fd37bc2be130004f011b27e085c06de8e73978bb0f17d84ecdc969a045cf1830`. -/
import YMEYM.ActualFiniteGramMass20261003
import YMEYM.FixedMetricSeriesGram208

set_option autoImplicit false
namespace YMEYM.ActualGramRealization20261003
open Matrix TensorGenerators275 FiniteEdgeGram20261003 ActualFiniteGramMass20261003
open FixedMetricSeriesGram208
open scoped BigOperators
noncomputable section
variable {h : ℕ} {K : Type*} [Field K] [CharZero K]

def gram (x : Edge h → K) (i j : Fin h) : K :=
  if hij : i < j then x ⟨(i,j), hij⟩ / 2
  else if hji : j < i then x ⟨(j,i), hji⟩ / 2 else 0

omit [CharZero K] in
theorem gram_symm (x : Edge h → K) (i j : Fin h) : gram x i j = gram x j i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [gram, hij, not_lt.mpr hij.le]
  · rfl
  · simp [gram, hji, not_lt.mpr hji.le]

omit [CharZero K] in
theorem gram_diag (x : Edge h → K) (i : Fin h) : gram x i i = 0 := by simp [gram]

def leg (x : Edge h → K) (i : Fin h) : Sum (Fin h) (Fin h) → K
  | Sum.inl a => if a = i then 1 else 0
  | Sum.inr a => gram x i a / 2

theorem leg_pair (x : Edge h → K) (i j : Fin h) :
    dot (fixedMetric (K := K)) (leg x i) (leg x j) = gram x i j := by
  simp [dot, dotProduct, Matrix.mulVec, fixedMetric, leg, Fintype.sum_sum_type,
    Finset.sum_ite_eq, Finset.sum_ite_eq', gram_symm x j i]

theorem leg_null (x : Edge h → K) (i : Fin h) :
    dot (fixedMetric (K := K)) (leg x i) (leg x i) = 0 := by
  rw [leg_pair, gram_diag]

theorem leg_ne_zero (x : Edge h → K) (i : Fin h) : leg x i ≠ 0 := by
  intro heq
  have hi := congrFun heq (Sum.inl i)
  simp [leg] at hi

omit [CharZero K] in
theorem fixedMetric_square : (fixedMetric (K := K) (ι := Fin h)) * fixedMetric = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, fixedMetric, Fintype.sum_sum_type, Matrix.one_apply]

def momenta (x : Edge h → K) (n : ℕ) : Sum (Fin h) (Fin h) → K :=
  if hn : 1 ≤ n ∧ n ≤ h then leg x ⟨n-1, by omega⟩ else 0

omit [CharZero K] in
theorem momenta_hard (x : Edge h → K) (i : Fin h) : momenta x (i.val+1) = leg x i := by
  have hi : 1 ≤ i.val+1 ∧ i.val+1 ≤ h := by have := i.isLt; omega
  simp only [momenta, dite_eq_left hi, Nat.add_sub_cancel]

theorem actualEdgeGram_eq (x : Edge h → K) :
    actualEdgeGram (fixedMetric (K := K)) (momenta x) = x := by
  funext e
  rw [actualEdgeGram, momenta_hard, momenta_hard, leg_pair]
  simp only [gram, dite_eq_left e.property]
  ring

/-- The same hyperbolic metric works for every edge table. -/
theorem metric_symm : (fixedMetric (K := K) (ι := Fin h)).IsSymm := by
  ext a b
  exact fixedMetric_symmetric b a

theorem momenta_null (x : Edge h → K) (i : Fin h) :
    dot (fixedMetric (K := K)) (momenta x (i.val+1)) (momenta x (i.val+1)) = 0 := by
  rw [momenta_hard, leg_null]

theorem momenta_ne_zero (x : Edge h → K) (i : Fin h) : momenta x (i.val+1) ≠ 0 := by
  rw [momenta_hard]
  exact leg_ne_zero x i

/-- Conservation defines the parent; its norm is exactly the total edge mass. -/
theorem parent_mass (x : Edge h → K) :
    dot (fixedMetric (K := K)) (Pdisk h (momenta x)) (Pdisk h (momenta x)) =
      totalMass x := by
  rw [actual_parent_mass _ metric_symm _ (momenta_null x), actualEdgeGram_eq]

theorem parent_null (x : Edge h → K) (hC : totalMass x = 0) :
    dot (fixedMetric (K := K)) (Pdisk h (momenta x)) (Pdisk h (momenta x)) = 0 := by
  rw [parent_mass, hC]

end
end YMEYM.ActualGramRealization20261003
