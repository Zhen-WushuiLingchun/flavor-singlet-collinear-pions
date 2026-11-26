import YMEYM.SubtreeFaceSupport20261005
import YMEYM.CartesianDensityControls20261005

/-! The actual controlled complex chart numerator vanishes on a forbidden
Hamilton subtree face. The algebraic zero is established before any
continuity or integration argument. All literal unit denominators are
strictly positive on the closed cube, including this face. -/

namespace YMEYM.ChartFaceSupport20261005

set_option autoImplicit false
noncomputable section
open Set
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianCoordinateBridge20261005
open YMEYM.HamiltonPathDensity20261005
open YMEYM.CartesianDensityControls20261005
open YMEYM.PositiveKobaNielsenControls20261005
open YMEYM.FiniteCornerDifference20261005
open YMEYM.FiniteCornerParameters20261005
open YMEYM.SubtreeFaceSupport20261005
open scoped BigOperators

theorem ptNumeratorPolynomial_zero_of_not_consecutive (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hn : ¬ subtreeConsecutive S hS Q v) (t : Fin (S.size - 1) → ℝ) (htv : t v = 0) :
    complexPolynomialValue (ptNumeratorPolynomial S hS Q) t = 0 := by
  rw [ptNumeratorPolynomial_eval,
    numeratorMonomial_zero_of_not_consecutive S hS Q v hn t htv, mul_zero]
  simp

theorem ptUnitDenominator_product_pos (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (t : Fin (S.size - 1) → ℝ) (ht : closedCube t) :
    0 < ∏ e, realPolynomialValue (ptUnitDenominators S hS Q e) t := by
  exact Finset.prod_pos (fun e _ => ptUnitDenominators_pos S hS Q e t ht)

theorem chartNumerator_closed_face_zero (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hn : ¬ subtreeConsecutive S hS Q v)
    (q : ParameterSpace (Fintype.card (PairIndex S))) (t : Fin (S.size - 1) → ℝ)
    (ht : closedCube t) (htv : t v = 0) : chartNumerator S hS Q q t = 0 := by
  rw [chartNumerator_eq_actual_unit_cpow S hS Q q t ht,
    regularDensityNumerator_zero_of_not_consecutive S hS Q v hn t htv]
  simp

theorem chartNumerator_closed_face_legal_zero (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hn : ¬ subtreeConsecutive S hS Q v)
    (q : ParameterSpace (Fintype.card (PairIndex S))) (t : Fin (S.size - 1) → ℝ)
    (ht : closedCube t) (htv : t v = 0) :
    (∀ a, 0 < realPolynomialValue (allPairUnits S hS a) t) ∧
      (∏ e, realPolynomialValue (ptUnitDenominators S hS Q e) t) ≠ 0 ∧
      chartNumerator S hS Q q t = 0 :=
  ⟨fun a => allPairUnits_pos S hS a t ht,
    (ptUnitDenominator_product_pos S hS Q t ht).ne',
    chartNumerator_closed_face_zero S hS Q v hn q t ht htv⟩

theorem chartNumerator_update_face_zero (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hn : ¬ subtreeConsecutive S hS Q v)
    (q : ParameterSpace (Fintype.card (PairIndex S))) (t : Fin (S.size - 1) → ℝ)
    (ht : closedCube t) : chartNumerator S hS Q q (Function.update t v 0) = 0 := by
  exact chartNumerator_closed_face_zero S hS Q v hn q (Function.update t v 0)
    (update_mem_closedCube ht v ⟨le_rfl, zero_le_one⟩) (by simp)

end
end YMEYM.ChartFaceSupport20261005
