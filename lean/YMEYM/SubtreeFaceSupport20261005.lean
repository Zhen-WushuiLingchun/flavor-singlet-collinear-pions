import YMEYM.HamiltonIntervalCriterion20261005

/-! The equality criterion is applied to the actual subtree point sets and
the actual PT numerator exponents. Non-contiguity supplies a strictly
positive exponent; face vanishing is a direct monomial evaluation. -/

namespace YMEYM.SubtreeFaceSupport20261005

set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005
open YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005
open YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.HamiltonPathDensity20261005
open YMEYM.HamiltonIntervalCriterion20261005
open scoped BigOperators

def subtreeConsecutive (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (v : Fin (S.size - 1)) : Prop :=
  occupiesInterval (fun j : PointIndex S => Q j)
    (subtreePointSet S hS (coordinatePath S v)
      ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).1)

theorem subtreePointSet_card_at_least_two (S : GapShape) (hS : 0 < S.size)
    (v : Fin (S.size - 1)) :
    2 ≤ (subtreePointSet S hS (coordinatePath S v)
      ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).1).card := by
  rw [subtreePointSet_card]
  have hp := subtreeGapCount_pos S (coordinatePath S v)
    ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).1
  dsimp only [subtreePointCount]
  omega

theorem edgeMultiplicity_eq_gapCount_iff_consecutive (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1)) :
    edgeMultiplicity S hS Q v = (subtreeShape S (coordinatePath S v)).size ↔
      subtreeConsecutive S hS Q v := by
  let V := subtreePointSet S hS (coordinatePath S v)
    ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).1
  have hV : V.Nonempty := Finset.card_pos.mp (by
    have h := subtreePointSet_card_at_least_two S hS v
    change 2 ≤ V.card at h
    omega)
  have hcover : ∀ a ∈ V, ∃ j : PointIndex S, Q j = a :=
    fun a _ => Q.surjective a
  have hcard : V.card - 1 = (subtreeShape S (coordinatePath S v)).size := by
    rw [subtreePointSet_card]
    simp only [subtreePointCount, CartesianSubtreeIncidence20261005.subtreeGapCount,
      Nat.add_sub_cancel]
  rw [edgeMultiplicity_eq_internalCount, ← hcard]
  exact internalEdge_card_eq_iff_interval (fun j : PointIndex S => Q j) Q.injective V hV hcover

theorem numeratorExponent_eq_zero_iff_consecutive (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1)) :
    numeratorExponent S hS Q v = 0 ↔ subtreeConsecutive S hS Q v := by
  have hm := edgeMultiplicity_le_gapCount S hS Q v
  have hc := edgeMultiplicity_eq_gapCount_iff_consecutive S hS Q v
  unfold numeratorExponent
  constructor
  · intro hz
    apply hc.mp
    omega
  · intro h
    rw [hc.mpr h, Nat.sub_self]

theorem numeratorExponent_pos_iff_not_consecutive (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1)) :
    0 < numeratorExponent S hS Q v ↔ ¬ subtreeConsecutive S hS Q v := by
  have hc := numeratorExponent_eq_zero_iff_consecutive S hS Q v
  constructor
  · intro hp h
    have hz := hc.mpr h
    omega
  · intro hn
    have hz : numeratorExponent S hS Q v ≠ 0 := fun h => hn (hc.mp h)
    omega

theorem numeratorMonomial_zero_of_not_consecutive (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hn : ¬ subtreeConsecutive S hS Q v) (t : Fin (S.size - 1) → ℝ) (htv : t v = 0) :
    (∏ i, t i ^ numeratorExponent S hS Q i) = 0 := by
  have hp := (numeratorExponent_pos_iff_not_consecutive S hS Q v).mpr hn
  have hv : t v ^ numeratorExponent S hS Q v = 0 := by rw [htv, zero_pow (by omega)]
  exact Finset.prod_eq_zero (Finset.mem_univ v) hv

theorem regularDensityNumerator_zero_of_not_consecutive (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hn : ¬ subtreeConsecutive S hS Q v) (t : Fin (S.size - 1) → ℝ) (htv : t v = 0) :
    regularDensityNumerator S hS Q t = 0 := by
  rw [regularDensityNumerator, numeratorMonomial_zero_of_not_consecutive S hS Q v hn t htv,
    mul_zero, zero_div]

theorem regularDensity_unit_product_pos (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    0 < ∏ e, MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (edgeUnitPolynomial S hS Q e) := by
  exact Finset.prod_pos (fun e _ => edgeUnitPolynomial_pos S hS Q e t ht)

theorem regularDensity_closed_face_zero (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hn : ¬ subtreeConsecutive S hS Q v) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (htv : t v = 0) :
    (∏ e, MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (edgeUnitPolynomial S hS Q e)) ≠ 0 ∧
      regularDensityNumerator S hS Q t = 0 :=
  ⟨(regularDensity_unit_product_pos S hS Q t ht).ne',
    regularDensityNumerator_zero_of_not_consecutive S hS Q v hn t htv⟩

end
end YMEYM.SubtreeFaceSupport20261005
