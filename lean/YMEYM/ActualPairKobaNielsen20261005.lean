import YMEYM.CartesianDensityControls20261005

/-! Actual positive finite-point KN product, including the uncancelled
normalizer power. The extreme pair unit is the actual normalizer. -/

namespace YMEYM.ActualPairKobaNielsen20261005

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005
open YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005
open YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.HamiltonPathDensity20261005
open YMEYM.CartesianDensityControls20261005
open YMEYM.PositiveKobaNielsenControls20261005
open YMEYM.FiniteCornerDifference20261005
open YMEYM.FiniteCornerParameters20261005
open scoped BigOperators

abbrev PairParameter (S : GapShape) := ParameterSpace (Fintype.card (PairIndex S))

def extremePair (S : GapShape) : PairIndex S :=
  ⟨(⟨0, by omega⟩, Fin.last (S.size - 1 + 1)), by simp [Fin.lt_def]⟩

def extremeCoordinate (S : GapShape) : Fin (Fintype.card (PairIndex S)) :=
  (pairEnumeration S).symm (extremePair S)

theorem extreme_pairGapSlice (S : GapShape) (hS : 0 < S.size) :
    pairGapSlice S (extremePair S).val.1 (extremePair S).val.2 = nodePaths S := by
  simp only [extremePair, pairGapSlice, Fin.val_last, List.drop_zero,
    Nat.sub_zero]
  apply List.take_of_length_le
  rw [nodePaths_length]
  omega

theorem extreme_pairAncestor (S : GapShape) (hS : 0 < S.size) :
    pairAncestor S hS (extremePair S).val.1 (extremePair S).val.2
      (extremePair S).property = [] := by
  have hm : [] ∈ nodePaths S := by cases S <;> simp_all [nodePaths, GapShape.size]
  have h := (pairAncestor_spec S hS _ _ (extremePair S).property).2 []
    (by simpa only [extreme_pairGapSlice S hS] using hm)
  exact (prefix_nil_right _).mp h

theorem root_coordinateSet_empty (S : GapShape) : pathCoordinateSet S [] = ∅ := by
  ext i
  simp only [pathCoordinateSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, prefix_nil_right]
  exact ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S i)).2

theorem extreme_coordinateSet_empty (S : GapShape) (hS : 0 < S.size) :
    pathCoordinateSet S (pairAncestor S hS (extremePair S).val.1
      (extremePair S).val.2 (extremePair S).property) = ∅ := by
  rw [extreme_pairAncestor, root_coordinateSet_empty]

theorem extreme_unit_eq_normalizer (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) :
    realPolynomialValue (allPairUnits S hS (extremeCoordinate S)) t = normalizer S t := by
  simp only [allPairUnits, extremeCoordinate, Equiv.apply_symm_apply, natPolynomial_real_eval,
    pairUnitPolynomial, extreme_pairAncestor, finiteIntervalUnitPolynomial_eval]
  rw [extreme_pairGapSlice S hS]
  have he := interval_sum_factor (ratioAt S t) [] (nodePaths S) (fun p _ => ⟨p, rfl⟩)
  rw [pathWeight, ratioAt_empty, one_mul] at he
  exact he.symm.trans (congrArg List.sum (rootChart_rawGaps S t).symm)

def pairCoordinates (S : GapShape) (hS : 0 < S.size)
    (a : Fin (Fintype.card (PairIndex S))) : Finset (Fin (S.size - 1)) :=
  pathCoordinateSet S (pairAncestor S hS (pairEnumeration S a).val.1
    (pairEnumeration S a).val.2 (pairEnumeration S a).property)

def ratioExponent (S : GapShape) (hS : 0 < S.size) (q : PairParameter S)
    (v : Fin (S.size - 1)) : ℂ := ∑ a, if v ∈ pairCoordinates S hS a then q a else 0

def subtreePairSum (S : GapShape) (hS : 0 < S.size) (q : PairParameter S)
    (v : Fin (S.size - 1)) : ℂ :=
  ∑ a, if (pairEnumeration S a).val.1 ∈ subtreePointSet S hS (coordinatePath S v)
      ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).1 ∧
      (pairEnumeration S a).val.2 ∈ subtreePointSet S hS (coordinatePath S v)
      ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).1 then q a else 0

theorem ratioExponent_eq_subtreePairSum (S : GapShape) (hS : 0 < S.size)
    (q : PairParameter S) (v : Fin (S.size - 1)) :
    ratioExponent S hS q v = subtreePairSum S hS q v := by
  unfold ratioExponent subtreePairSum
  apply Finset.sum_congr rfl
  intro a _
  simp only [pairCoordinates, pairCoordinate_mem_iff_subtreePoints]

def actualFiniteKN (S : GapShape) (hS : 0 < S.size) (q : PairParameter S)
    (t : Fin (S.size - 1) → ℝ) : ℂ :=
  ∏ a, ((fullOrderedPoint S hS t (pairEnumeration S a).val.2 -
    fullOrderedPoint S hS t (pairEnumeration S a).val.1 : ℝ) : ℂ) ^ q a

theorem positive_cpow_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) (b : ℂ) :
    ((∏ i ∈ s, f i : ℝ) : ℂ) ^ b = ∏ i ∈ s, (f i : ℂ) ^ b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hf i (Finset.mem_insert_self i s)).le
        (Finset.prod_nonneg (fun j hj => (hf j (Finset.mem_insert_of_mem hj)).le)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem nonzero_cpow_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (z : ℂ) (hz : z ≠ 0) (b : ι → ℂ) :
    z ^ (∑ i ∈ s, b i) = ∏ i ∈ s, z ^ b i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Complex.cpow_add _ _ hz, ih]

theorem pair_distance_cpow (S : GapShape) (hS : 0 < S.size) (q : PairParameter S)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1)
    (a : Fin (Fintype.card (PairIndex S))) :
    ((fullOrderedPoint S hS t (pairEnumeration S a).val.2 -
      fullOrderedPoint S hS t (pairEnumeration S a).val.1 : ℝ) : ℂ) ^ q a =
      (∏ v ∈ pairCoordinates S hS a, (t v : ℂ) ^ q a) *
        (realPolynomialValue (allPairUnits S hS a) t : ℂ) ^ q a *
        (normalizer S t : ℂ) ^ (-q a) := by
  have hD : 0 < normalizer S t := lt_of_lt_of_le zero_lt_one
    (actual_normalizer_bounds S hS t (fun i => ⟨(ht i).1.le, (ht i).2.le⟩)).1
  have hU : 0 < realPolynomialValue (allPairUnits S hS a) t :=
    allPairUnits_pos S hS a t (fun i _ => ⟨(ht i).1.le, (ht i).2.le⟩)
  have hM : 0 < ∏ v ∈ pairCoordinates S hS a, t v := Finset.prod_pos (fun v _ => (ht v).1)
  rw [fullOrderedPoint_difference_monomial S hS t _ _ (pairEnumeration S a).property,
    Complex.ofReal_mul, Complex.ofReal_div, ← natPolynomial_real_eval]
  change (((∏ v ∈ pairCoordinates S hS a, t v : ℝ) : ℂ) / (normalizer S t : ℂ) *
    (realPolynomialValue (allPairUnits S hS a) t : ℂ)) ^ q a = _
  rw [← Complex.ofReal_div,
    Complex.mul_cpow_ofReal_nonneg (div_pos hM hD).le hU.le, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg hM.le hD.le]
  rw [positive_cpow_prod _ _ (fun v _ => (ht v).1), Complex.cpow_neg]
  ring

theorem radial_powers_rearrange (S : GapShape) (hS : 0 < S.size) (q : PairParameter S)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i) :
    (∏ a, ∏ v ∈ pairCoordinates S hS a, (t v : ℂ) ^ q a) =
      ∏ v, (t v : ℂ) ^ ratioExponent S hS q v := by
  classical
  calc
    _ = ∏ a, ∏ v, (t v : ℂ) ^ (if v ∈ pairCoordinates S hS a then q a else 0) := by
      apply Finset.prod_congr rfl
      intro a _
      calc
        _ = ∏ v, if v ∈ pairCoordinates S hS a then (t v : ℂ) ^ q a else 1 := by
          simp only [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = _ := by
          apply Finset.prod_congr rfl
          intro v _
          split_ifs <;> simp
    _ = ∏ v, ∏ a, (t v : ℂ) ^ (if v ∈ pairCoordinates S hS a then q a else 0) :=
      Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      exact (nonzero_cpow_sum _ _ (Complex.ofReal_ne_zero.mpr (ht v).ne') _).symm

theorem actualFiniteKN_factor (S : GapShape) (hS : 0 < S.size) (q : PairParameter S)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    actualFiniteKN S hS q t =
      (∏ v, (t v : ℂ) ^ ratioExponent S hS q v) *
      (∏ a, (realPolynomialValue (allPairUnits S hS a) t : ℂ) ^ q a) *
      (normalizer S t : ℂ) ^ (-∑ a, q a) := by
  have hD := Complex.ofReal_ne_zero.mpr (normalizer_ne_zero_openCube S hS t ht)
  unfold actualFiniteKN
  simp_rw [pair_distance_cpow S hS q t ht]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, radial_powers_rearrange S hS q t
    (fun i => (ht i).1), ← nonzero_cpow_sum _ _ hD]
  simp only [Finset.sum_neg_distrib]

end
end YMEYM.ActualPairKobaNielsen20261005
