import YMEYM.CartesianCoordinateBridge20261005
import Mathlib.Data.List.TakeDrop

/-! Actual ordered-point differences, contiguous inorder gap sums and
their positive polynomial unit dictionary. All ratios remain actual fields
of the frozen rootChart; no pair factorization is an input. -/

namespace YMEYM.CartesianPairUnits20261005

set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005
open YMEYM.CartesianCoordinateBridge20261005
open scoped BigOperators

abbrev PointIndex (S : GapShape) := Fin (S.size - 1 + 2)
abbrev GapIndex (S : GapShape) := Fin (S.size - 1 + 1)

def pairGapSlice (S : GapShape) (a b : PointIndex S) : List Path :=
  ((nodePaths S).drop a.val).take (b.val - a.val)

theorem take_drop_is_interval {A : Type*} (l : List A) (a b : ℕ) :
    Interval ((l.drop a).take b) l := by
  refine ⟨l.take a, (l.drop a).drop b, ?_⟩
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem pairGapSlice_interval (S : GapShape) (a b : PointIndex S) :
    Interval (pairGapSlice S a b) (nodePaths S) := take_drop_is_interval _ _ _

theorem pairGapSlice_length (S : GapShape) (hS : 0 < S.size)
    (a b : PointIndex S) (hab : a ≤ b) :
    (pairGapSlice S a b).length = b.val - a.val := by
  simp only [pairGapSlice, List.length_take, List.length_drop, nodePaths_length]
  apply Nat.min_eq_left
  have hb := b.isLt
  have ha : a.val ≤ b.val := hab
  omega

theorem pairGapSlice_ne_nil (S : GapShape) (hS : 0 < S.size)
    (a b : PointIndex S) (hab : a < b) : pairGapSlice S a b ≠ [] := by
  intro he
  have hl := pairGapSlice_length S hS a b hab.le
  rw [he, List.length_nil] at hl
  have ha : a.val < b.val := hab
  omega

theorem sum_cutoff_eq_sum_take {n : ℕ} (f : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), f j) =
      ((List.ofFn f).take k).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := by omega
    let j : Fin n := ⟨k, hkn⟩
    have he : Finset.univ.filter (fun j : Fin n => j.val < k + 1) =
        insert j (Finset.univ.filter (fun j : Fin n => j.val < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        by_cases hij : i = j
        · exact Or.inl hij
        · right
          have hn : i.val ≠ k := fun h => hij (Fin.ext h)
          omega
      · rintro (rfl | hi)
        · dsimp only [j]; omega
        · omega
    have hn : j ∉ Finset.univ.filter (fun j : Fin n => j.val < k) := by simp [j]
    rw [he, Finset.sum_insert hn, ih (by omega)]
    rw [List.sum_take_succ _ k (by simpa only [List.length_ofFn] using hkn)]
    simp only [List.getElem_ofFn, j]
    ring

theorem fullOrderedPoint_eq_take_sum (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (a : PointIndex S) :
    fullOrderedPoint S hS t a = ((rootChart S t).normalizedGaps.take a.val).sum := by
  rw [← literal_fullNormalizedGap_ofFn S hS t]
  exact sum_cutoff_eq_sum_take _ _ (by have ha := a.isLt; omega)

theorem take_sum_difference (l : List ℝ) (a b : ℕ) (hab : a ≤ b) :
    (l.take b).sum - (l.take a).sum = ((l.drop a).take (b - a)).sum := by
  have he : b = a + (b - a) := by omega
  nth_rw 1 [he]
  rw [List.take_add, List.sum_append]
  ring

theorem fullOrderedPoint_difference_gapSum (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (a b : PointIndex S) (hab : a ≤ b) :
    fullOrderedPoint S hS t b - fullOrderedPoint S hS t a =
      (normalizedInterval S t (pairGapSlice S a b)).sum := by
  rw [fullOrderedPoint_eq_take_sum, fullOrderedPoint_eq_take_sum,
    take_sum_difference _ _ _ (show a.val ≤ b.val from hab)]
  simp only [normalizedInterval, pairGapSlice, rootChart_normalizedGaps,
    ← List.map_drop, ← List.map_take, rootChart_rawGaps]

def pairAncestor (S : GapShape) (hS : 0 < S.size)
    (a b : PointIndex S) (hab : a < b) : Path :=
  Classical.choose (interval_contains_ancestor S (pairGapSlice S a b)
    (pairGapSlice_interval S a b) (pairGapSlice_ne_nil S hS a b hab))

theorem pairAncestor_spec (S : GapShape) (hS : 0 < S.size)
    (a b : PointIndex S) (hab : a < b) :
    pairAncestor S hS a b hab ∈ pairGapSlice S a b ∧
      ∀ p ∈ pairGapSlice S a b, Prefix (pairAncestor S hS a b hab) p :=
  Classical.choose_spec (interval_contains_ancestor S (pairGapSlice S a b)
    (pairGapSlice_interval S a b) (pairGapSlice_ne_nil S hS a b hab))

def pairUnitPolynomial (S : GapShape) (hS : 0 < S.size)
    (a b : PointIndex S) (hab : a < b) : MvPolynomial (Fin (S.size - 1)) ℕ :=
  finiteIntervalUnitPolynomial S (pairAncestor S hS a b hab) (pairGapSlice S a b)

theorem fullOrderedPoint_difference_factor (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (a b : PointIndex S) (hab : a < b) :
    fullOrderedPoint S hS t b - fullOrderedPoint S hS t a =
      (pathWeight (ratioAt S t) (pairAncestor S hS a b hab) / normalizer S t) *
        MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (pairUnitPolynomial S hS a b hab) := by
  rw [fullOrderedPoint_difference_gapSum S hS t a b hab.le]
  simp only [normalizedInterval, sum_map_div]
  rw [interval_sum_factor _ _ _ (pairAncestor_spec S hS a b hab).2,
    ← finiteIntervalUnitPolynomial_eval]
  dsimp only [pairUnitPolynomial, normalizer]
  ring

theorem pairUnitPolynomial_bounds (S : GapShape) (hS : 0 < S.size)
    (a b : PointIndex S) (hab : a < b) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    1 ≤ MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (pairUnitPolynomial S hS a b hab) ∧
      MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (pairUnitPolynomial S hS a b hab)
        ≤ ((b.val - a.val : ℕ) : ℝ) := by
  have h := finite_unit_closedCube_bounds S _ _ (pairAncestor_spec S hS a b hab).1 t ht
  simpa only [pairUnitPolynomial, pairGapSlice_length S hS a b hab.le] using h

theorem pairUnitPolynomial_constantCoeff (S : GapShape) (hS : 0 < S.size)
    (a b : PointIndex S) (hab : a < b) :
    MvPolynomial.constantCoeff (pairUnitPolynomial S hS a b hab) = 1 :=
  finite_unit_constantCoeff S _ (pairGapSlice_interval S a b) _
    (pairAncestor_spec S hS a b hab).1 (pairAncestor_spec S hS a b hab).2

def pathCoordinateSet (S : GapShape) (p : Path) : Finset (Fin (S.size - 1)) := by
  classical
  exact Finset.univ.filter (fun i => Prefix (coordinatePath S i) p)

theorem pathWeight_eq_coordinateProd (S : GapShape) (t : Fin (S.size - 1) → ℝ)
    (p : Path) (hp : p ∈ nodePaths S) :
    pathWeight (ratioAt S t) p = ∏ i ∈ pathCoordinateSet S p, t i := by
  classical
  by_cases he : p = []
  · subst p
    have hs : pathCoordinateSet S [] = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have he : coordinatePath S i = [] := (prefix_nil_right _).mp
        (by simpa only [pathCoordinateSet, Finset.mem_filter, Finset.mem_univ, true_and] using hi)
      exact ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S i)).2 he
    simp [pathWeight, ratioAt_empty, hs]
  · obtain ⟨i, rfl⟩ := coordinatePath_exists S p ((nonrootPaths_mem_iff S p).mpr ⟨hp, he⟩)
    simpa only [rawMap, productMap, ancestorSet, pathCoordinateSet] using
      congrFun (rawMap_eq_productMap S t) i

theorem prefix_transitive {a b c : Path} (hab : Prefix a b) (hbc : Prefix b c) :
    Prefix a c := by
  obtain ⟨r, rfl⟩ := hab
  obtain ⟨s, rfl⟩ := hbc
  exact ⟨r ++ s, by simp only [List.append_assoc]⟩

theorem pairCoordinate_mem_iff_allGaps (S : GapShape) (hS : 0 < S.size)
    (a b : PointIndex S) (hab : a < b) (i : Fin (S.size - 1)) :
    i ∈ pathCoordinateSet S (pairAncestor S hS a b hab) ↔
      ∀ p ∈ pairGapSlice S a b, Prefix (coordinatePath S i) p := by
  classical
  simp only [pathCoordinateSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi p hp
    exact prefix_transitive hi ((pairAncestor_spec S hS a b hab).2 p hp)
  · intro h
    exact h _ (pairAncestor_spec S hS a b hab).1

theorem fullOrderedPoint_difference_monomial (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (a b : PointIndex S) (hab : a < b) :
    fullOrderedPoint S hS t b - fullOrderedPoint S hS t a =
      ((∏ i ∈ pathCoordinateSet S (pairAncestor S hS a b hab), t i) / normalizer S t) *
        MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (pairUnitPolynomial S hS a b hab) := by
  rw [fullOrderedPoint_difference_factor, pathWeight_eq_coordinateProd]
  exact interval_mem (pairGapSlice_interval S a b) (pairAncestor_spec S hS a b hab).1

end
end YMEYM.CartesianPairUnits20261005
