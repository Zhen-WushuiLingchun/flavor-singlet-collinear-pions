import YMEYM.CartesianPairUnits20261005
import Mathlib.Order.Interval.Finset.Fin

/-! Actual recursive subtree blocks and their ordered point intervals.
The ratio incidence is counted by positions, with independent gap/point
cardinalities. A subtree with g gaps has g+1 finite points. -/

namespace YMEYM.CartesianSubtreeIncidence20261005

set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005
open YMEYM.CartesianPairUnits20261005
open scoped BigOperators

def subtreeStart : GapShape → Path → ℕ
  | _, [] => 0
  | .leaf, _ :: _ => 0
  | .node L _, false :: p => subtreeStart L p
  | .node L R, true :: p => L.size + 1 + subtreeStart R p

def subtreeGapCount (S : GapShape) (p : Path) : ℕ := (subtreeShape S p).size
def subtreePointCount (S : GapShape) (p : Path) : ℕ := subtreeGapCount S p + 1

theorem subtree_inorder_block (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    ∃ A B : List Path,
      nodePaths S = A ++ (nodePaths (subtreeShape S p)).map (p ++ ·) ++ B ∧
      A.length = subtreeStart S p ∧
      (∀ q ∈ A, ¬ Prefix p q) ∧ (∀ q ∈ B, ¬ Prefix p q) := by
  induction S generalizing p with
  | leaf => simp [nodePaths] at hp
  | node L R ihL ihR =>
    cases p with
    | nil => exact ⟨[], [], by simp [subtreeShape], rfl, by simp, by simp⟩
    | cons b p =>
      cases b with
      | false =>
        have hpL : p ∈ nodePaths L := by simpa [nodePaths] using hp
        obtain ⟨A, B, hAB, hlen, hA, hB⟩ := ihL p hpL
        refine ⟨A.map (false :: ·), B.map (false :: ·) ++ [] :: (nodePaths R).map (true :: ·),
          ?_, ?_, ?_, ?_⟩
        · simp only [nodePaths, hAB, List.map_append, List.map_map, Function.comp_def,
            subtreeShape, List.cons_append, List.append_assoc]
        · simpa only [List.length_map, subtreeStart] using hlen
        · intro q hq
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          simpa only [prefix_cons, true_and] using hA r hr
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
            simpa only [prefix_cons, true_and] using hB r hr
          · rcases List.mem_cons.mp hq with rfl | hq
            · simp
            · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
              simp
      | true =>
        have hpR : p ∈ nodePaths R := by simpa [nodePaths] using hp
        obtain ⟨A, B, hAB, hlen, hA, hB⟩ := ihR p hpR
        refine ⟨(nodePaths L).map (false :: ·) ++ [] :: A.map (true :: ·),
          B.map (true :: ·), ?_, ?_, ?_, ?_⟩
        · simp only [nodePaths, hAB, List.map_append, List.map_map, Function.comp_def,
            subtreeShape, List.cons_append, List.cons_append, List.append_assoc]
        · simp only [List.length_append, List.length_cons, List.length_map,
            nodePaths_length, hlen, subtreeStart]
          omega
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
            simp
          · rcases List.mem_cons.mp hq with rfl | hq
            · simp
            · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
              simpa only [prefix_cons, true_and] using hA r hr
        · intro q hq
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          simpa only [prefix_cons, true_and] using hB r hr

theorem subtreeStart_end_le (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    subtreeStart S p + subtreeGapCount S p ≤ S.size := by
  obtain ⟨A, B, he, hlen, _, _⟩ := subtree_inorder_block S p hp
  have h := congrArg List.length he
  simp only [List.length_append, List.length_map, nodePaths_length, hlen] at h
  dsimp only [subtreeGapCount]
  omega

theorem subtreeGapCount_pos (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    0 < subtreeGapCount S p := by
  induction S generalizing p with
  | leaf => simp [nodePaths] at hp
  | node L R ihL ihR =>
    cases p with
    | nil => simp [subtreeGapCount, subtreeShape, GapShape.size]
    | cons b p =>
      cases b
      · exact ihL p (by simpa [nodePaths] using hp)
      · exact ihR p (by simpa [nodePaths] using hp)

theorem getElem_block_predicate {A : Type*} (P : A → Prop) (L M R : List A)
    (hL : ∀ a ∈ L, ¬ P a) (hM : ∀ a ∈ M, P a) (hR : ∀ a ∈ R, ¬ P a)
    (j : ℕ) (hj : j < (L ++ M ++ R).length) :
    P ((L ++ M ++ R)[j]'hj) ↔ L.length ≤ j ∧ j < L.length + M.length := by
  by_cases hleft : j < L.length
  · simp only [List.append_assoc]
    rw [List.getElem_append_left hleft]
    have hn := hL _ (List.getElem_mem hleft)
    simp only [hn, false_iff, not_and]
    omega
  · have hlo : L.length ≤ j := by omega
    simp only [List.append_assoc]
    rw [List.getElem_append_right hlo]
    by_cases hmid : j - L.length < M.length
    · rw [List.getElem_append_left hmid]
      have hm := hM _ (List.getElem_mem hmid)
      simp only [hm, true_iff]
      omega
    · have hmi : M.length ≤ j - L.length := by omega
      rw [List.getElem_append_right hmi]
      have hjR : j - L.length - M.length < R.length := by
        simp only [List.length_append] at hj
        omega
      have hn := hR _ (List.getElem_mem hjR)
      simp only [hn, false_iff, not_and]
      omega

theorem subtreePrefix_iff_gapPosition (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (j : ℕ) (hj : j < (nodePaths S).length) :
    Prefix p ((nodePaths S)[j]'hj) ↔
      subtreeStart S p ≤ j ∧ j < subtreeStart S p + subtreeGapCount S p := by
  obtain ⟨A, B, he, hlen, hA, hB⟩ := subtree_inorder_block S p hp
  have hmid : ∀ a ∈ (nodePaths (subtreeShape S p)).map (p ++ ·), Prefix p a := by
    intro a ha
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨r, rfl⟩
  have hh := getElem_block_predicate (Prefix p) A _ B hA hmid hB j (he ▸ hj)
  simpa only [← he, hlen, List.length_map, nodePaths_length, subtreeGapCount] using hh

theorem all_pairGaps_prefix_iff_bounds (S : GapShape) (hS : 0 < S.size)
    (p : Path) (hp : p ∈ nodePaths S) (a b : PointIndex S) (hab : a < b) :
    (∀ q ∈ pairGapSlice S a b, Prefix p q) ↔
      subtreeStart S p ≤ a.val ∧ b.val ≤ subtreeStart S p + subtreeGapCount S p := by
  have hl := pairGapSlice_length S hS a b hab.le
  have hb : b.val ≤ (nodePaths S).length := by
    rw [nodePaths_length]
    have h := b.isLt
    omega
  have ha : a.val < b.val := hab
  constructor
  · intro h
    have hzero : 0 < (pairGapSlice S a b).length := by rw [hl]; omega
    have hlast : b.val - a.val - 1 < (pairGapSlice S a b).length := by rw [hl]; omega
    have hf := h _ (List.getElem_mem hzero)
    have hg := h _ (List.getElem_mem hlast)
    simp only [pairGapSlice, List.getElem_take, List.getElem_drop] at hf hg
    have hf' := (subtreePrefix_iff_gapPosition S p hp _ _).mp hf
    have hg' := (subtreePrefix_iff_gapPosition S p hp _ _).mp hg
    omega
  · rintro ⟨hlo, hhi⟩ q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    simp only [pairGapSlice, List.getElem_take, List.getElem_drop]
    apply (subtreePrefix_iff_gapPosition S p hp _ _).mpr
    rw [hl] at hj
    omega

def subtreePointSet (S : GapShape) (hS : 0 < S.size) (p : Path)
    (hp : p ∈ nodePaths S) : Finset (PointIndex S) :=
  Finset.Icc
    ⟨subtreeStart S p, by have h := subtreeStart_end_le S p hp; omega⟩
    ⟨subtreeStart S p + subtreeGapCount S p,
      by have h := subtreeStart_end_le S p hp; omega⟩

theorem mem_subtreePointSet (S : GapShape) (hS : 0 < S.size) (p : Path)
    (hp : p ∈ nodePaths S) (a : PointIndex S) :
    a ∈ subtreePointSet S hS p hp ↔
      subtreeStart S p ≤ a.val ∧ a.val ≤ subtreeStart S p + subtreeGapCount S p := by
  simp only [subtreePointSet, Finset.mem_Icc, Fin.le_def]

theorem subtreePointSet_card (S : GapShape) (hS : 0 < S.size) (p : Path)
    (hp : p ∈ nodePaths S) : (subtreePointSet S hS p hp).card = subtreePointCount S p := by
  simp only [subtreePointSet, Fin.card_Icc, subtreePointCount]
  omega

theorem pairCoordinate_mem_iff_subtreePoints (S : GapShape) (hS : 0 < S.size)
    (a b : PointIndex S) (hab : a < b) (i : Fin (S.size - 1)) :
    i ∈ pathCoordinateSet S (pairAncestor S hS a b hab) ↔
      a ∈ subtreePointSet S hS (coordinatePath S i)
        ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S i)).1 ∧
      b ∈ subtreePointSet S hS (coordinatePath S i)
        ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S i)).1 := by
  rw [pairCoordinate_mem_iff_allGaps, all_pairGaps_prefix_iff_bounds S hS _
    ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S i)).1 a b hab,
    mem_subtreePointSet, mem_subtreePointSet]
  have ha : a.val < b.val := hab
  omega

end
end YMEYM.CartesianSubtreeIncidence20261005
