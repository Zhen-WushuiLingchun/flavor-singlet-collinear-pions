import YMEYM.CartesianSubtreeIncidence20261005
import Mathlib.Data.List.DropRight

/-! Actual nonroot subtree pruning and literal finite coordinate restrictions.
No gap/distance factorization, face sewing or Jacobian identity is supplied.
The frozen rootChart, raw gaps and cumulative points keep their definitions. -/

namespace YMEYM.CartesianGraft20261005

set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- Replace precisely the subtree at the address by the zero-gap leaf. -/
def prune : GapShape → Path → GapShape
  | _, [] => .leaf
  | .leaf, _ :: _ => .leaf
  | .node L R, false :: p => .node (prune L p) R
  | .node L R, true :: p => .node L (prune R p)

theorem prune_size (S : GapShape) (p : Path) :
    (prune S p).size + (subtreeShape S p).size = S.size := by
  induction S generalizing p with
  | leaf => cases p <;> rfl
  | node L R ihL ihR =>
    cases p with
    | nil => simp [prune, subtreeShape, GapShape.size]
    | cons b p =>
      cases b <;> simp only [prune, subtreeShape, GapShape.size]
      · have h := ihL p; omega
      · have h := ihR p; omega

theorem prune_size_eq_sub (S : GapShape) (p : Path) :
    (prune S p).size = S.size - (subtreeShape S p).size := by
  have h := prune_size S p
  omega

theorem shape_pos_of_nodePath (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) : 0 < S.size := by
  cases S with
  | leaf => simp [nodePaths] at hp
  | node L R => simp [GapShape.size]

theorem subtree_pos_of_nodePath (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    0 < (subtreeShape S p).size := subtreeGapCount_pos S p hp

theorem prune_pos_of_nonroot (S : GapShape) (p : Path) (hS : 0 < S.size) (hne : p ≠ []) :
    0 < (prune S p).size := by
  cases S with
  | leaf => simp [GapShape.size] at hS
  | node L R =>
    cases p with
    | nil => exact False.elim (hne rfl)
    | cons b p => cases b <;> simp [prune, GapShape.size]

theorem nodePaths_prune (S : GapShape) (p : Path) :
    nodePaths (prune S p) = (nodePaths S).filter (fun q => !(decide (Prefix p q))) := by
  classical
  induction S generalizing p with
  | leaf => cases p <;> simp [prune, nodePaths]
  | node L R ihL ihR =>
    cases p with
    | nil => simp [prune, nodePaths]
    | cons b p =>
      cases b <;>
        simp [prune, nodePaths, List.filter_append, List.filter_map, Function.comp_def, ihL, ihR]

theorem mem_nodePaths_prune (S : GapShape) (p q : Path) :
    q ∈ nodePaths (prune S p) ↔ q ∈ nodePaths S ∧ ¬ Prefix p q := by
  classical
  rw [nodePaths_prune]
  simp

theorem subtree_prune_block (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    ∃ A B : List Path,
      nodePaths S = A ++ (nodePaths (subtreeShape S p)).map (p ++ ·) ++ B ∧
      nodePaths (prune S p) = A ++ B ∧ A.length = subtreeStart S p ∧
      (∀ q ∈ A, ¬ Prefix p q) ∧ (∀ q ∈ B, ¬ Prefix p q) := by
  classical
  obtain ⟨A, B, hAB, hlen, hA, hB⟩ := subtree_inorder_block S p hp
  refine ⟨A, B, hAB, ?_, hlen, hA, hB⟩
  rw [nodePaths_prune, hAB, List.filter_append, List.filter_append]
  have ha : A.filter (fun q => !(decide (Prefix p q))) = A := by
    apply List.filter_eq_self.mpr
    intro q hq
    simpa using hA q hq
  have hb : B.filter (fun q => !(decide (Prefix p q))) = B := by
    apply List.filter_eq_self.mpr
    intro q hq
    simpa using hB q hq
  have hm : ((nodePaths (subtreeShape S p)).map (p ++ ·)).filter
      (fun q => !(decide (Prefix p q))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    simp [Prefix]
  simp only [ha, hb, hm, List.append_nil]

theorem subtree_node_lift (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (q : Path) (hq : q ∈ nodePaths (subtreeShape S p)) : p ++ q ∈ nodePaths S := by
  obtain ⟨A, B, hAB, _, _, _, _⟩ := subtree_prune_block S p hp
  rw [hAB]
  exact List.mem_append_left B (List.mem_append_right A (List.mem_map.mpr ⟨q, hq, rfl⟩))

def pathCoordinate (S : GapShape) (p : Path) (hp : p ∈ nonrootPaths S) : Fin (S.size - 1) :=
  ⟨(nonrootPaths S).idxOf p, by
    rw [← nonrootPaths_length]
    exact List.idxOf_lt_length_iff.mpr hp⟩

theorem coordinatePath_pathCoordinate (S : GapShape) (p : Path) (hp : p ∈ nonrootPaths S) :
    coordinatePath S (pathCoordinate S p hp) = p := by
  simp only [coordinatePath, pathCoordinate, List.get_eq_getElem, List.getElem_idxOf]

theorem ratioAt_pathCoordinate (S : GapShape) (p : Path) (hp : p ∈ nonrootPaths S)
    (t : Fin (S.size - 1) → ℝ) : ratioAt S t p = t (pathCoordinate S p hp) := by
  simp only [ratioAt, dite_eq_left hp, pathCoordinate]

theorem external_path_nonroot (S : GapShape) (p : Path)
    (j : Fin ((prune S p).size - 1)) : coordinatePath (prune S p) j ∈ nonrootPaths S := by
  have h := (nonrootPaths_mem_iff (prune S p) _).mp (coordinatePath_mem _ j)
  exact (nonrootPaths_mem_iff S _).mpr ⟨((mem_nodePaths_prune S p _).mp h.1).1, h.2⟩

def externalCoordinate (S : GapShape) (p : Path) (j : Fin ((prune S p).size - 1)) :
    Fin (S.size - 1) := pathCoordinate S (coordinatePath (prune S p) j) (external_path_nonroot S p j)

theorem internal_path_nonroot (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (j : Fin ((subtreeShape S p).size - 1)) :
    p ++ coordinatePath (subtreeShape S p) j ∈ nonrootPaths S := by
  have h := (nonrootPaths_mem_iff (subtreeShape S p) _).mp (coordinatePath_mem _ j)
  apply (nonrootPaths_mem_iff S _).mpr
  exact ⟨subtree_node_lift S p hp _ h.1, fun he => h.2 (List.append_eq_nil_iff.mp he).2⟩

def internalCoordinate (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (j : Fin ((subtreeShape S p).size - 1)) : Fin (S.size - 1) :=
  pathCoordinate S (p ++ coordinatePath (subtreeShape S p) j) (internal_path_nonroot S p hp j)

def externalParameters (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ) :
    Fin ((prune S p).size - 1) → ℝ := fun j => ratioAt S t (coordinatePath (prune S p) j)

def internalParameters (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ) :
    Fin ((subtreeShape S p).size - 1) → ℝ :=
  fun j => ratioAt S t (p ++ coordinatePath (subtreeShape S p) j)

theorem externalParameters_literal (S : GapShape) (p : Path)
    (t : Fin (S.size - 1) → ℝ) (j : Fin ((prune S p).size - 1)) :
    externalParameters S p t j = t (externalCoordinate S p j) :=
  ratioAt_pathCoordinate S _ (external_path_nonroot S p j) t

theorem internalParameters_literal (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (t : Fin (S.size - 1) → ℝ) (j : Fin ((subtreeShape S p).size - 1)) :
    internalParameters S p t j = t (internalCoordinate S p hp j) :=
  ratioAt_pathCoordinate S _ (internal_path_nonroot S p hp j) t

theorem externalCoordinate_path (S : GapShape) (p : Path) (j : Fin ((prune S p).size - 1)) :
    coordinatePath S (externalCoordinate S p j) = coordinatePath (prune S p) j :=
  coordinatePath_pathCoordinate S _ (external_path_nonroot S p j)

theorem internalCoordinate_path (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (j : Fin ((subtreeShape S p).size - 1)) :
    coordinatePath S (internalCoordinate S p hp j) = p ++ coordinatePath (subtreeShape S p) j :=
  coordinatePath_pathCoordinate S _ (internal_path_nonroot S p hp j)

theorem externalCoordinate_injective (S : GapShape) (p : Path) :
    Function.Injective (externalCoordinate S p) := by
  intro i j he
  apply coordinatePath_injective (prune S p)
  simpa only [externalCoordinate_path] using congrArg (coordinatePath S) he

theorem internalCoordinate_injective (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    Function.Injective (internalCoordinate S p hp) := by
  intro i j he
  apply coordinatePath_injective (subtreeShape S p)
  have h := congrArg (coordinatePath S) he
  simp only [internalCoordinate_path] at h
  exact List.append_cancel_left h

def sampleParameters (S : GapShape) (x : Path → ℝ) : Fin (S.size - 1) → ℝ :=
  fun j => x (coordinatePath S j)

theorem ratioAt_sampleParameters (S : GapShape) (x : Path → ℝ) (hx : x [] = 1)
    (q : Path) (hq : q ∈ nodePaths S) : ratioAt S (sampleParameters S x) q = x q := by
  by_cases he : q = []
  · subst q
    rw [ratioAt_empty, hx]
  · have hn := (nonrootPaths_mem_iff S q).mpr ⟨hq, he⟩
    rw [ratioAt_pathCoordinate S q hn]
    change x (coordinatePath S (pathCoordinate S q hn)) = x q
    rw [coordinatePath_pathCoordinate]

theorem rootChart_sampleParameters (S : GapShape) (x : Path → ℝ) (hx : x [] = 1) :
    rootChart S (sampleParameters S x) = realize S x := by
  unfold rootChart
  exact realize_congr S _ _ (ratioAt_sampleParameters S x hx)

def resetRatios (x : Path → ℝ) (p : Path) (q : Path) : ℝ :=
  if q = [] then 1 else x (p ++ q)

theorem descendantWeight_resetRatios (x : Path → ℝ) (p w q : Path) :
    descendantWeight (resetRatios x p) w q = descendantWeight x (p ++ w) q := by
  induction q generalizing w with
  | nil => rfl
  | cons b q ih =>
    simp only [descendantWeight, ih]
    have hn : w ++ [b] ≠ [] := by simp
    simp only [resetRatios, ite_eq_right hn, List.append_assoc]

theorem pathWeight_resetRatios (x : Path → ℝ) (p q : Path) :
    pathWeight (resetRatios x p) q = descendantWeight x p q := by
  rw [pathWeight_root_mul, descendantWeight_resetRatios]
  simp [resetRatios]

theorem externalChart_realize (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ) :
    rootChart (prune S p) (externalParameters S p t) = realize (prune S p) (ratioAt S t) :=
  rootChart_sampleParameters (prune S p) (ratioAt S t) (ratioAt_empty S t)

theorem internalParameters_sample (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ) :
    internalParameters S p t = sampleParameters (subtreeShape S p) (resetRatios (ratioAt S t) p) := by
  funext j
  have hn := ((nonrootPaths_mem_iff (subtreeShape S p) _).mp (coordinatePath_mem _ j)).2
  simp only [internalParameters, sampleParameters, resetRatios, ite_eq_right hn]

theorem internalChart_realize (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ) :
    rootChart (subtreeShape S p) (internalParameters S p t) =
      realize (subtreeShape S p) (resetRatios (ratioAt S t) p) := by
  rw [internalParameters_sample]
  exact rootChart_sampleParameters _ _ (by simp [resetRatios])

theorem internalChart_rawGaps (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ) :
    (rootChart (subtreeShape S p) (internalParameters S p t)).rawGaps =
      (nodePaths (subtreeShape S p)).map (descendantWeight (ratioAt S t) p) := by
  rw [internalChart_realize, realize_rawGaps]
  exact List.map_congr_left (fun q _ => pathWeight_resetRatios (ratioAt S t) p q)

theorem subtree_raw_factor (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ) :
    (nodePaths (subtreeShape S p)).map (fun q => pathWeight (ratioAt S t) (p ++ q)) =
      (rootChart (subtreeShape S p) (internalParameters S p t)).rawGaps.map
        (pathWeight (ratioAt S t) p * ·) := by
  rw [internalChart_rawGaps]
  simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left (fun q _ => pathWeight_append (ratioAt S t) p q)

/-- The same literal parent and child raw gap lists, with the child block
scaled by its actual path monomial. The prefix length is the real inorder
subtreeStart; no desired factorization is an input. -/
theorem prune_raw_decomposition (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (t : Fin (S.size - 1) → ℝ) : ∃ A B : List ℝ,
      (rootChart S t).rawGaps = A ++
        (rootChart (subtreeShape S p) (internalParameters S p t)).rawGaps.map
          (pathWeight (ratioAt S t) p * ·) ++ B ∧
      (rootChart (prune S p) (externalParameters S p t)).rawGaps = A ++ B ∧
      A.length = subtreeStart S p := by
  obtain ⟨A, B, hAB, he, hlen, _, _⟩ := subtree_prune_block S p hp
  refine ⟨A.map (pathWeight (ratioAt S t)), B.map (pathWeight (ratioAt S t)), ?_, ?_, ?_⟩
  · rw [rootChart_rawGaps, hAB]
    simp only [List.map_append, List.map_map, Function.comp_def]
    rw [subtree_raw_factor]
  · rw [externalChart_realize, realize_rawGaps, he, List.map_append]
  · simpa only [List.length_map] using hlen

theorem sum_scaled_list (a : ℝ) (L : List ℝ) : (L.map (a * ·)).sum = a * L.sum := by
  simpa using List.sum_map_mul_left L id a

theorem normalizer_prune_factor (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (t : Fin (S.size - 1) → ℝ) :
    normalizer S t = normalizer (prune S p) (externalParameters S p t) +
      pathWeight (ratioAt S t) p * normalizer (subtreeShape S p) (internalParameters S p t) := by
  obtain ⟨A, B, hAB, he, _⟩ := prune_raw_decomposition S p hp t
  simp only [normalizer, hAB, he, List.sum_append, sum_scaled_list]
  ring

theorem pathWeight_parent_ratio (x : Path → ℝ) (p : Path) (hne : p ≠ []) :
    pathWeight x p = pathWeight x p.dropLast * x p := by
  have he := List.dropLast_append_getLast hne
  calc
    _ = pathWeight x (p.dropLast ++ [p.getLast hne]) := congrArg (pathWeight x) he.symm
    _ = pathWeight x p.dropLast * x (p.dropLast ++ [p.getLast hne]) := by
      rw [pathWeight_append]
      simp only [descendantWeight, mul_one]
    _ = _ := by rw [he]

def radialCoordinate (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    Fin (S.size - 1) := pathCoordinate S p ((nonrootPaths_mem_iff S p).mpr ⟨hp, hne⟩)

def parentMonomial (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ) : ℝ :=
  pathWeight (ratioAt S t) p.dropLast

theorem radialCoordinate_path (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    coordinatePath S (radialCoordinate S p hp hne) = p :=
  coordinatePath_pathCoordinate S p ((nonrootPaths_mem_iff S p).mpr ⟨hp, hne⟩)

theorem pathWeight_radial_factor (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) :
    pathWeight (ratioAt S t) p = parentMonomial S p t * t (radialCoordinate S p hp hne) := by
  rw [pathWeight_parent_ratio _ _ hne,
    ratioAt_pathCoordinate S p ((nonrootPaths_mem_iff S p).mpr ⟨hp, hne⟩)]
  rfl

theorem normalizer_prune_radial (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) :
    normalizer S t = normalizer (prune S p) (externalParameters S p t) +
      t (radialCoordinate S p hp hne) * parentMonomial S p t *
        normalizer (subtreeShape S p) (internalParameters S p t) := by
  rw [normalizer_prune_factor S p hp t, pathWeight_radial_factor S p hp hne t]
  ring

theorem normalizer_prune_face (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) (ht : t (radialCoordinate S p hp hne) = 0) :
    normalizer S t = normalizer (prune S p) (externalParameters S p t) := by
  rw [normalizer_prune_radial S p hp hne t, ht]
  ring

def collapsePosition (start count k : ℕ) : ℕ := min k start + (k - (start + count))

theorem collapsePosition_left (start count k : ℕ) (hk : k ≤ start) :
    collapsePosition start count k = k := by
  simp only [collapsePosition, Nat.min_eq_left hk]
  omega

theorem collapsePosition_middle (start count k : ℕ) (hlo : start ≤ k) (hhi : k ≤ start + count) :
    collapsePosition start count k = start := by
  simp only [collapsePosition, Nat.min_eq_right hlo]
  omega

theorem collapsePosition_sub (start count k : ℕ) :
    collapsePosition start count k - start = k - start - count := by
  by_cases hk : k ≤ start
  · rw [collapsePosition_left start count k hk]
    omega
  · simp only [collapsePosition, Nat.min_eq_right (show start ≤ k by omega)]
    omega

theorem collapsePosition_bound (start count total k : ℕ)
    (hblock : start + count ≤ total) (hk : k ≤ total) :
    collapsePosition start count k ≤ total - count := by
  by_cases hs : k ≤ start
  · rw [collapsePosition_left start count k hs]
    omega
  · simp only [collapsePosition, Nat.min_eq_right (show start ≤ k by omega)]
    omega

theorem take_sum_collapse_zero (A B : List ℝ) (count k : ℕ) :
    ((A ++ List.replicate count 0 ++ B).take k).sum =
      ((A ++ B).take (collapsePosition A.length count k)).sum := by
  have hleft : ((A ++ List.replicate count 0 ++ B).take k).sum =
      (A.take k).sum + (B.take (k - A.length - count)).sum := by
    simp [List.append_assoc, List.take_append, List.sum_append]
  rw [hleft, List.take_append, List.sum_append, collapsePosition_sub]
  congr 1
  by_cases hk : k ≤ A.length
  · rw [collapsePosition_left _ _ _ hk]
  · have ha : A.length ≤ k := by omega
    have hc : A.length ≤ collapsePosition A.length count k := by
      simp only [collapsePosition, Nat.min_eq_right ha]
      omega
    rw [List.take_of_length_le ha, List.take_of_length_le hc]

theorem map_zero_list (L : List ℝ) : L.map (fun _ => (0 : ℝ)) = List.replicate L.length 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih, List.replicate_succ]

/-- The exact zero block in the actual normalized gap list and the actual
pruned exterior gap list on the radial face. -/
theorem prune_normalized_face (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) (ht : t (radialCoordinate S p hp hne) = 0) : ∃ A B : List ℝ,
      (rootChart S t).normalizedGaps = A ++ List.replicate (subtreeShape S p).size 0 ++ B ∧
      (rootChart (prune S p) (externalParameters S p t)).normalizedGaps = A ++ B ∧
      A.length = subtreeStart S p := by
  obtain ⟨A, B, hAB, he, hlen⟩ := prune_raw_decomposition S p hp t
  have hw : pathWeight (ratioAt S t) p = 0 := by
    rw [pathWeight_radial_factor S p hp hne t, ht, mul_zero]
  refine ⟨A.map (· / normalizer S t), B.map (· / normalizer S t), ?_, ?_, ?_⟩
  · change (rootChart S t).rawGaps.map (· / normalizer S t) = _
    rw [hAB]
    simp only [List.map_append, List.map_map, Function.comp_def, hw, zero_mul, zero_div]
    rw [map_zero_list, rawGaps_length, rootChart_shape]
  · change (rootChart (prune S p) (externalParameters S p t)).rawGaps.map
        (· / normalizer (prune S p) (externalParameters S p t)) = _
    rw [he, ← normalizer_prune_face S p hp hne t ht, List.map_append]
  · simpa only [List.length_map] using hlen

def contractPointIndex (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (k : PointIndex S) : PointIndex (prune S p) :=
  ⟨collapsePosition (subtreeStart S p) (subtreeShape S p).size k.val, by
    have hS := shape_pos_of_nodePath S p hp
    have hE := prune_pos_of_nonroot S p hS hne
    have hb : subtreeStart S p + (subtreeShape S p).size ≤ S.size := subtreeStart_end_le S p hp
    have hk : k.val ≤ S.size := by have h := k.isLt; omega
    have hc := collapsePosition_bound (subtreeStart S p) (subtreeShape S p).size S.size k.val hb hk
    have hs := prune_size_eq_sub S p
    omega⟩

def internalPointIndex (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (a : PointIndex (subtreeShape S p)) : PointIndex S :=
  ⟨subtreeStart S p + a.val, by
    have hS := shape_pos_of_nodePath S p hp
    have hT := subtreeGapCount_pos S p hp
    have he := subtreeStart_end_le S p hp
    have h := a.isLt
    dsimp only [CartesianSubtreeIncidence20261005.subtreeGapCount] at hT he
    omega⟩

theorem internalPointIndex_injective (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    Function.Injective (internalPointIndex S p hp) := by
  intro a b he
  apply Fin.ext
  have h := congrArg Fin.val he
  change subtreeStart S p + a.val = subtreeStart S p + b.val at h
  omega

theorem actual_point_prune_face (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) (ht : t (radialCoordinate S p hp hne) = 0) (k : PointIndex S) :
    fullOrderedPoint S (shape_pos_of_nodePath S p hp) t k =
      fullOrderedPoint (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
        (externalParameters S p t) (contractPointIndex S p hp hne k) := by
  obtain ⟨A, B, hAB, he, hlen⟩ := prune_normalized_face S p hp hne t ht
  rw [fullOrderedPoint_eq_take_sum, fullOrderedPoint_eq_take_sum, hAB, he]
  change ((A ++ List.replicate (subtreeShape S p).size 0 ++ B).take k.val).sum =
    ((A ++ B).take (collapsePosition (subtreeStart S p) (subtreeShape S p).size k.val)).sum
  rw [← hlen]
  exact take_sum_collapse_zero A B _ _

theorem contract_internal_points (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (a b : PointIndex (subtreeShape S p)) :
    contractPointIndex S p hp hne (internalPointIndex S p hp a) =
      contractPointIndex S p hp hne (internalPointIndex S p hp b) := by
  have hT := subtreeGapCount_pos S p hp
  dsimp only [CartesianSubtreeIncidence20261005.subtreeGapCount] at hT
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  change collapsePosition (subtreeStart S p) (subtreeShape S p).size (subtreeStart S p + a.val) =
    collapsePosition (subtreeStart S p) (subtreeShape S p).size (subtreeStart S p + b.val)
  rw [collapsePosition_middle _ _ _ (by omega) (by omega),
    collapsePosition_middle _ _ _ (by omega) (by omega)]

theorem actual_internal_points_collide_face (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (t : Fin (S.size - 1) → ℝ) (ht : t (radialCoordinate S p hp hne) = 0)
    (a b : PointIndex (subtreeShape S p)) :
    fullOrderedPoint S (shape_pos_of_nodePath S p hp) t (internalPointIndex S p hp a) =
      fullOrderedPoint S (shape_pos_of_nodePath S p hp) t (internalPointIndex S p hp b) := by
  rw [actual_point_prune_face S p hp hne t ht, actual_point_prune_face S p hp hne t ht,
    contract_internal_points S p hp hne a b]

theorem internalPointIndex_range (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (k : PointIndex S) :
    (∃ a : PointIndex (subtreeShape S p), internalPointIndex S p hp a = k) ↔
      subtreeStart S p ≤ k.val ∧ k.val ≤ subtreeStart S p + (subtreeShape S p).size := by
  have hT := subtreeGapCount_pos S p hp
  dsimp only [CartesianSubtreeIncidence20261005.subtreeGapCount] at hT
  constructor
  · rintro ⟨a, rfl⟩
    have ha := a.isLt
    change subtreeStart S p ≤ subtreeStart S p + a.val ∧
      subtreeStart S p + a.val ≤ subtreeStart S p + (subtreeShape S p).size
    omega
  · rintro ⟨hlo, hhi⟩
    let a : PointIndex (subtreeShape S p) := ⟨k.val - subtreeStart S p, by omega⟩
    refine ⟨a, Fin.ext ?_⟩
    change subtreeStart S p + (k.val - subtreeStart S p) = k.val
    omega

theorem externalParameters_bounds (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) : ∀ j, 0 ≤ externalParameters S p t j ∧ externalParameters S p t j ≤ 1 := by
  intro j
  rw [externalParameters_literal]
  exact ht _

theorem internalParameters_bounds (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    ∀ j, 0 ≤ internalParameters S p t j ∧ internalParameters S p t j ≤ 1 := by
  intro j
  rw [internalParameters_literal S p hp]
  exact ht _

theorem internalParameters_openCube (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    ∀ j, 0 < internalParameters S p t j ∧ internalParameters S p t j < 1 := by
  intro j
  rw [internalParameters_literal S p hp]
  exact ht _

theorem externalParameters_openCube (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) :
    ∀ j, 0 < externalParameters S p t j ∧ externalParameters S p t j < 1 := by
  intro j
  rw [externalParameters_literal]
  exact ht _

theorem take_sum_inside_block (A M B : List ℝ) (k : ℕ) (hk : k ≤ M.length) :
    ((A ++ M ++ B).take (A.length + k)).sum = A.sum + (M.take k).sum := by
  rw [List.append_assoc, List.take_length_add_append, List.sum_append,
    List.take_append_of_le_length hk]

theorem take_sum_inside_block_difference (A M B : List ℝ) (i j : ℕ)
    (hi : i ≤ M.length) (hj : j ≤ M.length) :
    ((A ++ M ++ B).take (A.length + j)).sum -
        ((A ++ M ++ B).take (A.length + i)).sum = (M.take j).sum - (M.take i).sum := by
  rw [take_sum_inside_block A M B i hi, take_sum_inside_block A M B j hj]
  ring

theorem sum_div_list (L : List ℝ) (d : ℝ) : (L.map (· / d)).sum = L.sum / d := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

theorem actual_point_eq_raw_take (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (a : PointIndex S) :
    fullOrderedPoint S hS t a = ((rootChart S t).rawGaps.take a.val).sum / normalizer S t := by
  rw [fullOrderedPoint_eq_take_sum]
  change (((rootChart S t).rawGaps.map (· / normalizer S t)).take a.val).sum = _
  rw [← List.map_take, sum_div_list]

def collisionLambda (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ) : ℝ :=
  parentMonomial S p t * normalizer (subtreeShape S p) (internalParameters S p t) / normalizer S t

/-- Actual parent point differences on the whole subtree interval equal
the true internal normalized point differences times radial ratio*lambda.
Closed-cube hypotheses guarantee the two genuine normalizers are nonzero;
no positive-unit claim for lambda on deeper closed faces is made. -/
theorem actual_internal_distance_factor (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
    (a b : PointIndex (subtreeShape S p)) :
    fullOrderedPoint S (shape_pos_of_nodePath S p hp) t (internalPointIndex S p hp b) -
        fullOrderedPoint S (shape_pos_of_nodePath S p hp) t (internalPointIndex S p hp a) =
      t (radialCoordinate S p hp hne) * collisionLambda S p t *
        (fullOrderedPoint (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
            (internalParameters S p t) b -
          fullOrderedPoint (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
            (internalParameters S p t) a) := by
  have hT := subtreeGapCount_pos S p hp
  dsimp only [CartesianSubtreeIncidence20261005.subtreeGapCount] at hT
  have hd : normalizer S t ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (actual_normalizer_bounds S (shape_pos_of_nodePath S p hp) t ht).1).ne'
  have hi : normalizer (subtreeShape S p) (internalParameters S p t) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (actual_normalizer_bounds (subtreeShape S p) hT _
      (internalParameters_bounds S p hp t ht)).1).ne'
  obtain ⟨A, B, hAB, _, hlen⟩ := prune_raw_decomposition S p hp t
  let M := (rootChart (subtreeShape S p) (internalParameters S p t)).rawGaps
  have hM : M.length = (subtreeShape S p).size := by
    dsimp only [M]
    rw [rawGaps_length, rootChart_shape]
  have ha : a.val ≤ M.length := by rw [hM]; have h := a.isLt; omega
  have hb : b.val ≤ M.length := by rw [hM]; have h := b.isLt; omega
  rw [actual_point_eq_raw_take, actual_point_eq_raw_take,
    actual_point_eq_raw_take, actual_point_eq_raw_take]
  change ((rootChart S t).rawGaps.take (subtreeStart S p + b.val)).sum / normalizer S t -
      ((rootChart S t).rawGaps.take (subtreeStart S p + a.val)).sum / normalizer S t =
    t (radialCoordinate S p hp hne) * collisionLambda S p t *
      ((M.take b.val).sum / normalizer (subtreeShape S p) (internalParameters S p t) -
        (M.take a.val).sum / normalizer (subtreeShape S p) (internalParameters S p t))
  rw [← sub_div, hAB, ← hlen,
    take_sum_inside_block_difference A (M.map (pathWeight (ratioAt S t) p * ·)) B a.val b.val
      (by simpa only [List.length_map] using ha) (by simpa only [List.length_map] using hb),
    ← List.map_take, ← List.map_take, sum_scaled_list, sum_scaled_list,
    pathWeight_radial_factor S p hp hne t]
  unfold collisionLambda
  field_simp [hd, hi]

theorem ratioAt_pos (S : GapShape) (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i) :
    ∀ q, 0 < ratioAt S t q := by
  intro q
  unfold ratioAt
  split
  · exact ht _
  · exact zero_lt_one

theorem pathWeight_pos (x : Path → ℝ) (hx : ∀ q, 0 < x q) (p : Path) : 0 < pathWeight x p := by
  induction p generalizing x with
  | nil => exact hx []
  | cons b p ih => exact mul_pos (hx []) (ih _ (fun q => hx (b :: q)))

theorem collisionLambda_pos_openCube (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) : 0 < collisionLambda S p t := by
  have hT := subtreeGapCount_pos S p hp
  have ht' : ∀ i, 0 ≤ t i ∧ t i ≤ 1 := fun i => ⟨(ht i).1.le, (ht i).2.le⟩
  have hparent : 0 < parentMonomial S p t := pathWeight_pos (ratioAt S t)
    (ratioAt_pos S t (fun i => (ht i).1)) p.dropLast
  have hD : 0 < normalizer S t := lt_of_lt_of_le zero_lt_one
    (actual_normalizer_bounds S (shape_pos_of_nodePath S p hp) t ht').1
  have hI : 0 < normalizer (subtreeShape S p) (internalParameters S p t) := lt_of_lt_of_le zero_lt_one
    (actual_normalizer_bounds (subtreeShape S p) hT _ (internalParameters_bounds S p hp t ht')).1
  exact div_pos (mul_pos hparent hI) hD

theorem descendant_node_iff (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (q : Path) :
    (q ∈ nodePaths S ∧ Prefix p q) ↔
      ∃ r ∈ nodePaths (subtreeShape S p), q = p ++ r := by
  obtain ⟨A, B, hAB, _, _, hA, hB⟩ := subtree_prune_block S p hp
  constructor
  · rintro ⟨hq, hpre⟩
    rw [hAB] at hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact False.elim (hA q hq hpre)
      · obtain ⟨r, hr, he⟩ := List.mem_map.mp hq
        exact ⟨r, hr, he.symm⟩
    · exact False.elim (hB q hq hpre)
  · rintro ⟨r, hr, rfl⟩
    exact ⟨subtree_node_lift S p hp r hr, ⟨r, rfl⟩⟩

theorem ratio_coordinate_partition (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (i : Fin (S.size - 1)) :
    i = radialCoordinate S p hp hne ∨
      (∃ j, i = externalCoordinate S p j) ∨ (∃ j, i = internalCoordinate S p hp j) := by
  let q := coordinatePath S i
  have hq := (nonrootPaths_mem_iff S q).mp (coordinatePath_mem S i)
  by_cases hpre : Prefix p q
  · obtain ⟨r, hr, he⟩ := (descendant_node_iff S p hp q).mp ⟨hq.1, hpre⟩
    by_cases hnil : r = []
    · left
      apply coordinatePath_injective S
      simpa only [radialCoordinate_path, hnil, List.append_nil] using he
    · right; right
      let j := pathCoordinate (subtreeShape S p) r
        ((nonrootPaths_mem_iff _ _).mpr ⟨hr, hnil⟩)
      refine ⟨j, coordinatePath_injective S ?_⟩
      rw [internalCoordinate_path]
      change q = p ++ coordinatePath (subtreeShape S p) j
      rw [coordinatePath_pathCoordinate]
      exact he
  · right; left
    have he : q ∈ nonrootPaths (prune S p) := (nonrootPaths_mem_iff _ _).mpr
      ⟨(mem_nodePaths_prune S p q).mpr ⟨hq.1, hpre⟩, hq.2⟩
    let j := pathCoordinate (prune S p) q he
    refine ⟨j, coordinatePath_injective S ?_⟩
    rw [externalCoordinate_path]
    exact (coordinatePath_pathCoordinate (prune S p) q he).symm

theorem external_radial_disjoint (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (j : Fin ((prune S p).size - 1)) :
    externalCoordinate S p j ≠ radialCoordinate S p hp hne := by
  intro he
  have h := congrArg (coordinatePath S) he
  simp only [externalCoordinate_path, radialCoordinate_path] at h
  have hn := ((mem_nodePaths_prune S p _).mp
    ((nonrootPaths_mem_iff _ _).mp (coordinatePath_mem _ j)).1).2
  rw [h] at hn
  exact hn ⟨[], by simp⟩

theorem internal_radial_disjoint (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (j : Fin ((subtreeShape S p).size - 1)) :
    internalCoordinate S p hp j ≠ radialCoordinate S p hp hne := by
  intro he
  have h := congrArg (coordinatePath S) he
  simp only [internalCoordinate_path, radialCoordinate_path] at h
  have hn := ((nonrootPaths_mem_iff _ _).mp (coordinatePath_mem _ j)).2
  have h' : coordinatePath (subtreeShape S p) j = [] := by
    apply List.append_cancel_left (as := p)
    simpa only [List.append_nil] using h
  exact hn h'

theorem external_internal_disjoint (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (j : Fin ((prune S p).size - 1)) (k : Fin ((subtreeShape S p).size - 1)) :
    externalCoordinate S p j ≠ internalCoordinate S p hp k := by
  intro he
  have h := congrArg (coordinatePath S) he
  simp only [externalCoordinate_path, internalCoordinate_path] at h
  have hn := ((mem_nodePaths_prune S p _).mp
    ((nonrootPaths_mem_iff _ _).mp (coordinatePath_mem _ j)).1).2
  rw [h] at hn
  exact hn ⟨coordinatePath (subtreeShape S p) k, rfl⟩

theorem ratio_dimension_split (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    S.size - 1 = ((prune S p).size - 1) + 1 + ((subtreeShape S p).size - 1) := by
  have hS := shape_pos_of_nodePath S p hp
  have hE := prune_pos_of_nonroot S p hS hne
  have hT := subtree_pos_of_nodePath S p hp
  have he := prune_size S p
  omega

theorem pathWeight_pos_of_prefix (x : Path → ℝ) (p : Path)
    (hx : ∀ q, Prefix q p → 0 < x q) : 0 < pathWeight x p := by
  induction p generalizing x with
  | nil => exact hx [] (prefix_nil [])
  | cons b p ih =>
    apply mul_pos (hx [] (prefix_nil _))
    apply ih
    intro q hq
    exact hx (b :: q) ((prefix_cons b b q p).mpr ⟨rfl, hq⟩)

theorem parentMonomial_pos_transverse (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, i ≠ radialCoordinate S p hp hne → 0 < t i) : 0 < parentMonomial S p t := by
  apply pathWeight_pos_of_prefix
  intro q hq
  have hqp : Prefix q p := by
    obtain ⟨r, hr⟩ := hq
    refine ⟨r ++ [p.getLast hne], ?_⟩
    rw [← List.append_assoc, ← hr, List.dropLast_append_getLast hne]
  have hqnode := nodePaths_prefix_closed S p hp q hqp
  by_cases hnil : q = []
  · subst q
    rw [ratioAt_empty]
    exact zero_lt_one
  · have hn := (nonrootPaths_mem_iff S q).mpr ⟨hqnode, hnil⟩
    rw [ratioAt_pathCoordinate S q hn]
    apply ht
    intro he
    have h := congrArg (coordinatePath S) he
    simp only [coordinatePath_pathCoordinate, radialCoordinate_path] at h
    have hle := prefix_length_le q p.dropLast hq
    have hlen := congrArg List.length (List.dropLast_append_getLast hne)
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    rw [h] at hle
    omega

/-- Positive also on the transverse radial face when all other actual
ratios remain positive. This does not assert positivity on the full closed cube. -/
theorem collisionLambda_pos_transverse (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (t : Fin (S.size - 1) → ℝ)
    (hclosed : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
    (ht : ∀ i, i ≠ radialCoordinate S p hp hne → 0 < t i) : 0 < collisionLambda S p t := by
  have hparent := parentMonomial_pos_transverse S p hp hne t ht
  have hD : 0 < normalizer S t := lt_of_lt_of_le zero_lt_one
    (actual_normalizer_bounds S (shape_pos_of_nodePath S p hp) t hclosed).1
  have hI : 0 < normalizer (subtreeShape S p) (internalParameters S p t) := lt_of_lt_of_le zero_lt_one
    (actual_normalizer_bounds (subtreeShape S p) (subtree_pos_of_nodePath S p hp) _
      (internalParameters_bounds S p hp t hclosed)).1
  exact div_pos (mul_pos hparent hI) hD

end
end YMEYM.CartesianGraft20261005
