import YMEYM.CartesianGraft20261005

/-! Exact finite-collar coordinates for the actual Cartesian atlas.
The parent chamber points are derived from the frozen raw gap lists.
This is a geometric identity, not an integral factorization assumption. -/
namespace YMEYM.CartesianCollar20261007
set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005

theorem take_clamp_length (M : List ℝ) (k : ℕ) :
    M.take (min k M.length) = M.take k := by
  by_cases h : k ≤ M.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_length,
      List.take_of_length_le (by omega)]

theorem take_sum_insert_scaled (A M B : List ℝ) (w : ℝ) (k : ℕ) :
    ((A ++ M.map (w * ·) ++ B).take k).sum =
      ((A ++ B).take (collapsePosition A.length M.length k)).sum +
        w * (M.take (min (k - A.length) M.length)).sum := by
  have ha : A.take (collapsePosition A.length M.length k) = A.take k := by
    by_cases hk : k ≤ A.length
    · rw [collapsePosition_left _ _ _ hk]
    · have hc : A.length ≤ collapsePosition A.length M.length k := by
        simp only [collapsePosition, Nat.min_eq_right (show A.length ≤ k by omega)]
        omega
      rw [List.take_of_length_le hc, List.take_of_length_le (by omega)]
  simp only [List.append_assoc, List.take_append, List.sum_append,
    List.length_map, ← List.map_take, sum_scaled_list,
    collapsePosition_sub, ha, take_clamp_length]
  ring

/-- The actual within-block coordinate, clamped to its two endpoints. -/
def localPointIndex (S : GapShape) (p : Path) (k : PointIndex S) :
    PointIndex (subtreeShape S p) :=
  ⟨min (k.val - subtreeStart S p) (subtreeShape S p).size, by
    have h := Nat.min_le_right (k.val - subtreeStart S p) (subtreeShape S p).size
    omega⟩

/-- Literal width of the colliding cluster in the parent normalized chart. -/
def collarWidth (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) : ℝ :=
  t (radialCoordinate S p hp hne) * collisionLambda S p t

theorem collarWidth_eq (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) :
    collarWidth S p hp hne t = pathWeight (ratioAt S t) p *
      normalizer (subtreeShape S p) (internalParameters S p t) / normalizer S t := by
  rw [pathWeight_radial_factor S p hp hne t]
  unfold collarWidth collisionLambda
  ring

theorem external_scale_eq_one_sub_width (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ []) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    normalizer (prune S p) (externalParameters S p t) / normalizer S t =
      1 - collarWidth S p hp hne t := by
  have hd : normalizer S t ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (actual_normalizer_bounds S
      (shape_pos_of_nodePath S p hp) t ht).1).ne'
  rw [collarWidth_eq]
  have hn := normalizer_prune_factor S p hp t
  field_simp [hd]
  nlinarith

/-- Every parent point is the specified affine combination of its genuine
pruned and internal points. This is valid also away from the collision face. -/
theorem actual_point_collar (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (k : PointIndex S) :
    fullOrderedPoint S (shape_pos_of_nodePath S p hp) t k =
      (1 - collarWidth S p hp hne t) *
        fullOrderedPoint (prune S p)
          (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
          (externalParameters S p t) (contractPointIndex S p hp hne k) +
      collarWidth S p hp hne t *
        fullOrderedPoint (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
          (internalParameters S p t) (localPointIndex S p k) := by
  have hd : normalizer S t ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (actual_normalizer_bounds S
      (shape_pos_of_nodePath S p hp) t ht).1).ne'
  have he : normalizer (prune S p) (externalParameters S p t) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (actual_normalizer_bounds (prune S p)
      (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) _
      (externalParameters_bounds S p t ht)).1).ne'
  have hi : normalizer (subtreeShape S p) (internalParameters S p t) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (actual_normalizer_bounds (subtreeShape S p)
      (subtree_pos_of_nodePath S p hp) _ (internalParameters_bounds S p hp t ht)).1).ne'
  rw [← external_scale_eq_one_sub_width S p hp hne t ht, collarWidth_eq,
    actual_point_eq_raw_take, actual_point_eq_raw_take, actual_point_eq_raw_take]
  obtain ⟨A, B, hAB, hE, hlen⟩ := prune_raw_decomposition S p hp t
  rw [hAB, hE, take_sum_insert_scaled]
  simp only [contractPointIndex, localPointIndex, hlen, rawGaps_length, rootChart_shape]
  field_simp [hd, he, hi]

theorem collarWidth_bounds (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    0 ≤ collarWidth S p hp hne t ∧ collarWidth S p hp hne t < 1 := by
  have hd : 0 < normalizer S t := lt_of_lt_of_le zero_lt_one
    (actual_normalizer_bounds S (shape_pos_of_nodePath S p hp) t ht).1
  have he : 0 < normalizer (prune S p) (externalParameters S p t) :=
    lt_of_lt_of_le zero_lt_one (actual_normalizer_bounds (prune S p)
      (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) _
      (externalParameters_bounds S p t ht)).1
  have hi : 0 < normalizer (subtreeShape S p) (internalParameters S p t) :=
    lt_of_lt_of_le zero_lt_one (actual_normalizer_bounds (subtreeShape S p)
      (subtree_pos_of_nodePath S p hp) _ (internalParameters_bounds S p hp t ht)).1
  have hw : 0 ≤ pathWeight (ratioAt S t) p := by
    rw [pathWeight_root_mul, ratioAt_empty, one_mul]
    exact descendantWeight_nonneg _ (ratioAt_nonneg S t (fun i => (ht i).1)) [] p
  constructor
  · rw [collarWidth_eq]
    exact div_nonneg (mul_nonneg hw hi.le) hd.le
  · have h := div_pos he hd
    rw [external_scale_eq_one_sub_width S p hp hne t ht] at h
    linarith

theorem collarWidth_pos_transverse (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) : 0 < collarWidth S p hp hne t :=
  mul_pos (ht _).1 (collisionLambda_pos_openCube S p hp t ht)

theorem collarWidth_zero_face (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (t : Fin (S.size - 1) → ℝ)
    (ht : t (radialCoordinate S p hp hne) = 0) : collarWidth S p hp hne t = 0 := by
  simp [collarWidth, ht]
end
end YMEYM.CartesianCollar20261007


