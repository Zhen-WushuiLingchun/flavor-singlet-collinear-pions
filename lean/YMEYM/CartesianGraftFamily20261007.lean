import YMEYM.CartesianGraft20261005
import Mathlib.Data.Fintype.EquivFin

/-! Genuine ordered binary-tree grafting at a leaf, its inverse subtree
pruning, and the finite chart family for a fixed contiguous collision block.
The tree and path definitions are those of the frozen Cartesian atlas. -/

namespace YMEYM.CartesianGraftFamily20261007

set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005
open scoped BigOperators

/-- Actual leaf addresses, in inorder; an e-gap tree has e+1 leaves. -/
def leafPaths : GapShape → List Path
  | .leaf => [[]]
  | .node L R => (leafPaths L).map (false :: ·) ++ (leafPaths R).map (true :: ·)

theorem leafPaths_length (S : GapShape) : (leafPaths S).length = S.size + 1 := by
  induction S with
  | leaf => rfl
  | node L R ihL ihR =>
    simp only [leafPaths, List.length_append, List.length_map, ihL, ihR, GapShape.size]
    omega

/-- Select the literal k-th leaf by its inorder position. -/
def leafAddress : (S : GapShape) → Fin (S.size + 1) → Path
  | .leaf, _ => []
  | .node L R, k =>
    if hk : k.val < L.size + 1 then
      false :: leafAddress L ⟨k.val, hk⟩
    else
      true :: leafAddress R ⟨k.val - (L.size + 1), by
        have h := k.isLt
        simp only [GapShape.size] at h
        omega⟩

theorem leafAddress_mem (S : GapShape) (k : Fin (S.size + 1)) :
    leafAddress S k ∈ leafPaths S := by
  induction S with
  | leaf => simp [leafAddress, leafPaths]
  | node L R ihL ihR =>
    simp only [leafAddress]
    split <;> simp [leafPaths, ihL, ihR]

theorem leafAddress_start (S : GapShape) (k : Fin (S.size + 1)) :
    subtreeStart S (leafAddress S k) = k.val := by
  induction S with
  | leaf => have h := k.isLt; simp only [GapShape.size] at h; simp [leafAddress, subtreeStart]; omega
  | node L R ihL ihR =>
    simp only [leafAddress]
    split
    · simp only [subtreeStart, ihL]
    · simp only [subtreeStart, ihR]
      omega

theorem leafStart_bound (S : GapShape) (p : Path) (hp : p ∈ leafPaths S) :
    subtreeStart S p < S.size + 1 := by
  induction S generalizing p with
  | leaf =>
    have he : p = [] := by simpa [leafPaths] using hp
    subst p
    simp [subtreeStart, GapShape.size]
  | node L R ihL ihR =>
    cases p with
    | nil => simp [leafPaths] at hp
    | cons b p =>
      cases b
      · have hb := ihL p (by simpa [leafPaths] using hp)
        simp only [subtreeStart, GapShape.size]
        omega
      · have hb := ihR p (by simpa [leafPaths] using hp)
        simp only [subtreeStart, GapShape.size]
        omega

theorem leafAddress_unique (S : GapShape) (p : Path) (hp : p ∈ leafPaths S)
    (k : Fin (S.size + 1)) (hk : subtreeStart S p = k.val) : leafAddress S k = p := by
  induction S generalizing p with
  | leaf =>
    have he : p = [] := by simpa [leafPaths] using hp
    subst p
    rfl
  | node L R ihL ihR =>
    cases p with
    | nil => simp [leafPaths] at hp
    | cons b p =>
      cases b
      · have hpL : p ∈ leafPaths L := by simpa [leafPaths] using hp
        have hb := leafStart_bound L p hpL
        have hcond : k.val < L.size + 1 := by simp only [subtreeStart] at hk; omega
        simp only [leafAddress, dite_eq_left hcond]
        congr 1
        exact ihL p hpL ⟨k.val, hcond⟩ (by simpa only [subtreeStart] using hk)
      · have hpR : p ∈ leafPaths R := by simpa [leafPaths] using hp
        have hcond : ¬ k.val < L.size + 1 := by simp only [subtreeStart] at hk; omega
        simp only [leafAddress, dite_eq_right hcond]
        congr 1
        apply ihR p hpR
        change subtreeStart R p = k.val - (L.size + 1)
        simp only [subtreeStart] at hk
        omega

theorem leafPath_nonempty (S : GapShape) (hS : 0 < S.size)
    (p : Path) (hp : p ∈ leafPaths S) : p ≠ [] := by
  intro he
  subst p
  cases S with
  | leaf => simp [GapShape.size] at hS
  | node L R => simp [leafPaths] at hp

/-- Replace a genuine external leaf by the internal ordered tree. -/
def graft : GapShape → Path → GapShape → GapShape
  | _, [], T => T
  | .leaf, _ :: _, _ => .leaf
  | .node L R, false :: p, T => .node (graft L p T) R
  | .node L R, true :: p, T => .node L (graft R p T)

theorem graft_size (E : GapShape) (p : Path) (hp : p ∈ leafPaths E) (T : GapShape) :
    (graft E p T).size = E.size + T.size := by
  induction E generalizing p with
  | leaf =>
    have he : p = [] := by simpa [leafPaths] using hp
    subst p
    simp [graft, GapShape.size]
  | node L R ihL ihR =>
    cases p with
    | nil => simp [leafPaths] at hp
    | cons b p =>
      cases b
      · have hi := ihL p (by simpa [leafPaths] using hp)
        simp only [graft, GapShape.size, hi]
        omega
      · have hi := ihR p (by simpa [leafPaths] using hp)
        simp only [graft, GapShape.size, hi]
        omega

theorem subtree_graft (E : GapShape) (p : Path) (hp : p ∈ leafPaths E) (T : GapShape) :
    subtreeShape (graft E p T) p = T := by
  induction E generalizing p with
  | leaf =>
    have he : p = [] := by simpa [leafPaths] using hp
    subst p
    cases T <;> rfl
  | node L R ihL ihR =>
    cases p with
    | nil => simp [leafPaths] at hp
    | cons b p =>
      cases b
      · exact ihL p (by simpa [leafPaths] using hp)
      · exact ihR p (by simpa [leafPaths] using hp)

theorem prune_graft (E : GapShape) (p : Path) (hp : p ∈ leafPaths E) (T : GapShape) :
    prune (graft E p T) p = E := by
  induction E generalizing p with
  | leaf =>
    have he : p = [] := by simpa [leafPaths] using hp
    subst p
    cases T <;> rfl
  | node L R ihL ihR =>
    cases p with
    | nil => simp [leafPaths] at hp
    | cons b p =>
      cases b
      · simp only [graft, prune]
        rw [ihL p (by simpa [leafPaths] using hp)]
      · simp only [graft, prune]
        rw [ihR p (by simpa [leafPaths] using hp)]

theorem graft_prune_subtree (S : GapShape) (p : Path) :
    graft (prune S p) p (subtreeShape S p) = S := by
  induction S generalizing p with
  | leaf => cases p <;> rfl
  | node L R ihL ihR =>
    cases p with
    | nil => rfl
    | cons b p => cases b <;> simp [graft, prune, subtreeShape, ihL, ihR]

theorem graft_nodePath (E : GapShape) (p : Path) (hp : p ∈ leafPaths E)
    (T : GapShape) (hT : 0 < T.size) : p ∈ nodePaths (graft E p T) := by
  induction E generalizing p with
  | leaf =>
    have he : p = [] := by simpa [leafPaths] using hp
    subst p
    cases T with
    | leaf => simp [GapShape.size] at hT
    | node L R => simp [graft, nodePaths]
  | node L R ihL ihR =>
    cases p with
    | nil => simp [leafPaths] at hp
    | cons b p =>
      cases b
      · have hi := ihL p (by simpa [leafPaths] using hp)
        simpa [graft, nodePaths] using hi
      · have hi := ihR p (by simpa [leafPaths] using hp)
        simpa [graft, nodePaths] using hi

theorem prune_leafPath (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    p ∈ leafPaths (prune S p) := by
  induction S generalizing p with
  | leaf => simp [nodePaths] at hp
  | node L R ihL ihR =>
    cases p with
    | nil => simp [prune, leafPaths]
    | cons b p =>
      cases b
      · have hi := ihL p (by simpa [nodePaths] using hp)
        simpa [prune, leafPaths] using hi
      · have hi := ihR p (by simpa [nodePaths] using hp)
        simpa [prune, leafPaths] using hi

theorem subtreeStart_prune (S : GapShape) (p : Path) :
    subtreeStart (prune S p) p = subtreeStart S p := by
  induction S generalizing p with
  | leaf => cases p <;> rfl
  | node L R ihL ihR =>
    cases p with
    | nil => rfl
    | cons b p => cases b <;> simp [prune, subtreeStart, ihL, ihR]

theorem subtreeStart_graft (E : GapShape) (p : Path) (T : GapShape) :
    subtreeStart (graft E p T) p = subtreeStart E p := by
  induction E generalizing p with
  | leaf => cases p <;> cases T <;> rfl
  | node L R ihL ihR =>
    cases p with
    | nil => cases T <;> rfl
    | cons b p => cases b <;> simp [graft, subtreeStart, ihL, ihR]

/-- The actual tree shapes of exactly g gaps, without a surrogate index. -/
abbrev ShapeFamily (g : ℕ) := {S : GapShape // S.size = g}

instance shapeFamilyFintype (g : ℕ) : Fintype (ShapeFamily g) :=
  Fintype.ofFinset (shapesOfGapCount g).toFinset (by
    intro S
    simp only [List.mem_toFinset, shapesOfGapCount, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      exact shape_mem_candidateShapes g S h.le)

/-- All parent-tree facets with the specified actual contiguous block.
The nonroot condition and positive size inputs exclude the entire interval. -/
abbrev ActualFacetFamily (e h : ℕ) (k : Fin (e + 1)) :=
  {d : GapShape × Path // d.1.size = e + h ∧ d.2 ∈ nodePaths d.1 ∧ d.2 ≠ [] ∧
    (subtreeShape d.1 d.2).size = h ∧ subtreeStart d.1 d.2 = k.val}

def familyLeaf {e : ℕ} (E : ShapeFamily e) (k : Fin (e + 1)) : Path :=
  leafAddress E.val ⟨k.val, by rw [E.property]; exact k.isLt⟩

theorem familyLeaf_mem {e : ℕ} (E : ShapeFamily e) (k : Fin (e + 1)) :
    familyLeaf E k ∈ leafPaths E.val := leafAddress_mem E.val _

theorem familyLeaf_start {e : ℕ} (E : ShapeFamily e) (k : Fin (e + 1)) :
    subtreeStart E.val (familyLeaf E k) = k.val := leafAddress_start E.val _

/-- The forward dictionary really prunes and extracts the actual subtree. -/
def facetPrune {e h : ℕ} {k : Fin (e + 1)} (d : ActualFacetFamily e h k) :
    ShapeFamily e × ShapeFamily h :=
  (⟨prune d.val.1 d.val.2, by
      have hp := prune_size d.val.1 d.val.2
      have hs := d.property.1
      have ht := d.property.2.2.2.1
      omega⟩,
   ⟨subtreeShape d.val.1 d.val.2, d.property.2.2.2.1⟩)

/-- The inverse really grafts at the k-th external leaf, including endpoints. -/
def facetGraft {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (a : ShapeFamily e × ShapeFamily h) : ActualFacetFamily e h k := by
  let p := familyLeaf a.1 k
  have hp := familyLeaf_mem a.1 k
  have hE : 0 < a.1.val.size := by rw [a.1.property]; exact he
  have hT : 0 < a.2.val.size := by rw [a.2.property]; exact hh
  refine ⟨(graft a.1.val p a.2.val, p), ?_, graft_nodePath _ _ hp _ hT,
    leafPath_nonempty _ hE _ hp, ?_, ?_⟩
  · rw [graft_size _ _ hp, a.1.property, a.2.property]
  · rw [subtree_graft _ _ hp, a.2.property]
  · rw [subtreeStart_graft]
    exact familyLeaf_start a.1 k

theorem facetPrune_graft {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (a : ShapeFamily e × ShapeFamily h) : facetPrune (facetGraft he hh k a) = a := by
  apply Prod.ext <;> apply Subtype.ext
  · exact prune_graft a.1.val _ (familyLeaf_mem a.1 k) a.2.val
  · exact subtree_graft a.1.val _ (familyLeaf_mem a.1 k) a.2.val

theorem facetGraft_prune {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) : facetGraft he hh k (facetPrune d) = d := by
  have hp := prune_leafPath d.val.1 d.val.2 d.property.2.1
  have hleaf : familyLeaf (facetPrune d).1 k = d.val.2 := by
    unfold familyLeaf
    apply leafAddress_unique _ _ hp
    simpa only [subtreeStart_prune] using d.property.2.2.2.2
  apply Subtype.ext
  change (graft (prune d.val.1 d.val.2) (familyLeaf (facetPrune d).1 k)
    (subtreeShape d.val.1 d.val.2), familyLeaf (facetPrune d).1 k) = d.val
  rw [hleaf, graft_prune_subtree]

/-- The genuine finite-family sewing index bijection for an arbitrary block. -/
def actualFacetEquiv {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    ActualFacetFamily e h k ≃ ShapeFamily e × ShapeFamily h where
  toFun := facetPrune
  invFun := facetGraft he hh k
  left_inv := facetGraft_prune he hh k
  right_inv := facetPrune_graft he hh k

/-- Canonical finiteness also covers the empty nonphysical e=0 or h=0 families. -/
instance actualFacetFamilyFintype (e h : ℕ) (k : Fin (e + 1)) : Fintype (ActualFacetFamily e h k) := by
  classical
  by_cases he : 0 < e
  · by_cases hh : 0 < h
    · exact Fintype.ofEquiv (ShapeFamily e × ShapeFamily h) (actualFacetEquiv he hh k).symm
    · have hempty : IsEmpty (ActualFacetFamily e h k) := ⟨fun d => by
        have hp := subtree_pos_of_nodePath d.val.1 d.val.2 d.property.2.1
        have ht := d.property.2.2.2.1
        omega⟩
      letI := hempty
      exact Fintype.ofIsEmpty
  · have hempty : IsEmpty (ActualFacetFamily e h k) := ⟨fun d => by
      have hS := shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1
      have hE := prune_pos_of_nonroot d.val.1 d.val.2 hS d.property.2.2.1
      have hsum := prune_size d.val.1 d.val.2
      have hs := d.property.1
      have ht := d.property.2.2.2.1
      omega⟩
    letI := hempty
    exact Fintype.ofIsEmpty

theorem actualFacet_card {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    Fintype.card (ActualFacetFamily e h k) = Fintype.card (ShapeFamily e) * Fintype.card (ShapeFamily h) := by
  rw [Fintype.card_congr (actualFacetEquiv he hh k), Fintype.card_prod]

/-- Reindex the actual face atlas by every lower external/internal chart pair. -/
theorem sum_actualFacet_product {A : Type*} [AddCommMonoid A] {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) (f : ActualFacetFamily e h k → A) :
    (∑ d, f d) = ∑ E : ShapeFamily e, ∑ T : ShapeFamily h, f (facetGraft he hh k (E, T)) := by
  calc
    (∑ d, f d) = ∑ a : ShapeFamily e × ShapeFamily h, f ((actualFacetEquiv he hh k).symm a) :=
      (Equiv.sum_comp (actualFacetEquiv he hh k).symm f).symm
    _ = ∑ E : ShapeFamily e, ∑ T : ShapeFamily h, f (facetGraft he hh k (E, T)) :=
      Fintype.sum_prod_type _

end
end YMEYM.CartesianGraftFamily20261007
