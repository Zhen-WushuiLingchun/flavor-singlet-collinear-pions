import YMEYM.ActualDirectedPTCollar20261008
import Mathlib.Data.List.NodupEquivFin

/-! Every lower word is converted, in its literal order, into a permutation of
all actual finite points. The exterior node occupies the first block position;
no edge reversal, gauge sign, or missing endpoint is inserted. -/
namespace YMEYM.LowerHamiltonPaths20261008
set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCollar20261007
open YMEYM.HamiltonPathDensity20261005 YMEYM.HamiltonBlockDecomposition20261007
open YMEYM.ActualCollarPoints20261008 YMEYM.ActualDirectedPTCollar20261008
open YMEYM.WorldsheetGaugeChain20261005 YMEYM.CartesianOpenChainBridge20261005

/-- Exact cardinality and no repetitions force coverage of every finite label. -/
theorem word_covers {n : ℕ} (L : List (Fin n)) (hL : L.Nodup) (hlen : L.length = n)
    (a : Fin n) : a ∈ L := by
  have hs : L.toFinset = Finset.univ := Finset.eq_univ_of_card L.toFinset (by
    rw [List.toFinset_card_of_nodup hL, hlen, Fintype.card_fin])
  rw [← List.mem_toFinset, hs]
  exact Finset.mem_univ a

/-- Read the same list by its actual index; the inverse is the literal list index. -/
def wordPermutation {n : ℕ} (L : List (Fin n)) (hL : L.Nodup) (hlen : L.length = n) :
    Equiv.Perm (Fin n) :=
  (finCongr hlen.symm).trans (List.Nodup.getEquivOfForallMemList L hL (word_covers L hL hlen))

theorem wordPermutation_apply {n : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    (hlen : L.length = n) (i : Fin n) :
    wordPermutation L hL hlen i = L.get (Fin.cast hlen.symm i) := rfl

theorem ofFn_wordPermutation {n : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    (hlen : L.length = n) : List.ofFn (wordPermutation L hL hlen) = L := by
  apply List.ext_getElem
  · simpa using hlen.symm
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, wordPermutation_apply, List.get_eq_getElem, Fin.val_cast]

def internalIndexWord {S : GapShape} (p : Path) (Q : HamiltonPath S)
    (lo hi : PointIndex S) (hlohi : lo ≤ hi) : List (PointIndex (subtreeShape S p)) :=
  (intervalBlock Q lo hi hlohi).map (localPointIndex S p)

def externalIndexWord {S : GapShape} (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) : List (PointIndex (prune S p)) :=
  (contractedLabels Q lo hi).map (contractPointIndex S p hp hne)

theorem actual_interval_width {S : GapShape} (p : Path) (hp : p ∈ nodePaths S)
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi) :
    intervalWidth lo hi = (subtreeShape S p).size := by
  rw [intervalWidth_eq_card_sub_one Q Q.injective _ lo hi hlohi hmem (fun a _ => Q.surjective a),
    subtreePointSet_card]
  simp only [subtreePointCount, CartesianSubtreeIncidence20261005.subtreeGapCount, Nat.add_sub_cancel]

theorem internalIndexWord_nodup {S : GapShape} (p : Path) (hp : p ∈ nodePaths S)
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi) :
    (internalIndexWord p Q lo hi hlohi).Nodup := by
  apply (intervalBlock_nodup Q Q.injective lo hi hlohi).map_on
  intro k hk l hl he
  have hkV : k ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp := by
    obtain ⟨j, hjlo, hjhi, rfl⟩ := (mem_intervalBlock_iff Q lo hi hlohi k).mp hk
    exact (hmem j).mpr ⟨hjlo, hjhi⟩
  have hlV : l ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp := by
    obtain ⟨j, hjlo, hjhi, rfl⟩ := (mem_intervalBlock_iff Q lo hi hlohi l).mp hl
    exact (hmem j).mpr ⟨hjlo, hjhi⟩
  exact localPointIndex_injective_on_subtree S p hp k l hkV hlV he

theorem internalIndexWord_length {S : GapShape} (p : Path) (hp : p ∈ nodePaths S)
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi) :
    (internalIndexWord p Q lo hi hlohi).length = (subtreeShape S p).size - 1 + 2 := by
  have hT := subtree_pos_of_nodePath S p hp
  rw [internalIndexWord, List.length_map, intervalBlock_length, actual_interval_width p hp Q lo hi hlohi hmem]
  omega

theorem externalIndexWord_nodup {S : GapShape} (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi) :
    (externalIndexWord p hp hne Q lo hi).Nodup := by
  apply (contractedLabels_nodup Q lo hi hlohi).map_on
  intro k hk l hl he
  rcases (contract_eq_iff S p hp hne k l).mp he with he | ⟨hkV, hlV⟩
  · exact he
  · rw [contractedLabels_only_one_subtree_label p hp hne Q lo hi hmem k hk hkV,
      contractedLabels_only_one_subtree_label p hp hne Q lo hi hmem l hl hlV]

theorem externalIndexWord_length {S : GapShape} (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi) :
    (externalIndexWord p hp hne Q lo hi).length = (prune S p).size - 1 + 2 := by
  have hS := shape_pos_of_nodePath S p hp
  have hE := prune_pos_of_nonroot S p hS hne
  have hsum := prune_size S p
  have hw := actual_interval_width p hp Q lo hi hlohi hmem
  have hlo : lo.val ≤ hi.val := hlohi
  have hhi := hi.isLt
  have hl := lo.isLt
  simp only [externalIndexWord, List.length_map, contractedLabels, List.length_append,
    List.length_singleton, intervalPrefix, intervalPostfix, List.length_take, List.length_drop,
    List.length_ofFn]
  dsimp [intervalWidth] at hw
  omega

/-- The genuine lower internal Hamilton path, with exactly T.size+1 finite points. -/
def internalHamiltonPath {S : GapShape} (p : Path) (hp : p ∈ nodePaths S)
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi) :
    HamiltonPath (subtreeShape S p) :=
  wordPermutation _ (internalIndexWord_nodup p hp Q lo hi hlohi hmem)
    (internalIndexWord_length p hp Q lo hi hlohi hmem)

/-- The genuine lower exterior Hamilton path retains one contracted node. -/
def externalHamiltonPath {S : GapShape} (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi) :
    HamiltonPath (prune S p) :=
  wordPermutation _ (externalIndexWord_nodup p hp hne Q lo hi hlohi hmem)
    (externalIndexWord_length p hp hne Q lo hi hlohi hmem)

theorem internalHamiltonPath_word {S : GapShape} (p : Path) (hp : p ∈ nodePaths S)
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi) :
    List.ofFn (internalHamiltonPath p hp Q lo hi hlohi hmem) = internalIndexWord p Q lo hi hlohi :=
  ofFn_wordPermutation _ _ _

theorem externalHamiltonPath_word {S : GapShape} (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi) :
    List.ofFn (externalHamiltonPath p hp hne Q lo hi hlohi hmem) = externalIndexWord p hp hne Q lo hi :=
  ofFn_wordPermutation _ _ _

theorem internal_word_openPT_actual {S : GapShape} (p : Path) (hp : p ∈ nodePaths S)
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ) :
    openPT ((intervalBlock Q lo hi hlohi).map (internalCollarPoint S p hp tT)) =
      (actualOpenPT (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
        (internalHamiltonPath p hp Q lo hi hlohi hmem) tT : ℂ) := by
  rw [actualOpenPT_complex_eq_gauge_openPT]
  apply congrArg openPT
  unfold internalCollarPoint
  simpa only [List.map_ofFn, Function.comp_def, internalIndexWord, List.map_map, internalCollarPoint] using
    (congrArg (List.map (fun i => (fullOrderedPoint (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT i : ℂ)))
      (internalHamiltonPath_word p hp Q lo hi hlohi hmem)).symm

theorem external_word_openPT_actual {S : GapShape} (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (tE : Fin ((prune S p).size - 1) → ℝ) :
    openPT ((intervalPrefix Q lo).map (externalCollarPoint S p hp hne tE) ++
      [externalCollarNode S p hp hne tE] ++
      (intervalPostfix Q hi).map (externalCollarPoint S p hp hne tE)) =
      (actualOpenPT (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
        (externalHamiltonPath p hp hne Q lo hi hlohi hmem) tE : ℂ) := by
  have hlo : Q lo ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp := (hmem lo).mpr ⟨le_rfl, hlohi⟩
  have hnode := (contract_eq_node_iff S p hp hne (Q lo)).mpr hlo
  rw [actualOpenPT_complex_eq_gauge_openPT]
  apply congrArg openPT
  unfold externalCollarPoint externalCollarNode
  simpa only [List.map_ofFn, Function.comp_def, externalIndexWord, contractedLabels, List.map_map,
    List.map_append, List.map_cons, List.map_nil, externalCollarPoint, externalCollarNode, hnode] using
    (congrArg (List.map (fun i => (fullOrderedPoint (prune S p)
      (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE i : ℂ)))
      (externalHamiltonPath_word p hp hne Q lo hi hlohi hmem)).symm

theorem lowerDirectedPTProduct_actual {S : GapShape} (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (tE : Fin ((prune S p).size - 1) → ℝ) (tT : Fin ((subtreeShape S p).size - 1) → ℝ) :
    lowerDirectedPTProduct p hp hne Q lo hi hlohi tE tT =
      (actualOpenPT (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
        (internalHamiltonPath p hp Q lo hi hlohi hmem) tT : ℂ) *
      (actualOpenPT (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
        (externalHamiltonPath p hp hne Q lo hi hlohi hmem) tE : ℂ) := by
  rw [lowerDirectedPTProduct, internal_word_openPT_actual p hp Q lo hi hlohi hmem,
    external_word_openPT_actual p hp hne Q lo hi hlohi hmem]

theorem actual_lower_counts {S : GapShape} (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    Fintype.card (PointIndex (subtreeShape S p)) = (subtreeShape S p).size + 1 ∧
    Fintype.card (EdgeIndex (subtreeShape S p)) = (subtreeShape S p).size ∧
    Fintype.card (PointIndex (prune S p)) = (prune S p).size + 1 ∧
    Fintype.card (EdgeIndex (prune S p)) = (prune S p).size ∧
    ((subtreeShape S p).size - 1) + ((prune S p).size - 1) + 1 = S.size - 1 := by
  have hS := shape_pos_of_nodePath S p hp
  have hT := subtree_pos_of_nodePath S p hp
  have hE := prune_pos_of_nonroot S p hS hne
  have hs := prune_size S p
  simp only [Fintype.card_fin]
  omega

theorem actual_lower_endpoint_labels {S : GapShape} (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi) :
    (0 : PointIndex (subtreeShape S p)) ∈ internalIndexWord p Q lo hi hlohi ∧
    Fin.last ((subtreeShape S p).size - 1 + 1) ∈ internalIndexWord p Q lo hi hlohi ∧
    (0 : PointIndex (prune S p)) ∈ externalIndexWord p hp hne Q lo hi ∧
    Fin.last ((prune S p).size - 1 + 1) ∈ externalIndexWord p hp hne Q lo hi := by
  have hI := word_covers _ (internalIndexWord_nodup p hp Q lo hi hlohi hmem)
    (internalIndexWord_length p hp Q lo hi hlohi hmem)
  have hE := word_covers _ (externalIndexWord_nodup p hp hne Q lo hi hlohi hmem)
    (externalIndexWord_length p hp hne Q lo hi hlohi hmem)
  exact ⟨hI _, hI _, hE _, hE _⟩

theorem actual_lower_endpoint_values {S : GapShape} (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ) (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1) :
    fullOrderedPoint (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT 0 = 0 ∧
    fullOrderedPoint (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT
      (Fin.last ((subtreeShape S p).size - 1 + 1)) = 1 ∧
    fullOrderedPoint (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE 0 = 0 ∧
    fullOrderedPoint (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE
      (Fin.last ((prune S p).size - 1 + 1)) = 1 := by
  exact ⟨fullOrderedPoint_zero _ _ _, fullOrderedPoint_last _ _ _ (normalizer_ne_zero_openCube _ (subtree_pos_of_nodePath S p hp) tT hT),
    fullOrderedPoint_zero _ _ _, fullOrderedPoint_last _ _ _ (normalizer_ne_zero_openCube _ (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE hE)⟩
end
end YMEYM.LowerHamiltonPaths20261008