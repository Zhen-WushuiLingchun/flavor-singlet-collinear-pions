import YMEYM.LowerAtlasFamily20261008
import Mathlib.Order.Interval.Finset.Fin

/-! A single lower ordering for every actual chart in a fixed geometric cluster.
The lists below use the same finite labels and signed edge direction as the
actual collar. CommonPoint casts preserve literal inorder. -/
namespace YMEYM.LowerAtlasOrders20261008
set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCollar20261007
open YMEYM.CartesianGraftFamily20261007 YMEYM.CartesianPartition20261005
open YMEYM.HamiltonPathDensity20261005 YMEYM.HamiltonBlockDecomposition20261007
open YMEYM.ActualCollarPoints20261008 YMEYM.ActualDirectedPTCollar20261008
open YMEYM.LowerHamiltonPaths20261008 YMEYM.LowerAtlasFamily20261008
open YMEYM.ActualPeriodTransport20261007

/-- The inverse of the frozen transport, with no relabeling of point values. -/
def pathToCommon {S : GapShape} {m : ℕ} (hm : S.size - 1 = m) (Q : HamiltonPath S) :
    Equiv.Perm (CommonPoint m) := ((pointEquiv hm).symm.trans Q).trans (pointEquiv hm)

theorem orderTransport_pathToCommon {S : GapShape} {m : ℕ} (hm : S.size - 1 = m)
    (Q : HamiltonPath S) : orderTransport hm (pathToCommon hm Q) = Q := by
  apply Equiv.ext
  intro i
  simp only [orderTransport, pathToCommon, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem pathToCommon_orderTransport {S : GapShape} {m : ℕ} (hm : S.size - 1 = m)
    (Q : Equiv.Perm (CommonPoint m)) : pathToCommon hm (orderTransport hm Q) = Q := by
  apply Equiv.ext
  intro i
  simp only [orderTransport, pathToCommon, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem pathToCommon_word {S : GapShape} {m : ℕ} (hm : S.size - 1 = m)
    (Q : HamiltonPath S) : List.ofFn (pathToCommon hm Q) = (List.ofFn Q).map (pointEquiv hm) := by
  cases hm
  simp [pathToCommon, pointEquiv, List.map_ofFn]

/-- Fixed actual point cluster [k,k+h], including both interval endpoints. -/
def fixedCluster {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    Finset (CommonPoint (e + h - 1)) :=
  Finset.Icc ⟨k.val, by have hk := k.isLt; omega⟩
    ⟨k.val + h, by have hk := k.isLt; omega⟩

theorem mem_fixedCluster {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (a : CommonPoint (e + h - 1)) :
    a ∈ fixedCluster he hh k ↔ k.val ≤ a.val ∧ a.val ≤ k.val + h := by
  simp only [fixedCluster, Finset.mem_Icc, Fin.le_def]

theorem fixedCluster_card {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    (fixedCluster he hh k).card = h + 1 := by
  simp only [fixedCluster, Fin.card_Icc]
  omega

def commonInternalLabel {e h : ℕ} (hh : 0 < h) (k : Fin (e + 1))
    (a : CommonPoint (e + h - 1)) : CommonPoint (h - 1) :=
  ⟨min (a.val - k.val) h, by have hb := Nat.min_le_right (a.val - k.val) h; omega⟩

def commonExternalLabel {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (a : CommonPoint (e + h - 1)) : CommonPoint (e - 1) :=
  ⟨collapsePosition k.val h a.val, by
    have ha := a.isLt
    have hk := k.isLt
    unfold collapsePosition
    omega⟩

def fixedContractedLabels {e h : ℕ} (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) : List (CommonPoint (e + h - 1)) :=
  intervalPrefix Q lo ++ [Q lo] ++ intervalPostfix Q hi

def fixedInternalWord {e h : ℕ} (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1))
    (hlohi : lo ≤ hi) : List (CommonPoint (h - 1)) :=
  (intervalBlock Q lo hi hlohi).map (commonInternalLabel hh k)

def fixedExternalWord {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1)) :
    List (CommonPoint (e - 1)) := (fixedContractedLabels Q lo hi).map (commonExternalLabel he hh k)

theorem fixed_interval_width {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) : intervalWidth lo hi = h := by
  rw [intervalWidth_eq_card_sub_one Q Q.injective _ lo hi hlohi hmem (fun a _ => Q.surjective a), fixedCluster_card]
  omega

theorem fixedInternalWord_nodup {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    (fixedInternalWord hh k Q lo hi hlohi).Nodup := by
  apply (intervalBlock_nodup Q Q.injective lo hi hlohi).map_on
  intro a ha b hb hab
  have haV : a ∈ fixedCluster he hh k := by
    obtain ⟨j, hjlo, hjhi, rfl⟩ := (mem_intervalBlock_iff Q lo hi hlohi a).mp ha
    exact (hmem j).mpr ⟨hjlo, hjhi⟩
  have hbV : b ∈ fixedCluster he hh k := by
    obtain ⟨j, hjlo, hjhi, rfl⟩ := (mem_intervalBlock_iff Q lo hi hlohi b).mp hb
    exact (hmem j).mpr ⟨hjlo, hjhi⟩
  have haB := (mem_fixedCluster he hh k a).mp haV
  have hbB := (mem_fixedCluster he hh k b).mp hbV
  have hv := congrArg Fin.val hab
  change min (a.val - k.val) h = min (b.val - k.val) h at hv
  apply Fin.ext
  omega

theorem fixedInternalWord_length {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    (fixedInternalWord hh k Q lo hi hlohi).length = h - 1 + 2 := by
  rw [fixedInternalWord, List.length_map, intervalBlock_length, fixed_interval_width he hh k Q lo hi hlohi hmem]
  omega

theorem fixedContractedLabels_sublist {e h : ℕ} (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi) :
    List.Sublist (fixedContractedLabels Q lo hi) (List.ofFn Q) := by
  rw [ofFn_interval_decomposition Q lo hi hlohi]
  apply List.Sublist.append
  · apply List.Sublist.append
    · exact List.Sublist.refl _
    · exact List.singleton_sublist.mpr ((mem_intervalBlock_iff Q lo hi hlohi (Q lo)).mpr ⟨lo, le_rfl, hlohi, rfl⟩)
  · exact List.Sublist.refl _

theorem fixedContractedLabels_only_one {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1))
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (a : CommonPoint (e + h - 1)) (ha : a ∈ fixedContractedLabels Q lo hi)
    (haV : a ∈ fixedCluster he hh k) : a = Q lo := by
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact False.elim (intervalPrefix_not_mem Q _ lo hi hmem a ha haV)
    · simpa only [List.mem_singleton] using ha
  · exact False.elim (intervalPostfix_not_mem Q _ lo hi hmem a ha haV)

theorem fixedExternalWord_nodup {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    (fixedExternalWord he hh k Q lo hi).Nodup := by
  apply ((List.nodup_ofFn_ofInjective Q.injective).sublist (fixedContractedLabels_sublist Q lo hi hlohi)).map_on
  intro a ha b hb hab
  by_cases heq : a = b
  · exact heq
  · have hv := congrArg Fin.val hab
    change collapsePosition k.val h a.val = collapsePosition k.val h b.val at hv
    have hne : a.val ≠ b.val := fun he => heq (Fin.ext he)
    unfold collapsePosition at hv
    have haV : a ∈ fixedCluster he hh k := (mem_fixedCluster he hh k a).mpr (by omega)
    have hbV : b ∈ fixedCluster he hh k := (mem_fixedCluster he hh k b).mpr (by omega)
    rw [fixedContractedLabels_only_one he hh k Q lo hi hmem a ha haV,
      fixedContractedLabels_only_one he hh k Q lo hi hmem b hb hbV]

theorem fixedExternalWord_length {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    (fixedExternalWord he hh k Q lo hi).length = e - 1 + 2 := by
  have hw := fixed_interval_width he hh k Q lo hi hlohi hmem
  have hlo : lo.val ≤ hi.val := hlohi
  have hhi := hi.isLt
  have hl := lo.isLt
  simp only [fixedExternalWord, List.length_map, fixedContractedLabels, List.length_append,
    List.length_singleton, intervalPrefix, intervalPostfix, List.length_take, List.length_drop, List.length_ofFn]
  dsimp [intervalWidth] at hw
  omega

def fixedInternalOrder {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) : Equiv.Perm (CommonPoint (h - 1)) :=
  wordPermutation _ (fixedInternalWord_nodup he hh k Q lo hi hlohi hmem)
    (fixedInternalWord_length he hh k Q lo hi hlohi hmem)

def fixedExternalOrder {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) : Equiv.Perm (CommonPoint (e - 1)) :=
  wordPermutation _ (fixedExternalWord_nodup he hh k Q lo hi hlohi hmem)
    (fixedExternalWord_length he hh k Q lo hi hlohi hmem)

theorem fixedInternalOrder_word {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    List.ofFn (fixedInternalOrder he hh k Q lo hi hlohi hmem) = fixedInternalWord hh k Q lo hi hlohi :=
  ofFn_wordPermutation _ _ _

theorem fixedExternalOrder_word {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    List.ofFn (fixedExternalOrder he hh k Q lo hi hlohi hmem) = fixedExternalWord he hh k Q lo hi :=
  ofFn_wordPermutation _ _ _

theorem facetParentDimension {e h : ℕ} {k : Fin (e + 1)} (d : ActualFacetFamily e h k) :
    d.val.1.size - 1 = e + h - 1 := by rw [d.property.1]

theorem facetInternalDimension {e h : ℕ} {k : Fin (e + 1)} (d : ActualFacetFamily e h k) :
    (subtreeShape d.val.1 d.val.2).size - 1 = h - 1 := by rw [d.property.2.2.2.1]

theorem facetExternalDimension {e h : ℕ} {k : Fin (e + 1)} (d : ActualFacetFamily e h k) :
    (prune d.val.1 d.val.2).size - 1 = e - 1 := by
  exact congrArg (fun n => n - 1) (show (prune d.val.1 d.val.2).size = e from (facetPrune d).1.property)

def facetParentPath {e h : ℕ} {k : Fin (e + 1)} (d : ActualFacetFamily e h k)
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) : HamiltonPath d.val.1 :=
  orderTransport (facetParentDimension d) Q

def facetPosition {e h : ℕ} {k : Fin (e + 1)} (d : ActualFacetFamily e h k)
    (j : CommonPoint (e + h - 1)) : PointIndex d.val.1 := (pointEquiv (facetParentDimension d)).symm j

theorem facetPosition_le {e h : ℕ} {k : Fin (e + 1)} (d : ActualFacetFamily e h k)
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi) : facetPosition d lo ≤ facetPosition d hi := hlohi

/-- The fixed geometric cluster is exactly the actual subtree point set in every facet. -/
theorem facet_interval_mem {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1))
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    ∀ j, facetParentPath d Q j ∈ subtreePointSet d.val.1
      (shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1) d.val.2 d.property.2.1 ↔
        facetPosition d lo ≤ j ∧ j ≤ facetPosition d hi := by
  intro j
  rw [mem_subtreePointSet]
  simp only [CartesianSubtreeIncidence20261005.subtreeGapCount]
  rw [d.property.2.2.2.1, d.property.2.2.2.2]
  change k.val ≤ (Q (pointEquiv (facetParentDimension d) j)).val ∧
    (Q (pointEquiv (facetParentDimension d) j)).val ≤ k.val + h ↔ lo.val ≤ j.val ∧ j.val ≤ hi.val
  simpa only [mem_fixedCluster, Fin.le_def, pointEquiv_val] using
    hmem (pointEquiv (facetParentDimension d) j)

def facetInternalPath {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) : HamiltonPath (subtreeShape d.val.1 d.val.2) :=
  internalHamiltonPath d.val.2 d.property.2.1 (facetParentPath d Q)
    (facetPosition d lo) (facetPosition d hi) (facetPosition_le d lo hi hlohi) (facet_interval_mem he hh k d Q lo hi hmem)

def facetExternalPath {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) : HamiltonPath (prune d.val.1 d.val.2) :=
  externalHamiltonPath d.val.2 d.property.2.1 d.property.2.2.1 (facetParentPath d Q)
    (facetPosition d lo) (facetPosition d hi) (facetPosition_le d lo hi hlohi) (facet_interval_mem he hh k d Q lo hi hmem)

theorem facetInternalPath_common_word {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    List.ofFn (pathToCommon (facetInternalDimension d) (facetInternalPath he hh k d Q lo hi hlohi hmem)) =
      fixedInternalWord hh k Q lo hi hlohi := by
  rw [pathToCommon_word]
  unfold facetInternalPath
  rw [internalHamiltonPath_word]
  simp only [internalIndexWord, fixedInternalWord, intervalBlock, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext i
  apply Fin.ext
  change min ((facetParentPath d Q (intervalPosition (facetPosition d lo) (facetPosition d hi)
    (facetPosition_le d lo hi hlohi) i)).val - subtreeStart d.val.1 d.val.2) (subtreeShape d.val.1 d.val.2).size =
      min ((Q (intervalPosition lo hi hlohi i)).val - k.val) h
  rw [d.property.2.2.2.1, d.property.2.2.2.2]
  rfl

theorem facetExternalPath_common_word {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    List.ofFn (pathToCommon (facetExternalDimension d) (facetExternalPath he hh k d Q lo hi hlohi hmem)) =
      fixedExternalWord he hh k Q lo hi := by
  have hpword : (List.ofFn (facetParentPath d Q)).map (pointEquiv (facetParentDimension d)) = List.ofFn Q := by
    rw [← pathToCommon_word]
    exact congrArg (fun R : Equiv.Perm (CommonPoint (e + h - 1)) => List.ofFn R)
      (pathToCommon_orderTransport (facetParentDimension d) Q)
  have hlabels : (contractedLabels (facetParentPath d Q) (facetPosition d lo) (facetPosition d hi)).map
      (pointEquiv (facetParentDimension d)) = fixedContractedLabels Q lo hi := by
    simp only [contractedLabels, fixedContractedLabels, intervalPrefix, intervalPostfix,
      List.map_append, List.map_cons, List.map_nil, List.map_take, List.map_drop]
    rw [hpword]
    simp only [facetPosition, facetParentPath, orderTransport, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    rfl
  rw [pathToCommon_word]
  unfold facetExternalPath
  rw [externalHamiltonPath_word]
  simp only [externalIndexWord]
  calc
    ((contractedLabels (facetParentPath d Q) (facetPosition d lo) (facetPosition d hi)).map
      (contractPointIndex d.val.1 d.val.2 d.property.2.1 d.property.2.2.1)).map (pointEquiv (facetExternalDimension d)) =
        ((contractedLabels (facetParentPath d Q) (facetPosition d lo) (facetPosition d hi)).map
          (pointEquiv (facetParentDimension d))).map (commonExternalLabel he hh k) := by
      simp only [List.map_map]
      apply congrArg (fun f : PointIndex d.val.1 → CommonPoint (e - 1) =>
        List.map f (contractedLabels (facetParentPath d Q) (facetPosition d lo) (facetPosition d hi)))
      funext a
      apply Fin.ext
      change collapsePosition (subtreeStart d.val.1 d.val.2) (subtreeShape d.val.1 d.val.2).size a.val =
        collapsePosition k.val h a.val
      rw [d.property.2.2.2.1, d.property.2.2.2.2]
    _ = fixedExternalWord he hh k Q lo hi := by rw [hlabels]; rfl

/-- The literal lower ordering is independent of the parent tree shape. -/
theorem facetInternalPath_common {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    pathToCommon (facetInternalDimension d) (facetInternalPath he hh k d Q lo hi hlohi hmem) =
      fixedInternalOrder he hh k Q lo hi hlohi hmem := by
  have hf := List.ofFn_injective ((facetInternalPath_common_word he hh k d Q lo hi hlohi hmem).trans
    (fixedInternalOrder_word he hh k Q lo hi hlohi hmem).symm)
  apply Equiv.ext
  exact fun i => congrFun hf i

theorem facetExternalPath_common {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    pathToCommon (facetExternalDimension d) (facetExternalPath he hh k d Q lo hi hlohi hmem) =
      fixedExternalOrder he hh k Q lo hi hlohi hmem := by
  have hf := List.ofFn_injective ((facetExternalPath_common_word he hh k d Q lo hi hlohi hmem).trans
    (fixedExternalOrder_word he hh k Q lo hi hlohi hmem).symm)
  apply Equiv.ext
  exact fun i => congrFun hf i

theorem facetInternalPath_eq_transport {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    facetInternalPath he hh k d Q lo hi hlohi hmem =
      orderTransport (facetInternalDimension d) (fixedInternalOrder he hh k Q lo hi hlohi hmem) := by
  rw [← facetInternalPath_common he hh k d Q lo hi hlohi hmem, orderTransport_pathToCommon]

theorem facetExternalPath_eq_transport {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    facetExternalPath he hh k d Q lo hi hlohi hmem =
      orderTransport (facetExternalDimension d) (fixedExternalOrder he hh k Q lo hi hlohi hmem) := by
  rw [← facetExternalPath_common he hh k d Q lo hi hlohi hmem, orderTransport_pathToCommon]

/-- Literal lower PT words match the same two CommonPoint orderings in every actual facet. -/
theorem facet_lowerDirectedPTProduct_common {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (tE : Fin ((prune d.val.1 d.val.2).size - 1) → ℝ)
    (tT : Fin ((subtreeShape d.val.1 d.val.2).size - 1) → ℝ) :
    lowerDirectedPTProduct d.val.2 d.property.2.1 d.property.2.2.1 (facetParentPath d Q)
      (facetPosition d lo) (facetPosition d hi) (facetPosition_le d lo hi hlohi) tE tT =
    arrayOpenPT (fixedInternalOrder he hh k Q lo hi hlohi hmem)
      (pointTransport (facetInternalDimension d) (fullOrderedPoint (subtreeShape d.val.1 d.val.2)
        (subtree_pos_of_nodePath d.val.1 d.val.2 d.property.2.1) tT)) *
    arrayOpenPT (fixedExternalOrder he hh k Q lo hi hlohi hmem)
      (pointTransport (facetExternalDimension d) (fullOrderedPoint (prune d.val.1 d.val.2)
        (prune_pos_of_nonroot d.val.1 d.val.2 (shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1) d.property.2.2.1) tE)) := by
  rw [lowerDirectedPTProduct_actual d.val.2 d.property.2.1 d.property.2.2.1 (facetParentPath d Q)
    (facetPosition d lo) (facetPosition d hi) (facetPosition_le d lo hi hlohi) (facet_interval_mem he hh k d Q lo hi hmem)]
  change (actualOpenPT _ _ (facetInternalPath he hh k d Q lo hi hlohi hmem) tT : ℂ) *
    (actualOpenPT _ _ (facetExternalPath he hh k d Q lo hi hlohi hmem) tE : ℂ) = _
  rw [facetInternalPath_eq_transport he hh k d Q lo hi hlohi hmem, facetExternalPath_eq_transport he hh k d Q lo hi hlohi hmem]
  rw [arrayOpenPT_transport, arrayOpenPT_transport]
/-- Exact lower atlas coordinates in the signed PT product, with all finite endpoint casts. -/
theorem facet_lowerDirectedPTProduct_atlas {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (tE : Fin (e - 1) → ℝ) (tT : Fin (h - 1) → ℝ) :
    lowerDirectedPTProduct d.val.2 d.property.2.1 d.property.2.2.1 (facetParentPath d Q)
      (facetPosition d lo) (facetPosition d hi) (facetPosition_le d lo hi hlohi)
      (parameterTransport (atlasDimension (actualFacetAtlasEquiv he hh k d).1) tE)
      (parameterTransport (atlasDimension (actualFacetAtlasEquiv he hh k d).2) tT) =
    arrayOpenPT (fixedInternalOrder he hh k Q lo hi hlohi hmem)
      (atlasFullPoint (actualFacetAtlasEquiv he hh k d).2 tT) *
    arrayOpenPT (fixedExternalOrder he hh k Q lo hi hlohi hmem)
      (atlasFullPoint (actualFacetAtlasEquiv he hh k d).1 tE) := by
  exact facet_lowerDirectedPTProduct_common he hh k d Q lo hi hlohi hmem _ _
end
end YMEYM.LowerAtlasOrders20261008