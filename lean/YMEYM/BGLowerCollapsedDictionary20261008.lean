import YMEYM.BGCommonPairDictionary20261008
import YMEYM.BGRightCutGeneral140

/-! Each ORIGINAL lower exterior pair is the corresponding existing BG
collapsedTable entry. No cut recursion or amplitude identity is a hypothesis. -/
noncomputable section
namespace YMEYM.BGLowerCollapsedDictionary20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.BGCommonPairDictionary20261008
open YMEYM.LowerPairTables20261008 YMEYM.LowerAtlasOrders20261008
open YMEYM.LowerCompatibleChannels20261008 YMEYM.CartesianGraft20261005
open YMEYM.DiskPeriodBG YMEYM.BGRightCut140

/-- Unique old point above any NON-node exterior label. At the node the
chosen representative is its right endpoint, but that value is never used. -/
def exteriorRepresentative {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (a : CommonPoint (e-1)) : CommonPoint (e+h-1) :=
  ⟨if a.val < k.val then a.val else a.val+h, by have ha := a.isLt; have hk := k.isLt; split_ifs <;> omega⟩

theorem collapse_nonnode_iff {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (a : CommonPoint (e+h-1)) (b : CommonPoint (e-1)) (hb : b ≠ commonNode he hh k) :
    commonExternalLabel he hh k a = b ↔ a = exteriorRepresentative he hh k b := by
  have hbval : b.val ≠ k.val := by
    intro z
    exact hb (Fin.ext z)
  rw [Fin.ext_iff, Fin.ext_iff]
  change collapsePosition k.val h a.val = b.val ↔ a.val = if b.val < k.val then b.val else b.val+h
  unfold collapsePosition
  split_ifs <;> omega

theorem collapse_monotone {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) :
    Monotone (commonExternalLabel he hh k) := by
  intro a b hab
  change collapsePosition k.val h a.val ≤ collapsePosition k.val h b.val
  unfold collapsePosition
  exact Nat.add_le_add (min_le_min hab le_rfl) (Nat.sub_le_sub_right hab _)

/-- Reindex the actual sorted-pair fiber sum as the two endpoint fibers.
Distinct exterior endpoints force their old endpoints to be strictly ordered. -/
theorem external_pair_fibre {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (b : CommonPair (e-1)) :
    externalTableMap he hh k q b =
      ∑ a : CommonPoint (e+h-1), ∑ z : CommonPoint (e+h-1),
        if commonExternalLabel he hh k a = b.val.1 ∧ commonExternalLabel he hh k z = b.val.2
        then commonCoupling q a z else 0 := by
  classical
  rw [externalTableMap_apply, ← Fintype.sum_prod_type (fun az : CommonPoint (e+h-1) × CommonPoint (e+h-1) =>
    if commonExternalLabel he hh k az.1 = b.val.1 ∧ commonExternalLabel he hh k az.2 = b.val.2
    then commonCoupling q az.1 az.2 else 0), ← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun a _ => a.val)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
  · intro a _ z _ haz
    exact Subtype.ext haz
  · intro az haz
    have hf := (Finset.mem_filter.mp haz).2
    have hlt : az.1 < az.2 := by
      by_contra hn
      have hm := collapse_monotone he hh k (le_of_not_gt hn)
      rw [hf.1, hf.2] at hm
      exact (not_le_of_gt b.property) hm
    exact ⟨⟨az,hlt⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,rfl⟩
  · intro a _
    exact (commonCoupling_sorted q a).symm

theorem external_pair_nonnode {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (b : CommonPair (e-1))
    (h1 : b.val.1 ≠ commonNode he hh k) (h2 : b.val.2 ≠ commonNode he hh k) :
    externalTableMap he hh k q b = commonCoupling q
      (exteriorRepresentative he hh k b.val.1) (exteriorRepresentative he hh k b.val.2) := by
  rw [external_pair_fibre]
  simp_rw [collapse_nonnode_iff he hh k _ _ h1, collapse_nonnode_iff he hh k _ _ h2, ite_and]
  simp

theorem external_pair_node_left {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (b : CommonPair (e-1))
    (h1 : b.val.1 = commonNode he hh k) :
    externalTableMap he hh k q b = ∑ a ∈ fixedCluster he hh k,
      commonCoupling q a (exteriorRepresentative he hh k b.val.2) := by
  have h2 : b.val.2 ≠ commonNode he hh k := by
    intro z
    exact (ne_of_lt b.property) (h1.trans z.symm)
  rw [external_pair_fibre]
  simp_rw [h1, collapse_node_iff, collapse_nonnode_iff he hh k _ _ h2, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext a
  simp

theorem external_pair_node_right {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (b : CommonPair (e-1))
    (h2 : b.val.2 = commonNode he hh k) :
    externalTableMap he hh k q b = ∑ a ∈ fixedCluster he hh k,
      commonCoupling q (exteriorRepresentative he hh k b.val.1) a := by
  have h1 : b.val.1 ≠ commonNode he hh k := by
    intro z
    exact (ne_of_lt b.property) (z.trans h2.symm)
  rw [external_pair_fibre]
  simp_rw [h2, collapse_node_iff, collapse_nonnode_iff he hh k _ _ h1, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext a
  simp

/-- The old collapsedTable uses only the multiset of the actual internal
labels here; its order is irrelevant to this pair sum. -/
def clusterBGWord {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) : List ℕ :=
  ((fixedCluster he hh k).toList).map finiteLabel

/-- A fresh label not among the parent's finite labels. -/
def freshNodeLabel (e h : ℕ) : ℕ := e+h+2

def exteriorBGLabel {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (a : CommonPoint (e-1)) : ℕ :=
  if a = commonNode he hh k then freshNodeLabel e h else finiteLabel (exteriorRepresentative he hh k a)

theorem exterior_finite_ne_fresh {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (a : CommonPoint (e-1)) :
    finiteLabel (exteriorRepresentative he hh k a) ≠ freshNodeLabel e h := by
  have ha := (exteriorRepresentative he hh k a).isLt
  unfold finiteLabel freshNodeLabel
  omega

theorem cluster_BG_sum_left {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (b : CommonPoint (e+h-1)) :
    ((clusterBGWord he hh k).map (fun a => sp (bgTable q) a (finiteLabel b))).sum =
      ∑ a ∈ fixedCluster he hh k, commonCoupling q a b := by
  simp only [clusterBGWord, List.map_map, Function.comp_def, bgTable_sp_points]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp

theorem cluster_BG_sum_right {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (b : CommonPoint (e+h-1)) :
    ((clusterBGWord he hh k).map (fun a => sp (bgTable q) (finiteLabel b) a)).sum =
      ∑ a ∈ fixedCluster he hh k, commonCoupling q b a := by
  simp only [clusterBGWord, List.map_map, Function.comp_def, bgTable_sp_points]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp

/-- Exact dictionary to the frozen BG collapsedTable, for every original
exterior sorted pair. No total-zero or cut-zero premise is needed. -/
theorem external_BG_collapsed_pair {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (b : CommonPair (e-1)) :
    sp (bgTable (externalTableMap he hh k q)) (finiteLabel b.val.1) (finiteLabel b.val.2) =
      sp (collapsedTable (bgTable q) (clusterBGWord he hh k) (freshNodeLabel e h))
        (exteriorBGLabel he hh k b.val.1) (exteriorBGLabel he hh k b.val.2) := by
  rw [bgTable_pair]
  by_cases h1 : b.val.1 = commonNode he hh k
  · have h2 : b.val.2 ≠ commonNode he hh k := by
      intro z
      exact (ne_of_lt b.property) (h1.trans z.symm)
    rw [exteriorBGLabel, ite_eq_left h1, exteriorBGLabel, ite_eq_right h2,
      sp_collapsed_left _ _ _ _ (exterior_finite_ne_fresh he hh k _), cluster_BG_sum_left]
    exact external_pair_node_left he hh k q b h1
  · by_cases h2 : b.val.2 = commonNode he hh k
    · rw [exteriorBGLabel, ite_eq_right h1, exteriorBGLabel, ite_eq_left h2,
        sp_collapsed_right _ _ _ _ (exterior_finite_ne_fresh he hh k _), cluster_BG_sum_right]
      exact external_pair_node_right he hh k q b h2
    · rw [exteriorBGLabel, ite_eq_right h1, exteriorBGLabel, ite_eq_right h2,
        sp_collapsed_external _ _ _ _ _ (exterior_finite_ne_fresh he hh k _) (exterior_finite_ne_fresh he hh k _),
        bgTable_sp_points]
      exact external_pair_nonnode he hh k q b h1 h2

end YMEYM.BGLowerCollapsedDictionary20261008
