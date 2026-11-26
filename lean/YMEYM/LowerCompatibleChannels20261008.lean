import YMEYM.LowerPairTables20261008
import YMEYM.ActualSubtreeClusters20261008

/-! Exact interval exponents of the restriction and contraction-fiber arrays. -/
namespace YMEYM.LowerCompatibleChannels20261008
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.CartesianGraft20261005 YMEYM.ActualPeriodTransport20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.LowerAtlasOrders20261008
open YMEYM.LowerPairTables20261008
open scoped BigOperators

theorem pairSetSum_embedding {l m : ℕ} (f : CommonPoint l → CommonPoint m)
    (hf : StrictMono f) (q : CommonParameter m) (A : Finset (CommonPoint l)) :
    pairSetSum (fun a => q ⟨(f a.val.1, f a.val.2), hf a.property⟩) A =
      pairSetSum q (A.image f) := by
  classical
  unfold pairSetSum
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun a _ => ⟨(f a.val.1, f a.val.2), hf a.property⟩)
  · intro a ha
    have h := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨Finset.mem_image.mpr ⟨a.val.1, h.1, rfl⟩, Finset.mem_image.mpr ⟨a.val.2, h.2, rfl⟩⟩⟩
  · intro a _ b _ hab
    apply Subtype.ext
    exact Prod.ext (hf.injective (congrArg (fun c : CommonPair m => c.val.1) hab))
      (hf.injective (congrArg (fun c : CommonPair m => c.val.2) hab))
  · intro b hb
    obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).2.1
    obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).2.2
    have hij : i < j := by
      by_contra hn
      have he := hf.monotone (le_of_not_gt hn)
      rw [hfi, hfj] at he
      exact (not_le_of_gt b.property) he
    refine ⟨⟨(i,j), hij⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩, ?_⟩
    exact Subtype.ext (Prod.ext hfi hfj)
  · intro a _
    rfl

theorem commonInternalPoint_strictMono {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    StrictMono (commonInternalPoint he hh k) := by
  intro a b hab
  exact Nat.add_lt_add_left hab _

theorem commonInternalPoint_range {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (a : CommonPoint (e + h - 1)) :
    (∃ i, commonInternalPoint he hh k i = a) ↔ a ∈ fixedCluster he hh k := by
  rw [mem_fixedCluster]
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    change k.val ≤ k.val + i.val ∧ k.val + i.val ≤ k.val + h
    omega
  · intro ha
    refine ⟨⟨a.val-k.val, by omega⟩, Fin.ext ?_⟩
    change k.val + (a.val-k.val) = a.val
    omega

theorem internalTable_sum {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) :
    (∑ a, internalTableMap he hh k q a) = fixedSigma he hh k q := by
  classical
  have himage : Finset.univ.image (commonInternalPoint he hh k) = fixedCluster he hh k := by
    ext a
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using
      commonInternalPoint_range he hh k a
  have hs := pairSetSum_embedding (commonInternalPoint he hh k)
    (commonInternalPoint_strictMono he hh k) q Finset.univ
  rw [himage] at hs
  simpa only [pairSetSum, Finset.mem_univ, and_self, ite_true, internalTableMap_apply,
    commonInternalPair, fixedSigma] using hs

def commonNode {e h : ℕ} (he : 0 < e) (_hh : 0 < h) (k : Fin (e + 1)) : CommonPoint (e - 1) :=
  ⟨k.val, by have hk := k.isLt; omega⟩

theorem collapse_node_iff {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (a : CommonPoint (e + h - 1)) :
    commonExternalLabel he hh k a = commonNode he hh k ↔ a ∈ fixedCluster he hh k := by
  rw [mem_fixedCluster]
  constructor
  · intro ha
    have hv := congrArg Fin.val ha
    change collapsePosition k.val h a.val = k.val at hv
    unfold collapsePosition at hv
    omega
  · intro ha
    apply Fin.ext
    change collapsePosition k.val h a.val = k.val
    exact collapsePosition_middle _ _ _ ha.1 ha.2

theorem collapse_strict_of_external {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (a : CommonPair (e + h - 1))
    (ha : ¬(a.val.1 ∈ fixedCluster he hh k ∧ a.val.2 ∈ fixedCluster he hh k)) :
    commonExternalLabel he hh k a.val.1 < commonExternalLabel he hh k a.val.2 := by
  rw [mem_fixedCluster, mem_fixedCluster] at ha
  have hab : a.val.1.val < a.val.2.val := a.property
  change collapsePosition k.val h a.val.1.val < collapsePosition k.val h a.val.2.val
  unfold collapsePosition
  omega

def collapsePreimage {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (A : Finset (CommonPoint (e - 1))) : Finset (CommonPoint (e + h - 1)) := by
  classical
  exact Finset.univ.filter (fun a => commonExternalLabel he hh k a ∈ A)

theorem collapsePreimage_mem {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (A : Finset (CommonPoint (e - 1))) (a : CommonPoint (e + h - 1)) :
    a ∈ collapsePreimage he hh k A ↔ commonExternalLabel he hh k a ∈ A := by
  classical
  simp only [collapsePreimage, Finset.mem_filter, Finset.mem_univ, true_and]

theorem external_pairSetSum_filter {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) (A : Finset (CommonPoint (e - 1))) :
    pairSetSum (externalTableMap he hh k q) A = ∑ a : CommonPair (e + h - 1),
      if commonExternalLabel he hh k a.val.1 ∈ A ∧ commonExternalLabel he hh k a.val.2 ∈ A ∧
        ¬(a.val.1 ∈ fixedCluster he hh k ∧ a.val.2 ∈ fixedCluster he hh k) then q a else 0 := by
  classical
  unfold pairSetSum
  simp only [externalTableMap_apply]
  have hcomm : (∑ b : CommonPair (e - 1), if b.val.1 ∈ A ∧ b.val.2 ∈ A then
      ∑ a : CommonPair (e + h - 1), if commonExternalLabel he hh k a.val.1 = b.val.1 ∧
        commonExternalLabel he hh k a.val.2 = b.val.2 then q a else 0 else 0) =
      ∑ a : CommonPair (e + h - 1), ∑ b : CommonPair (e - 1),
        if commonExternalLabel he hh k a.val.1 = b.val.1 ∧
          commonExternalLabel he hh k a.val.2 = b.val.2 then
          (if b.val.1 ∈ A ∧ b.val.2 ∈ A then q a else 0) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b.val.1 ∈ A ∧ b.val.2 ∈ A
    · simp [hb]
    · simp [hb]
  rw [hcomm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a.val.1 ∈ fixedCluster he hh k ∧ a.val.2 ∈ fixedCluster he hh k
  · have h1 := (collapse_node_iff he hh k a.val.1).mpr ha.1
    have h2 := (collapse_node_iff he hh k a.val.2).mpr ha.2
    have hn (b : CommonPair (e - 1)) : ¬(commonExternalLabel he hh k a.val.1 = b.val.1 ∧
        commonExternalLabel he hh k a.val.2 = b.val.2) := by
      intro hb
      exact (ne_of_lt b.property) (hb.1.symm.trans (h1.trans (h2.symm.trans hb.2)))
    simp [hn, ha]
  · let b : CommonPair (e - 1) := ⟨(commonExternalLabel he hh k a.val.1,
        commonExternalLabel he hh k a.val.2), collapse_strict_of_external he hh k a ha⟩
    have hb (c : CommonPair (e - 1)) : (commonExternalLabel he hh k a.val.1 = c.val.1 ∧
        commonExternalLabel he hh k a.val.2 = c.val.2) ↔ c = b := by
      constructor
      · intro hc
        exact Subtype.ext (Prod.ext hc.1.symm hc.2.symm)
      · rintro rfl
        exact ⟨rfl,rfl⟩
    simp only [hb, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [b, ha, not_false_eq_true, and_true]

/-- The containing-node channel loses exactly sigma_I, with no finite-total constraint. -/
theorem external_pairSetSum {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) (A : Finset (CommonPoint (e - 1))) :
    pairSetSum (externalTableMap he hh k q) A = pairSetSum q (collapsePreimage he hh k A) -
      (if commonNode he hh k ∈ A then fixedSigma he hh k q else 0) := by
  classical
  rw [external_pairSetSum_filter]
  have hs : (∑ a : CommonPair (e + h - 1),
      if commonExternalLabel he hh k a.val.1 ∈ A ∧ commonExternalLabel he hh k a.val.2 ∈ A ∧
        ¬(a.val.1 ∈ fixedCluster he hh k ∧ a.val.2 ∈ fixedCluster he hh k) then q a else 0) +
      (if commonNode he hh k ∈ A then fixedSigma he hh k q else 0) =
      pairSetSum q (collapsePreimage he hh k A) := by
    by_cases hn : commonNode he hh k ∈ A
    · simp only [hn, ite_true, fixedSigma, pairSetSum, collapsePreimage_mem, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a.val.1 ∈ fixedCluster he hh k ∧ a.val.2 ∈ fixedCluster he hh k
      · have h1 := (collapse_node_iff he hh k a.val.1).mpr ha.1
        have h2 := (collapse_node_iff he hh k a.val.2).mpr ha.2
        simp only [ha, not_true_eq_false, and_false, ite_false, ite_true, h1, h2, hn, and_self, zero_add]
      · simp only [ha, not_false_eq_true, and_true, ite_false, add_zero]
    · simp only [hn, ite_false, add_zero, pairSetSum, collapsePreimage_mem]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a.val.1 ∈ fixedCluster he hh k ∧ a.val.2 ∈ fixedCluster he hh k
      · have h1 := (collapse_node_iff he hh k a.val.1).mpr ha.1
        have h2 := (collapse_node_iff he hh k a.val.2).mpr ha.2
        simp only [ha, not_true_eq_false, ite_false, h1, h2, hn, and_self]
      · simp only [ha, not_false_eq_true, and_true]
  linear_combination hs

theorem externalTable_total {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) :
    (∑ a, externalTableMap he hh k q a) = (∑ a, q a) - fixedSigma he hh k q := by
  have hu : collapsePreimage he hh k Finset.univ = Finset.univ := by
    ext a
    simp only [collapsePreimage_mem, Finset.mem_univ]
  have hs := external_pairSetSum he hh k q Finset.univ
  rw [hu] at hs
  simpa only [pairSetSum, Finset.mem_univ, and_self, ite_true] using hs

def fixedProperCluster {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    ProperCluster (e + h - 1) :=
  ⟨⟨(⟨k.val, by have hk := k.isLt; omega⟩,
      ⟨k.val+h, by have hk := k.isLt; omega⟩), by change k.val < k.val+h; omega⟩,
    by change k.val ≠ 0 ∨ k.val+h ≠ e+h-1+1; omega⟩

theorem fixedProperCluster_points {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    clusterPoints (fixedProperCluster he hh k) = fixedCluster he hh k := rfl

def clusterExponent {m : ℕ} (q : CommonParameter m) (I : ProperCluster m) : ℂ :=
  pairSetSum q (clusterPoints I)

/-- Finite label intervals may nest or be disjoint; a shared endpoint is not disjoint. -/
def Compatible {m : ℕ} (I J : ProperCluster m) : Prop :=
  (I.val.val.1 ≤ J.val.val.1 ∧ J.val.val.2 ≤ I.val.val.2) ∨
  (J.val.val.1 ≤ I.val.val.1 ∧ I.val.val.2 ≤ J.val.val.2) ∨
  I.val.val.2 < J.val.val.1 ∨ J.val.val.2 < I.val.val.1

def internalClusterLift {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (J : ProperCluster (h - 1)) : ProperCluster (e + h - 1) :=
  ⟨commonInternalPair he hh k J.val, by
    have h1 := J.val.val.1.isLt; have h2 := J.val.val.2.isLt
    change k.val+J.val.val.1.val ≠ 0 ∨ k.val+J.val.val.2.val ≠ e+h-1+1
    omega⟩

def expandedLeft (k h a : ℕ) : ℕ := if a ≤ k then a else a+h

def expandedRight (k h b : ℕ) : ℕ := if b < k then b else b+h

def externalClusterLift {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (J : ProperCluster (e - 1)) : ProperCluster (e + h - 1) := by
  have h1 := J.val.val.1.isLt; have h2 := J.val.val.2.isLt
  have hab : J.val.val.1.val < J.val.val.2.val := J.val.property
  have hk := k.isLt
  let a : CommonPoint (e+h-1) := ⟨expandedLeft k.val h J.val.val.1.val, by
    unfold expandedLeft; split_ifs <;> omega⟩
  let b : CommonPoint (e+h-1) := ⟨expandedRight k.val h J.val.val.2.val, by
    unfold expandedRight; split_ifs <;> omega⟩
  refine ⟨⟨(a,b), ?_⟩, ?_⟩
  · change expandedLeft k.val h J.val.val.1.val < expandedRight k.val h J.val.val.2.val
    unfold expandedLeft expandedRight
    split_ifs <;> omega
  · have hj := J.property
    change expandedLeft k.val h J.val.val.1.val ≠ 0 ∨
      expandedRight k.val h J.val.val.2.val ≠ e+h-1+1
    unfold expandedLeft expandedRight
    split_ifs <;> omega

theorem internalClusterLift_points {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (J : ProperCluster (h - 1)) :
    clusterPoints (internalClusterLift he hh k J) =
      (clusterPoints J).image (commonInternalPoint he hh k) := by
  classical
  ext a
  rw [clusterPoints_mem, Finset.mem_image]
  change k.val+J.val.val.1.val ≤ a.val ∧ a.val ≤ k.val+J.val.val.2.val ↔ _
  constructor
  · intro ha
    let i : CommonPoint (h-1) := ⟨a.val-k.val, by have hj := J.val.val.2.isLt; omega⟩
    refine ⟨i, (clusterPoints_mem J i).mpr ?_, Fin.ext ?_⟩
    · dsimp [i]
      omega
    · change k.val+(a.val-k.val)=a.val
      omega
  · rintro ⟨i,hi,rfl⟩
    have hv := (clusterPoints_mem J i).mp hi
    change k.val+J.val.val.1.val ≤ k.val+i.val ∧ k.val+i.val ≤ k.val+J.val.val.2.val
    omega

theorem externalClusterLift_points {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (J : ProperCluster (e - 1)) :
    clusterPoints (externalClusterLift he hh k J) = collapsePreimage he hh k (clusterPoints J) := by
  ext a
  rw [clusterPoints_mem, collapsePreimage_mem, clusterPoints_mem]
  change expandedLeft k.val h J.val.val.1.val ≤ a.val ∧
    a.val ≤ expandedRight k.val h J.val.val.2.val ↔
      J.val.val.1.val ≤ collapsePosition k.val h a.val ∧
        collapsePosition k.val h a.val ≤ J.val.val.2.val
  unfold expandedLeft expandedRight collapsePosition
  split_ifs <;> omega

theorem internalClusterLift_compatible {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (J : ProperCluster (h - 1)) :
    Compatible (fixedProperCluster he hh k) (internalClusterLift he hh k J) ∧
      internalClusterLift he hh k J ≠ fixedProperCluster he hh k := by
  constructor
  · left
    have h2 := J.val.val.2.isLt
    change k.val ≤ k.val+J.val.val.1.val ∧ k.val+J.val.val.2.val ≤ k.val+h
    omega
  · intro heq
    have hl := congrArg (fun I : ProperCluster (e+h-1) => I.val.val.1.val) heq
    have hr := congrArg (fun I : ProperCluster (e+h-1) => I.val.val.2.val) heq
    change k.val+J.val.val.1.val = k.val at hl
    change k.val+J.val.val.2.val = k.val+h at hr
    have hp := J.property
    omega

theorem externalClusterLift_compatible {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (J : ProperCluster (e - 1)) :
    Compatible (fixedProperCluster he hh k) (externalClusterLift he hh k J) ∧
      externalClusterLift he hh k J ≠ fixedProperCluster he hh k := by
  have hab : J.val.val.1.val < J.val.val.2.val := J.val.property
  constructor
  · change (k.val ≤ expandedLeft k.val h J.val.val.1.val ∧
        expandedRight k.val h J.val.val.2.val ≤ k.val+h) ∨
      (expandedLeft k.val h J.val.val.1.val ≤ k.val ∧
        k.val+h ≤ expandedRight k.val h J.val.val.2.val) ∨
      k.val+h < expandedLeft k.val h J.val.val.1.val ∨
      expandedRight k.val h J.val.val.2.val < k.val
    unfold expandedLeft expandedRight
    split_ifs <;> omega
  · intro heq
    have hl := congrArg (fun I : ProperCluster (e+h-1) => I.val.val.1.val) heq
    have hr := congrArg (fun I : ProperCluster (e+h-1) => I.val.val.2.val) heq
    change expandedLeft k.val h J.val.val.1.val = k.val at hl
    change expandedRight k.val h J.val.val.2.val = k.val+h at hr
    unfold expandedLeft at hl
    unfold expandedRight at hr
    split_ifs at hl hr <;> omega

theorem internal_cluster_exponent {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) (J : ProperCluster (h - 1)) :
    clusterExponent (internalTableMap he hh k q) J = clusterExponent q (internalClusterLift he hh k J) := by
  rw [clusterExponent, clusterExponent, internalClusterLift_points]
  exact pairSetSum_embedding (commonInternalPoint he hh k) (commonInternalPoint_strictMono he hh k) q (clusterPoints J)

theorem external_cluster_exponent {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) (J : ProperCluster (e - 1)) :
    clusterExponent (externalTableMap he hh k q) J = clusterExponent q (externalClusterLift he hh k J) -
      (if commonNode he hh k ∈ clusterPoints J then fixedSigma he hh k q else 0) := by
  rw [clusterExponent, clusterExponent, externalClusterLift_points]
  exact external_pairSetSum he hh k q (clusterPoints J)

theorem external_cluster_without_node {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) (J : ProperCluster (e - 1))
    (hn : commonNode he hh k ∉ clusterPoints J) :
    clusterExponent (externalTableMap he hh k q) J = clusterExponent q (externalClusterLift he hh k J) := by
  rw [external_cluster_exponent, ite_eq_right hn, sub_zero]

theorem external_cluster_with_node {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) (J : ProperCluster (e - 1))
    (hn : commonNode he hh k ∈ clusterPoints J) :
    clusterExponent (externalTableMap he hh k q) J = clusterExponent q (externalClusterLift he hh k J) - fixedSigma he hh k q := by
  rw [external_cluster_exponent, ite_eq_left hn]

theorem external_cluster_on_cut {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) (J : ProperCluster (e - 1)) (hcut : fixedSigma he hh k q = 0) :
    clusterExponent (externalTableMap he hh k q) J = clusterExponent q (externalClusterLift he hh k J) := by
  rw [external_cluster_exponent, hcut]
  simp only [ite_self, sub_zero]

end
end YMEYM.LowerCompatibleChannels20261008
