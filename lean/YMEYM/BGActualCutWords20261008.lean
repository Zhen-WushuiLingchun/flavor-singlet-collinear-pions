import YMEYM.BGRecursiveLowerDictionary20261008
import YMEYM.BGActualReference20261008
import YMEYM.BGPolynomialCutSpecialization20261008

/-! Exact finite-label words for the original lower Hamilton orders. -/
noncomputable section
namespace YMEYM.BGActualCutWords20261008
set_option autoImplicit false
set_option maxHeartbeats 4000000
open YMEYM.ActualPeriodTransport20261007 YMEYM.BGCommonPairDictionary20261008
open YMEYM.BGLowerCollapsedDictionary20261008 YMEYM.BGRecursiveLowerDictionary20261008
open YMEYM.LowerPairTables20261008 YMEYM.LowerAtlasOrders20261008
open YMEYM.LowerCompatibleChannels20261008 YMEYM.HamiltonBlockDecomposition20261007
open YMEYM.ActualSubtreeClusters20261008
open YMEYM.BGRawPhase20261008 YMEYM.BGActualReference20261008
open YMEYM.DiskPeriodBG YMEYM.BGRightCut140

def firstPrefix {e : ℕ} (k : Fin (e+1)) : List ℕ := List.range' 1 k.val
def firstCut {e h : ℕ} (k : Fin (e+1)) : List ℕ := List.range' (k.val+1) (h+1)
def firstPostfix {e h : ℕ} (k : Fin (e+1)) : List ℕ := List.range' (k.val+h+2) (e-k.val)

theorem first_domain_decomposition {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) :
    domainWord (e+h-1) = firstPrefix k ++ firstCut (h:=h) k ++ firstPostfix (h:=h) k := by
  have hk := k.isLt
  unfold domainWord firstPrefix firstCut firstPostfix
  rw [show k.val+1=1+k.val by omega,
    show k.val+h+2=1+k.val+(h+1) by omega,
    List.range'_append_1, show 1+k.val+(h+1)=1+(k.val+(h+1)) by omega,
    List.range'_append_1]
  congr 1
  omega

theorem internal_first_word {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) :
    (List.finRange (h-1+2)).map (fun a => finiteLabel (commonInternalPoint he hh k a)) =
      firstCut (h:=h) k := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, firstCut, List.length_range']
    omega
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_finRange, firstCut, List.getElem_range',
      finiteLabel, commonInternalPoint, Fin.val_cast]
    omega

theorem external_first_word {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) :
    (List.finRange (e-1+2)).map (exteriorBGLabel he hh k) =
      firstPrefix k ++ [freshNodeLabel e h] ++ firstPostfix (h:=h) k := by
  have hk := k.isLt
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, List.length_append, List.length_singleton,
      firstPrefix, firstPostfix, List.length_range']
    omega
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_finRange]
    by_cases hik : i < k.val
    · rw [List.getElem_append_left (by simp [firstPrefix]; omega),
        List.getElem_append_left (by simp [firstPrefix]; omega)]
      simp [exteriorBGLabel, commonNode, exteriorRepresentative, finiteLabel, firstPrefix,
        ne_of_lt hik, hik, Nat.add_comm]
    · by_cases hieq : i = k.val
      · subst i
        rw [List.getElem_append_left (by simp [firstPrefix]),
          List.getElem_append_right (by simp [firstPrefix])]
        simp [exteriorBGLabel, commonNode, firstPrefix]
      · rw [List.getElem_append_right (by simp [firstPrefix]; omega)]
        simp [exteriorBGLabel, commonNode, exteriorRepresentative, finiteLabel, firstPrefix,
          firstPostfix, hieq, hik]
        omega

def cutPointWord {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) :
    List (CommonPoint (e+h-1)) :=
  (List.finRange (h-1+2)).map (commonInternalPoint he hh k)

theorem cutPointWord_labels {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) :
    (cutPointWord he hh k).map finiteLabel = firstCut (h:=h) k := by
  simpa only [cutPointWord,List.map_map,Function.comp_def] using internal_first_word he hh k

theorem cutPointWord_nodup {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) :
    (cutPointWord he hh k).Nodup :=
  (List.nodup_finRange _).map (commonInternalPoint_strictMono he hh k).injective

theorem cutPointWord_set {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) :
    (cutPointWord he hh k).toFinset = clusterPoints (fixedProperCluster he hh k) := by
  classical
  ext a
  rw [fixedProperCluster_points, List.mem_toFinset, cutPointWord, List.mem_map]
  simpa only [List.mem_finRange, true_and] using commonInternalPoint_range he hh k a

theorem firstCut_two_le {e h : ℕ} (hh : 0 < h) (k : Fin (e+1)) :
    2 ≤ (firstCut (h:=h) k).length := by
  simp only [firstCut,List.length_range']
  omega

theorem freshNode_not_parent {e h : ℕ} (he : 0 < e) (hh : 0 < h) :
    freshNodeLabel e h ∉ domainWord (e+h-1) := by
  simp only [domainWord,List.mem_range',freshNodeLabel]
  omega

theorem clusterBGWord_perm_firstCut {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) :
    (clusterBGWord he hh k).Perm (firstCut (h:=h) k) := by
  rw [← cutPointWord_labels he hh k]
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (cutPointWord_nodup he hh k)).mpr
  intro a
  rw [Finset.mem_toList,← List.mem_toFinset,cutPointWord_set,fixedProperCluster_points]

theorem collapsedTable_perm {K : Type*} [Field K] (s : ℕ → ℕ → K)
    (I J : List ℕ) (node : ℕ) (hIJ : I.Perm J) :
    collapsedTable s I node = collapsedTable s J node := by
  funext i j
  unfold collapsedTable
  split_ifs
  · rfl
  · exact (hIJ.map _).sum_eq
  · exact (hIJ.map _).sum_eq
  · rfl

theorem integrandWord_map {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) :
    integrandWord Q = (List.ofFn Q).map finiteLabel := by
  simp only [integrandWord,List.map_ofFn,Function.comp_def]

theorem internal_point_restore {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (a : CommonPoint (e+h-1)) (ha : a ∈ fixedCluster he hh k) :
    commonInternalPoint he hh k (commonInternalLabel hh k a) = a := by
  have ha' := (mem_fixedCluster he hh k a).mp ha
  apply Fin.ext
  change k.val + min (a.val-k.val) h = a.val
  omega

theorem internal_label_restore {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (a : CommonPoint (e+h-1)) (ha : a ∈ fixedCluster he hh k) :
    k.val + finiteLabel (commonInternalLabel hh k a) = finiteLabel a := by
  rw [← finiteLabel_internal he hh k,internal_point_restore he hh k a ha]

theorem exterior_label_restore {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (a : CommonPoint (e+h-1)) (ha : a ∉ fixedCluster he hh k) :
    exteriorNatLabel (h:=h) k (finiteLabel (commonExternalLabel he hh k a)) = finiteLabel a := by
  have hn : commonExternalLabel he hh k a ≠ commonNode he hh k :=
    fun heq => ha ((collapse_node_iff he hh k a).mp heq)
  rw [exteriorNatLabel_finite he hh k,exteriorBGLabel,ite_eq_right hn]
  exact congrArg finiteLabel ((collapse_nonnode_iff he hh k a _ hn).mp rfl).symm

theorem exterior_label_node {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (a : CommonPoint (e+h-1)) (ha : a ∈ fixedCluster he hh k) :
    exteriorNatLabel (h:=h) k (finiteLabel (commonExternalLabel he hh k a)) = freshNodeLabel e h := by
  rw [exteriorNatLabel_finite he hh k,exteriorBGLabel,
    ite_eq_left ((collapse_node_iff he hh k a).mpr ha)]

theorem internal_second_word {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    (integrandWord (fixedInternalOrder he hh k Q lo hi hlohi hmem)).map (fun i => k.val+i) =
      (intervalBlock Q lo hi hlohi).map finiteLabel := by
  rw [integrandWord_map,fixedInternalOrder_word,fixedInternalWord,List.map_map,List.map_map]
  apply List.map_congr_left
  intro a ha
  obtain ⟨j,hjlo,hjhi,rfl⟩ := (mem_intervalBlock_iff Q lo hi hlohi a).mp ha
  exact internal_label_restore he hh k (Q j) ((hmem j).mpr ⟨hjlo,hjhi⟩)

theorem external_second_word {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    (integrandWord (fixedExternalOrder he hh k Q lo hi hlohi hmem)).map (exteriorNatLabel (h:=h) k) =
      (intervalPrefix Q lo).map finiteLabel ++ [freshNodeLabel e h] ++
        (intervalPostfix Q hi).map finiteLabel := by
  rw [integrandWord_map,fixedExternalOrder_word,fixedExternalWord,List.map_map,List.map_map]
  unfold fixedContractedLabels
  rw [List.map_append,List.map_append,List.map_singleton]
  have hp : (intervalPrefix Q lo).map
      (fun a => exteriorNatLabel (h:=h) k (finiteLabel (commonExternalLabel he hh k a))) =
      (intervalPrefix Q lo).map finiteLabel := by
    apply List.map_congr_left
    intro a ha
    exact exterior_label_restore he hh k a (intervalPrefix_not_mem Q _ lo hi hmem a ha)
  have hz : (intervalPostfix Q hi).map
      (fun a => exteriorNatLabel (h:=h) k (finiteLabel (commonExternalLabel he hh k a))) =
      (intervalPostfix Q hi).map finiteLabel := by
    apply List.map_congr_left
    intro a ha
    exact exterior_label_restore he hh k a (intervalPostfix_not_mem Q _ lo hi hmem a ha)
  have hn := exterior_label_node he hh k (Q lo) ((hmem lo).mpr ⟨le_rfl,hlohi⟩)
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) hp (congrArg (fun x => [x]) hn)) hz

theorem secondCut_perm_firstCut {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    ((intervalBlock Q lo hi hlohi).map finiteLabel).Perm (firstCut (h:=h) k) := by
  rw [← cutPointWord_labels he hh k]
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup (intervalBlock_nodup Q Q.injective lo hi hlohi)
    (cutPointWord_nodup he hh k)).mpr
  intro a
  rw [← List.mem_toFinset,← List.mem_toFinset,
    intervalBlock_pointSet Q _ lo hi hlohi hmem (fun a _ => Q.surjective a),
    cutPointWord_set,fixedProperCluster_points]

theorem second_domain_decomposition {e h : ℕ} (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi) :
    integrandWord Q = (intervalPrefix Q lo).map finiteLabel ++
      (intervalBlock Q lo hi hlohi).map finiteLabel ++ (intervalPostfix Q hi).map finiteLabel := by
  rw [integrandWord_map,ofFn_interval_decomposition Q lo hi hlohi,List.map_append,List.map_append]

/-- A nonempty literal contiguous block of the actual finite word occupies
exactly the corresponding closed interval of positions. -/
theorem occupiesInterval_of_word_block {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n+1) → A) (hQ : Function.Injective Q) (U J V : List A)
    (he : List.ofFn Q = U ++ J ++ V) (hJ : J ≠ []) :
    YMEYM.HamiltonIntervalCriterion20261005.occupiesInterval Q J.toFinset := by
  classical
  have hl : n+1=U.length+J.length+V.length := by
    simpa only [List.length_ofFn,List.length_append] using congrArg List.length he
  have hjpos : 0 < J.length := List.length_pos_iff.mpr hJ
  let lo : Fin (n+1) := ⟨U.length,by omega⟩
  let hi : Fin (n+1) := ⟨U.length+J.length-1,by omega⟩
  have hg (i : ℕ) (hiJ : i < J.length) :
      Q ⟨U.length+i,by omega⟩ = J[i] := by
    have hget : (List.ofFn Q)[U.length+i]'(by simp only [List.length_ofFn]; omega) = J[i] := by
      simp only [he]
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
    simpa only [List.getElem_ofFn] using hget
  refine ⟨lo,hi,by change U.length ≤ U.length+J.length-1; omega,?_⟩
  intro j
  rw [List.mem_toFinset]
  constructor
  · intro hj
    obtain ⟨i,hiJ,heJ⟩ := List.mem_iff_getElem.mp hj
    have hidx := congrArg Fin.val (hQ ((hg i hiJ).trans heJ))
    change U.length+i = j.val at hidx
    change U.length ≤ j.val ∧ j.val ≤ U.length+J.length-1
    omega
  · intro hj
    change U.length ≤ j.val ∧ j.val ≤ U.length+J.length-1 at hj
    have hiJ : j.val-U.length < J.length := by omega
    have hidx : (⟨U.length+(j.val-U.length),by omega⟩ : Fin (n+1)) = j := by
      apply Fin.ext
      change U.length+(j.val-U.length)=j.val
      omega
    have hp := hg (j.val-U.length) hiJ
    rw [hidx] at hp
    exact hp.symm ▸ List.getElem_mem hiJ

/-- This is the precise finite-label block criterion required by the literal
BG second-word support predicate; all set/order information is recovered. -/
theorem literal_second_cut_implies_interval {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (hcut : ∃ U J V, integrandWord Q = U ++ J ++ V ∧ J.Perm (firstCut (h:=h) k)) :
    YMEYM.HamiltonIntervalCriterion20261005.occupiesInterval Q (fixedCluster he hh k) := by
  classical
  obtain ⟨U,J,V,heQ,hperm⟩ := hcut
  rw [integrandWord_map] at heQ
  obtain ⟨UJ',V',he',hUJ,hV⟩ := List.map_eq_append_iff.mp heQ
  obtain ⟨U',J',heUJ,hU,hJ⟩ := List.map_eq_append_iff.mp hUJ
  rw [heUJ] at he'
  rw [← hJ,← cutPointWord_labels he hh k] at hperm
  have hp : J'.Perm (cutPointWord he hh k) := by
    exact (List.map_perm_map_iff finiteLabel_injective).mp hperm
  have hjne : J' ≠ [] := by
    intro hjzero
    have hlen := hp.length_eq
    rw [hjzero] at hlen
    simp only [List.length_nil,cutPointWord,List.length_map,List.length_finRange] at hlen
    omega
  have hset : J'.toFinset=fixedCluster he hh k := by
    calc
      J'.toFinset=(cutPointWord he hh k).toFinset := by
        ext a
        simpa only [List.mem_toFinset] using hp.mem_iff (a:=a)
      _ = fixedCluster he hh k := by rw [cutPointWord_set,fixedProperCluster_points]
  simpa only [hset] using occupiesInterval_of_word_block Q Q.injective U' J' V' he' hjne

theorem interval_implies_literal_second_cut {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (hinterval : YMEYM.HamiltonIntervalCriterion20261005.occupiesInterval Q (fixedCluster he hh k)) :
    ∃ U J V, integrandWord Q = U ++ J ++ V ∧ J.Perm (firstCut (h:=h) k) := by
  obtain ⟨lo,hi,hlohi,hmem⟩ := hinterval
  exact ⟨(intervalPrefix Q lo).map finiteLabel,(intervalBlock Q lo hi hlohi).map finiteLabel,
    (intervalPostfix Q hi).map finiteLabel,second_domain_decomposition Q lo hi hlohi,
    secondCut_perm_firstCut he hh k Q lo hi hlohi hmem⟩

end YMEYM.BGActualCutWords20261008
