import YMEYM.Round8DRSeeds
import YMEYM.ActualVectorCutCollapsed

/-! The anchor-state contraction of the rooted lower YM trees. -/
set_option autoImplicit false

namespace PionProjection.Residues
noncomputable section

open YMEYM Matrix TensorGenerators275 DRFrame
open ActualVectorCutCollapsed ActualVectorCutCollapsedWords ActualVectorCutSewing ActualVectorNodeLinear

variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

theorem projectedTree_congr_labels (G : Matrix σ σ K) (k l : ℕ → σ → K) (i j : ℕ)
    (w : List ℕ) (h : ∀ r ∈ w, k r = l r) :
    projectedTree G k i j w = projectedTree G l i j w := by
  by_cases hw : w = []
  · subst w
    simp [projectedTree, ymAmp, numer, numerWith, splits2_nil, splits3_nil, dot_zero_left]
  · obtain ⟨v, r, rfl⟩ : ∃ v r, w = v ++ [r] := ⟨w.dropLast, w.getLast hw, (List.dropLast_concat_getLast hw).symm⟩
    simp only [projectedTree, ymAmp_append_singleton]
    have he : k r = l r := h r (by simp)
    rw [he]
    congr 1
    apply numer_congr_on_word
    · intro a ha
      rw [h a (List.mem_append_left _ ha)]
    · intro a ha
      rw [h a (List.mem_append_left _ ha)]

theorem contract_sandwich {pre tail post : List ℕ} {head node : ℕ}
    (h : (pre ++ (head :: tail) ++ post).Nodup) :
    contract head tail node (pre ++ (head :: tail) ++ post) = pre ++ [node] ++ post := by
  obtain ⟨hL, hR⟩ := outside_of_nodup_sandwich h
  have hI := (List.nodup_append'.mp (List.nodup_append'.mp h).1).2.1
  rw [contract_append, contract_append, contract_eq_of_outside head node tail hL,
    contract_cut head node tail (List.nodup_cons.mp hI).1, contract_eq_of_outside head node tail hR]

private theorem left_anchor_factor (G : Matrix σ σ K) (k : ℕ → σ → K) (i j : ℕ) (I : List ℕ)
    (hj : j ∉ I) (h0 : 0 ∉ I) :
    dot (drMetric G) (numer (drMetric G) (fun r => phys (k r)) (drPol k i j) I) anchor =
      projectedTree G (Function.update k 0 (-(mom k I))) i 0 (I ++ [0]) := by
  unfold projectedTree
  rw [ymAmp_append_singleton]
  simp only [or_true, ite_true]
  congr 1
  apply numer_congr_on_word
  · intro a ha
    have hne : a ≠ 0 := fun h => h0 (h ▸ ha)
    simp only [Function.update_of_ne hne]
  · intro a ha
    have hne : a ≠ 0 := fun h => h0 (h ▸ ha)
    have hnj : a ≠ j := fun h => hj (h ▸ ha)
    simp only [drPol, Function.update_of_ne hne, hne, hnj, or_false]

theorem sew_anchor (G : Matrix σ σ K) (k : ℕ → σ → K) (i j root : ℕ)
    (pre I post : List ℕ) (hW : (pre ++ I ++ post ++ [root]).Nodup)
    (h0 : 0 ∉ pre ++ I ++ post ++ [root]) (hi : i ∈ I) (hj : j ∈ pre ++ post ++ [root]) :
    ymAmp (drMetric G) (cutMom (fun r => phys (k r)) I 0) (cutPol (drMetric G)
      (fun r => phys (k r)) (drPol k i j) I 0) (pre ++ [0] ++ post ++ [root]) =
      projectedTree G (Function.update k 0 (-(mom k I))) i 0 (I ++ [0]) *
      projectedTree G (Function.update k 0 (mom k I)) 0 j (pre ++ [0] ++ post ++ [root]) := by
  let M := drMetric G
  let p := fun r => phys (k r)
  let e := drPol k i j
  have hW' : (pre ++ I ++ (post ++ [root])).Nodup := by simpa only [List.append_assoc] using hW
  obtain ⟨hpre, hpost⟩ := outside_of_nodup_sandwich hW'
  have hI : I.Nodup := (List.nodup_append'.mp (List.nodup_append'.mp hW').1).2.1
  have hjI : j ∉ I := by
    rcases List.mem_append.mp (show j ∈ pre ++ (post ++ [root]) from by simpa only [List.append_assoc] using hj) with h | h
    · exact hpre j h
    · exact hpost j h
  have h0I : 0 ∉ I := fun h => h0 (by simp [h])
  have h0P : 0 ∉ pre := fun h => h0 (by simp [h])
  have h0Q : 0 ∉ post := fun h => h0 (by simp [h])
  have hk : root ≠ 0 := fun h => h0 (by simp [h])
  have hPQ : (pre ++ post).Nodup := by
    have hh : List.Sublist (pre ++ post) (pre ++ I ++ post ++ [root]) :=
      ((List.sublist_append_left pre I).append_right post).trans
        (List.sublist_append_left _ _)
    exact hh.nodup hW
  have hRoot : (pre ++ [0] ++ post).Nodup := by
    rw [List.nodup_append']
    refine ⟨?_, (List.nodup_append'.mp hPQ).2.1, ?_⟩
    · simp [List.nodup_append', (List.nodup_append'.mp hPQ).1, List.disjoint_left, h0P]
    · intro a ha hb
      rcases List.mem_append.mp ha with ha | ha
      · exact List.disjoint_of_nodup_append hPQ ha hb
      · have hh := List.mem_singleton.mp ha
        exact h0Q (hh ▸ hb)
  let L := dot M (numer M p e I) (anchor : DRIndex σ → K)
  have hL : L = projectedTree G (Function.update k 0 (-(mom k I))) i 0 (I ++ [0]) :=
    left_anchor_factor G k i j I hjI h0I
  let F := ymNodeFunctional M (cutMom p I 0) e 0 root (pre ++ [0] ++ post) hRoot (by simp) hk
  have hF : F anchor = projectedTree G (Function.update k 0 (mom k I)) 0 j (pre ++ [0] ++ post ++ [root]) := by
    have hm (r : ℕ) : cutMom p I 0 r = phys (Function.update k 0 (mom k I) r) := by
      by_cases h : r = 0
      · subst r; simp [cutMom, p, mom_phys]
      · simp [cutMom, p, Function.update_of_ne h]
    have hp (r : ℕ) (hr : r ∈ pre ++ [0] ++ post ++ [root]) :
        Function.update e 0 (anchor : DRIndex σ → K) r = drPol (Function.update k 0 (mom k I)) 0 j r := by
      by_cases h : r = 0
      · subst r; simp [drPol]
      · have hh : r ∈ pre ∨ r ∈ post ++ [root] := by
          simp only [List.mem_append, List.mem_singleton, h, or_false] at hr ⊢
          tauto
        have hrI : r ∉ I := hh.elim (hpre r) (hpost r)
        have hri : r ≠ i := fun hi' => hrI (hi' ▸ hi)
        simp [e, drPol, Function.update_of_ne h, h, hri]
    simp only [F, ymNodeFunctional_apply, projectedTree, ymAmp_append_singleton]
    change dot M (numer M (cutMom p I 0) (Function.update e 0 anchor) (pre ++ [0] ++ post))
      (Function.update e 0 anchor root) = _
    rw [hp root (by simp)]
    congr 1
    apply numer_congr_on_word
    · intro r _; exact hm r
    · intro r hr; exact hp r (List.mem_append_left _ hr)
  change F (numer M p e I) = _
  rw [(single_anchor_current G k i j I hI hi hjI).1]
  change F (L • (anchor : DRIndex σ → K)) = _
  rw [map_smul, hF, hL, smul_eq_mul]

end
end PionProjection.Residues
