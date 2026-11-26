import YMEYM.BGInteriorVertexCut20261008

/-! The second word's marked block follows from literal permutation support.
Neither second-word Nodup nor second-word freshness is a generic-cut input. -/
noncomputable section
namespace YMEYM.BGSecondWordSupport20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorChannels20261008 BGInteriorVertexCut20261008
variable {K : Type*} [Field K]

/-- Two ordered sublists of one nodup word retain the common order. -/
theorem sublist_of_common_nodup {A J C : List ℕ}
    (hA : A.Nodup) (hJ : J.Sublist A) (hC : C.Sublist A) (hJC : J ⊆ C) :
    J.Sublist C := by
  induction hJ generalizing C with
  | slnil => exact List.nil_sublist _
  | @cons J A a hJ ih =>
    cases hC with
    | @cons C A b hC => exact ih (List.nodup_cons.mp hA).2 hC hJC
    | @cons_cons C A b hC =>
      apply List.Sublist.cons
      apply ih (List.nodup_cons.mp hA).2 hC
      intro x hx
      have hxa : x ≠ a := by
        intro he
        exact (List.nodup_cons.mp hA).1 (he ▸ hJ.mem hx)
      simpa only [List.mem_cons, hxa, false_or] using hJC hx
  | @cons_cons J A a hJ ih =>
    cases hC with
    | @cons C A b hC =>
      have ha : a ∈ C := hJC (by simp)
      exact ((List.nodup_cons.mp hA).1 (hC.mem ha)).elim
    | @cons_cons C A b hC =>
      apply List.Sublist.cons_cons
      apply ih (List.nodup_cons.mp hA).2 hC
      intro x hx
      have hxa : x ≠ a := by
        intro he
        exact (List.nodup_cons.mp hA).1 (he ▸ hJ.mem hx)
      have hxC : x ∈ a :: C := hJC (List.mem_cons_of_mem a hx)
      simpa only [List.mem_cons, hxa, false_or] using hxC

/-- Every block is an ordered sublist of its literal concatenation. -/
theorem block_sublist_flatten (blocks : List (List ℕ)) (C : List ℕ)
    (hC : C ∈ blocks) : C.Sublist blocks.flatten := by
  induction blocks with
  | nil => simp at hC
  | cons B blocks ih =>
    simp only [List.mem_cons] at hC
    simp only [List.flatten_cons]
    rcases hC with rfl | hC
    · exact List.sublist_append_left _ _
    · exact (ih hC).trans (List.sublist_append_right _ _)

/-- Global support derives the second word's uniqueness and fresh node. -/
theorem supported_second_word_nodup_fresh (A B : List ℕ) (q : ℕ)
    (hA : A.Nodup) (hq : q ∉ A) (hp : B.Perm A) : B.Nodup ∧ q ∉ B := by
  exact ⟨hp.nodup_iff.mpr hA, fun hb => hq (hp.mem_iff.mp hb)⟩

/-- If a supported child contains all I labels, its corresponding ordered
second child contains the entire literal contiguous J, in J's order. -/
theorem corresponding_second_child_contains_cut
    (X I Z U J V P C : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hB : (U ++ J ++ V).Perm (X ++ I ++ Z))
    (hJI : J.Perm I) (hIP : I.Sublist P) (hCP : C.Perm P)
    (hC : C.Sublist (U ++ J ++ V)) : J.Sublist C := by
  apply sublist_of_common_nodup (hB.nodup_iff.mpr hA)
    ((List.sublist_append_right U J).trans (List.sublist_append_left _ V)) hC
  intro x hx
  exact hCP.mem_iff.mpr (hIP.mem (hJI.mem_iff.mp hx))

/-- Componentwise child permutations give the original global support even
when the second blocks have been permuted by a literal signed monomial. -/
theorem matched_blocks_global_support
    (as bs cs : List (List ℕ)) (hcs : cs.Perm bs)
    (hm : List.Forall₂ List.Perm cs as) : bs.flatten.Perm as.flatten := by
  exact hcs.symm.flatten.trans (List.Perm.flatten_congr hm)

/-- Locate a corresponding supported child without changing multiplicity. -/
theorem forall₂_perm_corresponding_child
    (as cs : List (List ℕ)) (hm : List.Forall₂ List.Perm cs as)
    (P : List ℕ) (hP : P ∈ as) : ∃ C ∈ cs, C.Perm P := by
  induction hm with
  | nil => simp at hP
  | @cons C P₀ cs as hp hm ih =>
    simp only [List.mem_cons] at hP
    rcases hP with rfl | hP
    · exact ⟨C, by simp, hp⟩
    · obtain ⟨D, hD, hd⟩ := ih hP
      exact ⟨D, by simp [hD], hd⟩

/-- Any supported matching of actual partitions preserves the full marked
second block. No second-word Nodup or global permutation is assumed here. -/
theorem matched_blocks_second_cut
    (X I Z U J V : List ℕ) (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (as bs cs : List (List ℕ)) (ha : as.flatten = X ++ I ++ Z)
    (hb : bs.flatten = U ++ J ++ V) (hcs : cs.Perm bs)
    (hm : List.Forall₂ List.Perm cs as)
    (hcut : ∃ P ∈ as, I.Sublist P) : ∃ C ∈ bs, J.Sublist C := by
  have hglobal : (U ++ J ++ V).Perm (X ++ I ++ Z) := by
    simpa only [ha, hb] using matched_blocks_global_support as bs cs hcs hm
  obtain ⟨P, hP, hIP⟩ := hcut
  obtain ⟨C, hC, hCP⟩ := forall₂_perm_corresponding_child as cs hm P hP
  have hCb : C ∈ bs := hcs.mem_iff.mp hC
  refine ⟨C, hCb, ?_⟩
  apply corresponding_second_child_contains_cut X I Z U J V P C hA hglobal hJI hIP hCP
  simpa only [hb] using block_sublist_flatten bs C hCb

/-- Literal phi support, in both components, is derived from its definition. -/
theorem phi_nonzero_perm (s : ℕ → ℕ → K) (P C : List ℕ)
    (h : phi s P C ≠ (0, 0)) : C.Perm P := by
  by_contra hp
  exact h (phi_zero_of_not_perm s hp)

/-- The supported monomial branch derives the unique global word; there is
no extra second-word support hypothesis at the final grouping interface. -/
theorem matched_phi_second_cut
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (as bs cs : List (List ℕ)) (ha : as.flatten = X ++ I ++ Z)
    (hb : bs.flatten = U ++ J ++ V) (hcs : cs.Perm bs)
    (hm : List.Forall₂ (fun C P => phi s P C ≠ (0, 0)) cs as)
    (hcut : ∃ P ∈ as, I.Sublist P) : ∃ C ∈ bs, J.Sublist C := by
  apply matched_blocks_second_cut X I Z U J V hA hJI as bs cs ha hb hcs
    (hm.imp (fun C P h => phi_nonzero_perm s P C h)) hcut

/-- The same actual monomial support derives second-word freshness. -/
theorem matched_phi_second_word_nodup_fresh
    (s : ℕ → ℕ → K) (A B : List ℕ) (q : ℕ)
    (hA : A.Nodup) (hq : q ∉ A)
    (as bs cs : List (List ℕ)) (ha : as.flatten = A) (hb : bs.flatten = B)
    (hcs : cs.Perm bs)
    (hm : List.Forall₂ (fun C P => phi s P C ≠ (0, 0)) cs as) :
    B.Nodup ∧ q ∉ B := by
  apply supported_second_word_nodup_fresh A B q hA hq
  simpa only [ha,hb] using matched_blocks_global_support as bs cs hcs
    (hm.imp (fun C P h => phi_nonzero_perm s P C h))

/-- A contracted node-containing child cannot pair with a node-free child. -/
theorem phi_zero_of_node_left_only (s : ℕ → ℕ → K) (P C : List ℕ) (q : ℕ)
    (hP : q ∈ P) (hC : q ∉ C) : phi s P C = (0, 0) := by
  apply phi_zero_of_not_perm s
  intro hp
  exact hC (hp.mem_iff.mpr hP)

/-- The same literal support exclusion in the other row/column direction. -/
theorem phi_zero_of_node_right_only (s : ℕ → ℕ → K) (P C : List ℕ) (q : ℕ)
    (hP : q ∉ P) (hC : q ∈ C) : phi s P C = (0, 0) := by
  apply phi_zero_of_not_perm s
  intro hp
  exact hP (hp.mem_iff.mp hC)

end YMEYM.BGSecondWordSupport20261008
