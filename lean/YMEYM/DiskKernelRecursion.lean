import YMEYM.DiskLeadingInsertion

/-! The literal momentum kernel admits a recursion in either word. -/
set_option autoImplicit false
namespace YMEYM.DiskKernelRecursion
open DiskPeriodBG DiskKernelRows
variable {K : Type*} [Field K]

theorem split_of_mem (i : ℕ) (B : List ℕ) (h : i∈B) : ∃ L R,B=L++i::R := by
  induction B with
  | nil => simp at h
  | cons b B ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[],B,rfl⟩
    · obtain ⟨L,R,hLR⟩ := ih h
      exact ⟨b::L,R,by simp [hLR]⟩

theorem left_last (s : ℕ → ℕ → K) (A L R : List ℕ) (j : ℕ) (hj : j∉L) :
    Srec s (A++[j]) (L++j::R) =
      (sp s 1 j+(L.map fun b => sp s b j).sum)*Srec s A (L++R) := by
  have ht : (L++j::R).take ((L++j::R).idxOf j) = L := by
    rw [List.idxOf_append_of_notMem hj]
    simp
  have he : (L++j::R).erase j = L++R := by
    rw [List.erase_append_right _ hj]
    simp
  unfold Srec
  rw [List.reverse_append]
  change SrecAux s (j::A.reverse) (L++j::R)=_
  rw [SrecAux,if_pos (by simp),ht,he]

theorem last_not_prefix (A : List ℕ) (i : ℕ) (hn : (A++[i]).Nodup) : i∉A := by
  intro h
  exact (List.nodup_append.mp hn).2.2 i h i (by simp) rfl

theorem right_last (s : ℕ → ℕ → K) (U V B : List ℕ) (j : ℕ)
    (hn : (U++j::V).Nodup) (hp : (U++j::V).Perm (B++[j])) :
    Srec s (U++j::V) (B++[j]) =
      (sp s 1 j+(U.map fun i => sp s i j).sum)*Srec s (U++V) B := by
  induction V using List.reverseRecOn generalizing B with
  | nil =>
    have hj := last_not_prefix U j hn
    have hBj := last_not_prefix B j (hp.nodup_iff.mp hn)
    rw [left_last s U B [] j hBj]
    have hperm : U.Perm B := by
      have he := hp.erase j
      simpa [List.erase_append_right _ hj,List.erase_append_right _ hBj] using he
    rw [(hperm.map (fun i => sp s i j)).sum_eq]
    simp
  | append_singleton V i ih =>
    have hshape : U++j::(V++[i]) = (U++j::V)++[i] := by simp
    have hi := last_not_prefix (U++j::V) i (hshape ▸ hn)
    have hij : i≠j := by intro h;subst i;exact hi (by simp)
    have hiB : i∈B := by
      have hmem := hp.mem_iff.mp (show i∈U++j::(V++[i]) by simp)
      simpa [hij] using hmem
    obtain ⟨L,R,rfl⟩ := split_of_mem i B hiB
    have hnB : (L++i::R).Nodup := (hp.nodup_iff.mp hn).of_append_left
    have hiL : i∉L := by
      intro h
      exact (List.nodup_append.mp hnB).2.2 i h i (by simp) rfl
    have hsmall : (U++j::V).Perm ((L++R)++[j]) := by
      have he := hp.erase i
      rw [hshape,List.erase_append_right _ hi] at he
      rw [List.erase_append_left [j] (show i∈L++i::R by simp),List.erase_append_right _ hiL] at he
      simpa using he
    have hnsmall : (U++j::V).Nodup := (hshape ▸ hn).of_append_left
    have hleft := left_last s (U++j::V) L (R++[j]) i hiL
    have hright := left_last s (U++V) L R i hiL
    rw [hshape]
    have hbshape : (L++i::R)++[j] = L++i::(R++[j]) := by simp
    rw [hbshape,hleft]
    have he := ih (L++R) hnsmall hsmall
    simp only [List.append_assoc] at he
    rw [he]
    have hashape : U++(V++[i])=(U++V)++[i] := by simp
    rw [hashape,hright]
    ring

end YMEYM.DiskKernelRecursion
