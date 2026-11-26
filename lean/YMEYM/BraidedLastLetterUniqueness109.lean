import YMEYM.BraidedLastLetterKernel109

/-! Fixed-last-letter uniqueness for finite words over the truncated phase ring. -/
set_option autoImplicit false
namespace YMEYM.BraidedLastLetter109
noncomputable section
open DiskPeriodBG CayleyRowIdentity TruncatedPhase095

variable {K : Type*} [Field K] [CharZero K]

def CosWard (s : ℕ → ℕ → K) (i : ℕ) (h : List ℕ → R3 K) (W : List ℕ) : Prop :=
  ((cuts W).map fun p => C3 K (pref s i p.1) * h (p.1 ++ i :: p.2)).sum = 0

def SineWard (s : ℕ → ℕ → K) (i : ℕ) (h : List ℕ → R3 K) (W : List ℕ) : Prop :=
  ((cuts W).map fun p => S3 K (pref s i p.1) * h (p.1 ++ i :: p.2)).sum = 0

omit [CharZero K] in
theorem inserted_perm_of_erased (L : List ℕ) (i : ℕ) (P Q : List ℕ)
    (hi : i ∈ L) (hW : (P ++ Q).Perm (L.erase i)) :
    (P ++ i :: Q).Perm L := by
  have hin := DiskKernelInverse.inserted_perm i hW
  have hrot : (L.erase i ++ [i]).Perm (i :: L.erase i) := List.perm_append_comm
  exact hin.trans (hrot.trans (List.perm_cons_erase hi).symm)

omit [CharZero K] in
theorem base_last (s : ℕ → ℕ → K) (L : List ℕ) (a x : ℕ) (W : List ℕ)
    (hL : L.Nodup) (hax : a ≠ x) (hword : (W ++ [a, x]).Perm L)
    (h : List ℕ → R3 K)
    (hAnchor : ∀ U, (U ++ [a]).Perm L → h (U ++ [a]) = 0)
    (hCos : ∀ i, i ∈ L → i ≠ a → ∀ U, U.Perm (L.erase i) → CosWard s i h U) :
    h (W ++ [a, x]) = 0 := by
  have hxL : x ∈ L := hword.mem_iff.mp (by simp)
  have hnd : (W ++ [a, x]).Nodup := hword.nodup_iff.mpr hL
  have hxpre : x ∉ W ++ [a] := by
    apply DiskKernelRecursion.last_not_prefix (W ++ [a]) x
    simpa [List.append_assoc] using hnd
  have hW : (W ++ [a]).Perm (L.erase x) := by
    have he := hword.erase x
    have hs : W ++ [a, x] = (W ++ [a]) ++ [x] := by simp [List.append_assoc]
    rw [hs, List.erase_append_right _ hxpre] at he
    simpa using he
  apply cosine_end_resolution s a x W h (hCos x hxL (Ne.symm hax) (W ++ [a]) hW)
  intro p hp
  have hpW : p.1 ++ p.2 = W := mem_cuts.mp hp
  have hin : (p.1 ++ x :: (p.2 ++ [a])).Perm (W ++ [a, x]) := by
    have h := DiskKernelInverse.inserted_perm x
      (B := W ++ [a]) (L := p.1) (R := p.2 ++ [a]) (by
        rw [← List.append_assoc, hpW])
    simpa [List.append_assoc] using h
  have hf := hAnchor (p.1 ++ x :: p.2) (by
    have hs : (p.1 ++ x :: p.2) ++ [a] = p.1 ++ x :: (p.2 ++ [a]) := by
      simp [List.append_assoc]
    rw [hs]
    exact hin.trans hword)
  simpa [List.append_assoc] using hf

/-- A shorter-middle induction hypothesis kills the cuts preceding the
distinguished anchor. The remaining cuts are exactly one anchored insertion
sum after reversing the middle word. -/
theorem middle_anchored_insertion_zero (s : ℕ → ℕ → K)
    (L : List ℕ) (a x : ℕ) (A V : List ℕ) (i : ℕ) (C : List ℕ)
    (hL : L.Nodup) (hword : (A ++ a :: V ++ [x]).Perm L)
    (hiV : i ∈ V) (hCperm : C.Perm (V.erase i))
    (h : List ℕ → R3 K)
    (hCos : ∀ j, j ∈ L → j ≠ a → ∀ U, U.Perm (L.erase j) → CosWard s j h U)
    (hSine : ∀ j, j ∈ L → j ≠ a → ∀ U, U.Perm (L.erase j) → SineWard s j h U)
    (hIH : ∀ A' V', V'.length < V.length →
      (A' ++ a :: V' ++ [x]).Perm L → h (A' ++ a :: V' ++ [x]) = 0) :
    ((cuts C).map fun p => S3 K (sp s x i + pref s i p.1) *
      h ((A ++ [a]) ++ (p.1 ++ i :: p.2).reverse ++ [x])).sum = 0 := by
  have hnd : (A ++ a :: V ++ [x]).Nodup := hword.nodup_iff.mpr hL
  have hndshape : ((A ++ [a]) ++ (V ++ [x])).Nodup := by
    simpa [List.append_assoc] using hnd
  have hiL : i ∈ L := hword.mem_iff.mp (by simp [hiV])
  have hia : i ≠ a := by
    intro he
    subst i
    have hAa : a ∈ A ++ [a] := by simp
    have hVa : a ∈ V ++ [x] := by simp [hiV]
    have hd := (List.nodup_append.mp hndshape).2.2
    exact hd a hAa a hVa rfl
  have hiPre : i ∉ A ++ [a] := by
    intro he
    have hd := (List.nodup_append.mp hndshape).2.2
    exact hd i he i (by simp [hiV]) rfl
  have hCword : ((A ++ [a]) ++ (C.reverse ++ [x])).Perm (L.erase i) := by
    have he := hword.erase i
    have hs : A ++ a :: V ++ [x] = (A ++ [a]) ++ (V ++ [x]) := by
      simp [List.append_assoc]
    rw [hs, List.erase_append_right _ hiPre, List.erase_append_left [x] hiV] at he
    have hc : C.reverse.Perm (V.erase i) := (List.reverse_perm C).trans hCperm
    exact (hc.append_right [x]).append_left (A ++ [a]) |>.trans he
  have hbefore : ∀ p ∈ cutsNE (A ++ [a]),
      h (p.1 ++ i :: (p.2 ++ (C.reverse ++ [x]))) = 0 := by
    intro p hp
    rw [cutsNE_concat] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hqA : q.1 ++ q.2 = A := mem_cuts.mp hq
    have hshort : C.reverse.length < V.length := by
      have he := hCperm.length_eq
      have hVn : V ≠ [] := by intro h; subst V; simp at hiV
      have hVpos := List.length_pos_iff.mpr hVn
      rw [List.length_reverse, he, List.length_erase_of_mem hiV]
      omega
    have hperm : ((q.1 ++ i :: q.2) ++ a :: C.reverse ++ [x]).Perm L := by
      have hqW : (q.1 ++ ((q.2 ++ [a]) ++ (C.reverse ++ [x]))).Perm (L.erase i) := by
        simpa [← List.append_assoc, hqA] using hCword
      have hs := inserted_perm_of_erased L i q.1 ((q.2 ++ [a]) ++ (C.reverse ++ [x])) hiL hqW
      simpa [List.append_assoc] using hs
    have hz := hIH (q.1 ++ i :: q.2) C.reverse hshort hperm
    simpa [List.append_assoc] using hz
  have hcs : ((cuts ((A ++ [a]) ++ (C.reverse ++ [x]))).map fun p =>
      C3 K (pref s i p.1) * h (p.1 ++ i :: p.2)).sum = 0 :=
    hCos i hiL hia _ hCword
  have hss : ((cuts ((A ++ [a]) ++ (C.reverse ++ [x]))).map fun p =>
      S3 K (pref s i p.1) * h (p.1 ++ i :: p.2)).sum = 0 :=
    hSine i hiL hia _ hCword
  have hcut := suffix_after_prefix s i x (A ++ [a]) C.reverse h hcs hss hbefore
  rw [reverse_insert_sine s x i (A ++ [a]) C h]
  exact hcut

omit [CharZero K] in
theorem anchored_regular_from_away (s : ℕ → ℕ → K) (L : List ℕ)
    (a x : ℕ) (A V : List ℕ)
    (hL : L.Nodup) (hword : (A ++ a :: V ++ [x]).Perm L)
    (hreg : SubpermRegular s (L.erase a))
    (β : List ℕ) (hβ : β.Perm V.reverse) :
    DiskLeadingInsertion.Regular s (x :: β) := by
  have hnd : (A ++ a :: V ++ [x]).Nodup := hword.nodup_iff.mpr hL
  have hndshape : ((A ++ [a]) ++ (V ++ [x])).Nodup := by
    simpa [List.append_assoc] using hnd
  have htail : (V ++ [x]).Nodup := (List.nodup_append.mp hndshape).2.1
  have hxV : x ∉ V := DiskKernelRecursion.last_not_prefix V x htail
  have haTail : a ∉ V ++ [x] := by
    intro ht
    exact (List.nodup_append.mp hndshape).2.2 a (by simp) a ht rfl
  have hax : x ≠ a := by
    intro he
    exact haTail (by simp [he])
  have hβnd : β.Nodup := hβ.nodup_iff.mpr
    ((List.nodup_reverse).mpr htail.of_append_left)
  have hxβ : x ∉ β := by
    intro hx
    have hx' : x ∈ V.reverse := hβ.mem_iff.mp hx
    exact hxV (by simpa using hx')
  have hanchored : (x :: β).Nodup := List.nodup_cons.mpr ⟨hxβ, hβnd⟩
  have hsubset : (x :: β) ⊆ L.erase a := by
    intro y hy
    have hyL : y ∈ L := by
      apply hword.mem_iff.mp
      rcases List.mem_cons.mp hy with rfl | hyβ
      · simp
      · have hyV : y ∈ V := by
          have hrev : y ∈ V.reverse := hβ.mem_iff.mp hyβ
          simpa using hrev
        simp [hyV]
    have hya : y ≠ a := by
      rcases List.mem_cons.mp hy with rfl | hyβ
      · exact hax
      · have hyV : y ∈ V := by
          have hrev : y ∈ V.reverse := hβ.mem_iff.mp hyβ
          simpa using hrev
        intro he
        subst y
        exact haTail (by simp [hyV])
    exact (hL.mem_erase_iff).mpr ⟨hya, hyL⟩
  exact regular_of_subpermRegular s (L.erase a) (x :: β) hreg
    (hanchored.subperm hsubset)

/-- Strong induction on the number of letters between `a` and the final
letter `x`; the outside word `A` is universally quantified at each stage. -/
theorem middle_zero (s : ℕ → ℕ → K) (L : List ℕ) (a : ℕ)
    (hL : L.Nodup) (h : List ℕ → R3 K)
    (hAnchor : ∀ U, (U ++ [a]).Perm L → h (U ++ [a]) = 0)
    (hCos : ∀ i, i ∈ L → i ≠ a → ∀ U, U.Perm (L.erase i) → CosWard s i h U)
    (hSine : ∀ i, i ∈ L → i ≠ a → ∀ U, U.Perm (L.erase i) → SineWard s i h U)
    (hreg : SubpermRegular s (L.erase a)) :
    ∀ A V x, (A ++ a :: V ++ [x]).Perm L → h (A ++ a :: V ++ [x]) = 0 := by
  have key : ∀ n, ∀ A V x, V.length = n →
      (A ++ a :: V ++ [x]).Perm L → h (A ++ a :: V ++ [x]) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A V x hlen hword
      by_cases hV : V = []
      · subst V
        have hnd : (A ++ [a, x]).Nodup := by
          simpa using (hword.nodup_iff.mpr hL)
        have hax : a ≠ x := by
          intro he
          subst x
          have hn := DiskKernelRecursion.last_not_prefix (A ++ [a]) a
            (by simpa [List.append_assoc] using hnd)
          exact hn (by simp)
        simpa [List.append_assoc] using
          (base_last s L a x A hL hax (by simpa using hword) h hAnchor hCos)
      · let B := V.reverse
        let v : List ℕ → R3 K := fun σ => h ((A ++ [a]) ++ σ.reverse ++ [x])
        have hnd : (A ++ a :: V ++ [x]).Nodup := hword.nodup_iff.mpr hL
        have hndshape : ((A ++ [a]) ++ (V ++ [x])).Nodup := by
          simpa [List.append_assoc] using hnd
        have htail : (V ++ [x]).Nodup := (List.nodup_append.mp hndshape).2.1
        have hVnd : V.Nodup := htail.of_append_left
        have hxV : x ∉ V := DiskKernelRecursion.last_not_prefix V x htail
        have hBnd : B.Nodup := (List.nodup_reverse).mpr hVnd
        have hBn : B ≠ [] := by simpa [B] using hV
        have hxB : x ∉ B := by simpa [B] using hxV
        have hr : ∀ β ∈ B.permutations', DiskLeadingInsertion.Regular s (x :: β) := by
          intro β hβ
          exact anchored_regular_from_away s L a x A V hL hword hreg β
            (List.mem_permutations'.mp hβ)
        have hins : ∀ i ∈ B, ∀ C ∈ (B.erase i).permutations',
            ((cuts C).map fun p => S3 K (sp s x i + pref s i p.1) *
              v (p.1 ++ i :: p.2)).sum = 0 := by
          intro i hi C hC
          have hiV : i ∈ V := by simpa [B] using hi
          have hCperm : C.Perm (V.erase i) :=
            (List.mem_permutations'.mp hC).trans ((List.reverse_perm V).erase i)
          have hIH : ∀ A' V', V'.length < V.length →
              (A' ++ a :: V' ++ [x]).Perm L → h (A' ++ a :: V' ++ [x]) = 0 := by
            intro A' V' hlt hw
            exact ih V'.length (by omega) A' V' x rfl hw
          exact middle_anchored_insertion_zero s L a x A V i C hL hword hiV
            hCperm h hCos hSine hIH
        have hv := kernel_annihilates_of_insertions s x B hBnd hBn v hins
        have hz := DeformedKLT107.SrecSAt_nullspace_zero s x B hBnd hxB hr v hv
        have hBm : B ∈ B.permutations' := List.mem_permutations'.mpr (List.Perm.refl B)
        simpa [B, v, List.append_assoc] using hz B hBm
  intro A V x hw
  exact key V.length A V x rfl hw

/-- Fixed-last-letter uniqueness on every permutation of `L`. Only the
proper subsets away from the distinguished letter `a` are required to be
regular; the full mass `sA s L` may vanish. -/
theorem lastLetterUniqueness_subperm (s : ℕ → ℕ → K) (L : List ℕ) (a : ℕ)
    (hL : L.Nodup) (ha : a ∈ L) (h : List ℕ → R3 K)
    (hAnchor : ∀ W, (W ++ [a]).Perm L → h (W ++ [a]) = 0)
    (hCos : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) → CosWard s i h W)
    (hSine : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) → SineWard s i h W)
    (hreg : SubpermRegular s (L.erase a)) :
    ∀ σ, σ.Perm L → h σ = 0 := by
  intro σ hσ
  have haσ : a ∈ σ := hσ.mem_iff.mpr ha
  obtain ⟨A, R, hshape⟩ := DiskKernelRecursion.split_of_mem a σ haσ
  subst σ
  cases R using List.reverseRecOn with
  | nil =>
      simpa using hAnchor A (by simpa using hσ)
  | append_singleton V x _ =>
      simpa [List.append_assoc] using
        (middle_zero s L a hL h hAnchor hCos hSine hreg A V x (by simpa using hσ))

/-- Equivalent interface with 049's ordinary `Regular` condition on the
anchored-away word `L.erase a`, without a condition on the mass of `L`. -/
theorem lastLetterUniqueness (s : ℕ → ℕ → K) (L : List ℕ) (a : ℕ)
    (hL : L.Nodup) (ha : a ∈ L) (h : List ℕ → R3 K)
    (hAnchor : ∀ W, (W ++ [a]).Perm L → h (W ++ [a]) = 0)
    (hCos : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) → CosWard s i h W)
    (hSine : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) → SineWard s i h W)
    (hreg : DiskLeadingInsertion.Regular s (L.erase a)) :
    ∀ σ, σ.Perm L → h σ = 0 :=
  lastLetterUniqueness_subperm s L a hL ha h hAnchor hCos hSine
    (subpermRegular_of_regular s (L.erase a) hreg)

end
end YMEYM.BraidedLastLetter109
