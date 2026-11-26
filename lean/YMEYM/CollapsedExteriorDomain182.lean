import YMEYM.SuffixColumnSum178
import YMEYM.DiskLeadingInsertion

/-! The noncut endpoint domain for the actual collapsed exterior leading word. -/
set_option autoImplicit false
namespace YMEYM.CollapsedExteriorDomain182
noncomputable section
open DiskPeriodBG BGRightCut140 DiskLeadingInsertion

private theorem exterior_subset {H I E : List ℕ}
    (hE : E.Perm (H.diff I)) : E ⊆ H := by
  intro x hx
  exact List.diff_subset H I ((hE.mem_iff).mp hx)

private theorem sA_collapsed_no_q {K : Type*} [Field K]
    (s₀ : ℕ → ℕ → K) (I : List ℕ) (q : ℕ) :
    ∀ T : List ℕ, q ∉ T →
      sA (collapsedTable s₀ I q) T = sA s₀ T := by
  intro T
  induction T with
  | nil => intro _; rfl
  | cons b T ih =>
    intro hq
    have hb : b ≠ q := by
      intro he
      exact hq (by simp [he])
    have ht : q ∉ T := by
      intro hm
      exact hq (by simp [hm])
    simp only [sA]
    rw [ih ht]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    exact sp_collapsed_external s₀ I q b c hb (by
      intro he
      exact ht (he ▸ hc))

/-- The actual noncut-channel hypothesis on every full hard ordering gives
`Regular` for the collapsed exterior word `1::E`. -/
theorem collapsed_exterior_regular {K : Type*} [Field K]
    (s₀ : ℕ → ℕ → K) (H I E : List ℕ) (a q : ℕ)
    (_hH : H.Nodup) (_h1 : 1 ∉ H) (ha : a ∉ 1 :: H)
    (hq : q ∉ (1 :: H) ++ [a])
    (hsub : I.Subperm H) (_hI : I ≠ [])
    (hE : E.Perm (H.diff I))
    (hother : ∀ δ ∈ H.permutations', ∀ T : List ℕ,
      T.Sublist ((1 :: δ) ++ [a]) → 2 ≤ T.length →
      T.length < ((1 :: δ) ++ [a]).length →
      ¬ T.Perm (I ++ [a]) → sA s₀ T ≠ 0) :
    Regular (collapsedTable s₀ (I ++ [a]) q) (1 :: E) := by
  have hEH : E ⊆ H := exterior_subset hE
  have haE : a ∉ 1 :: E := by
    intro hm
    apply ha
    rcases List.mem_cons.mp hm with heq | hmem
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons.mpr (Or.inr (hEH hmem))
  have hqH : q ∉ 1 :: H := by
    intro hm
    exact hq (List.mem_append.mpr (Or.inl hm))
  have hqE : q ∉ 1 :: E := by
    intro hm
    apply hqH
    rcases List.mem_cons.mp hm with heq | hmem
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons.mpr (Or.inr (hEH hmem))
  have hδ : (E ++ I).Perm H :=
    (SuffixColumnSum178.append_perm_iff_diff_perm hsub
      (List.Perm.refl I)).mpr hE
  have hδmem : E ++ I ∈ H.permutations' := List.mem_permutations'.mpr hδ
  intro T hT hlen
  have hfull : T.Sublist ((1 :: (E ++ I)) ++ [a]) := by
    have hh : T.Sublist ((1 :: E) ++ (I ++ [a])) :=
      hT.trans (List.sublist_append_left (1 :: E) (I ++ [a]))
    simpa [List.cons_append, List.append_assoc] using hh
  have hproper : T.length < ((1 :: (E ++ I)) ++ [a]).length := by
    have hl := hT.length_le
    simp only [List.length_append, List.length_cons] at *
    omega
  have hnotcut : ¬ T.Perm (I ++ [a]) := by
    intro hp
    have haCut : a ∈ I ++ [a] := List.mem_append.mpr (Or.inr (by simp))
    exact haE (hT.mem (hp.mem_iff.mpr haCut))
  have hqT : q ∉ T := by
    intro hm
    exact hqE (hT.mem hm)
  rw [sA_collapsed_no_q s₀ (I ++ [a]) q T hqT]
  exact hother (E ++ I) hδmem T hfull hlen hproper hnotcut

end
end YMEYM.CollapsedExteriorDomain182
