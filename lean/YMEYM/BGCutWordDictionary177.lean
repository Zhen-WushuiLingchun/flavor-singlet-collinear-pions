import YMEYM.BGRightCut140

/-! Positional suffix-cut tests and order-independence of the actual
collapsed-table pairing sums. -/
set_option autoImplicit false
namespace YMEYM.BGCutWordDictionary177
noncomputable section
open DiskPeriodBG BGRightCut140

/-- The literal `drop` support test is exactly a decomposition with a suffix
that is a permutation of the marked cut word. This also handles `|I|>|B|`. -/
theorem suffix_perm_iff (B I : List ℕ) :
    (B.drop (B.length - I.length)).Perm I ↔
      ∃ X R : List ℕ, B = X ++ R ∧ R.Perm I := by
  constructor
  · intro hp
    exact ⟨B.take (B.length - I.length), B.drop (B.length - I.length),
      (List.take_append_drop _ B).symm, hp⟩
  · rintro ⟨X, R, rfl, hp⟩
    have hlen : R.length = I.length := hp.length_eq
    have he : (X ++ R).length - I.length = X.length := by
      simp only [List.length_append]
      omega
    rw [he]
    simpa using hp

/-- A label absent from the marked cut must occur in the exterior prefix
when the suffix support test succeeds. -/
theorem prefix_ne_nil_of_supported (B I : List ℕ) (x : ℕ)
    (hxB : x ∈ B) (hxI : x ∉ I)
    (hp : (B.drop (B.length - I.length)).Perm I) :
    B.take (B.length - I.length) ≠ [] := by
  intro hnil
  have he := List.take_append_drop (B.length - I.length) B
  rw [hnil] at he
  simp only [List.nil_append] at he
  have hB : B.Perm I := he.symm ▸ hp
  exact hxI (hB.mem_iff.mp hxB)

/-- The collapsed table depends on a marked cut word only through its
multiset of labels; both pairings with the collapsed label use actual sums. -/
theorem collapsedTable_perm {K : Type*} [Field K]
    (s₀ : ℕ → ℕ → K) (J I : List ℕ) (q : ℕ)
    (hp : J.Perm I) :
    collapsedTable s₀ J q = collapsedTable s₀ I q := by
  funext i j
  by_cases hi : i = q
  · subst i
    by_cases hj : j = q
    · subst j
      simp [collapsedTable]
    · simpa [collapsedTable, hj] using (hp.map (fun k => sp s₀ k j)).sum_eq
  · by_cases hj : j = q
    · subst j
      simpa [collapsedTable, hi] using (hp.map (fun k => sp s₀ i k)).sum_eq
    · simp [collapsedTable, hi, hj]

end
end YMEYM.BGCutWordDictionary177
