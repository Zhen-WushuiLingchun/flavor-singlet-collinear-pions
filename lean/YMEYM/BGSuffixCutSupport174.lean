import YMEYM.BGRightCutGeneral140

/-! A marked contiguous interval reaching the unique terminal letter is a suffix. -/
set_option autoImplicit false

namespace YMEYM.BGSuffixCutSupport174

open DiskPeriodBG

/-- If `a` does not occur in `B`, an infix of `B ++ [a]` containing `a`
must extend to the end. Its letters before `a` form a suffix of `B`. -/
theorem terminal_infix_of_fresh (B I T : List ℕ) (a : ℕ)
    (ha : a ∉ B) (hinfix : T.IsInfix (B ++ [a]))
    (hperm : T.Perm (I ++ [a])) :
    ∃ X R, B = X ++ R ∧ T = R ++ [a] ∧ R.Perm I := by
  have haT : a ∈ T := hperm.mem_iff.mpr (by simp)
  obtain ⟨P, S, heq⟩ := hinfix
  have hS : S = [] := by
    by_contra hS
    let b := S.getLast hS
    have hdecomp : S.dropLast ++ [b] = S :=
      List.dropLast_append_getLast hS
    have hfull : (P ++ T ++ S.dropLast) ++ [b] = B ++ [a] := by
      simpa only [List.append_assoc, hdecomp] using heq
    have hB : P ++ T ++ S.dropLast = B :=
      (List.append_inj' hfull (by simp)).1
    exact ha (hB ▸ (by simp [haT] : a ∈ P ++ T ++ S.dropLast))
  subst S
  simp only [List.append_nil] at heq
  have hT : T ≠ [] := by
    intro h
    simp [h] at haT
  let b := T.getLast hT
  have hdecomp : T.dropLast ++ [b] = T :=
    List.dropLast_append_getLast hT
  have hfull : (P ++ T.dropLast) ++ [b] = B ++ [a] := by
    simpa only [List.append_assoc, hdecomp] using heq
  have hB : P ++ T.dropLast = B :=
    (List.append_inj' hfull (by simp)).1
  have hb : b = a := by
    have hlast := (List.append_inj' hfull (by simp)).2
    simpa using hlast
  have hTform : T = T.dropLast ++ [a] := by
    simpa only [hb] using hdecomp.symm
  refine ⟨P, T.dropLast, hB.symm, hTform, ?_⟩
  rw [hTform] at hperm
  exact (List.perm_append_right_iff [a]).mp hperm

/-- The no-duplicate condition in the physical cut packet implies freshness. -/
theorem terminal_infix_of_nodup (B I T : List ℕ) (a : ℕ)
    (hnodup : (B ++ [a]).Nodup)
    (hinfix : T.IsInfix (B ++ [a]))
    (hperm : T.Perm (I ++ [a])) :
    ∃ X R, B = X ++ R ∧ T = R ++ [a] ∧ R.Perm I := by
  have ha : a ∉ B := by
    obtain ⟨_, _, hdisjoint⟩ := List.nodup_append.mp hnodup
    intro h
    exact hdisjoint a h a (by simp) rfl
  exact terminal_infix_of_fresh B I T a ha hinfix hperm

/-- If `B` has no suffix with the marked labels, then no contiguous interval
of `B ++ [a]` has the marked permutation type. -/
theorem no_infix_perm_of_no_suffix (B I : List ℕ) (a : ℕ)
    (hnodup : (B ++ [a]).Nodup)
    (hno : ¬ ∃ X R, B = X ++ R ∧ R.Perm I) :
    ¬ ∃ T : List ℕ, T.IsInfix (B ++ [a]) ∧ T.Perm (I ++ [a]) := by
  rintro ⟨T, hinfix, hperm⟩
  obtain ⟨X, R, hB, _, hR⟩ :=
    terminal_infix_of_nodup B I T a hnodup hinfix hperm
  exact hno ⟨X, R, hB, hR⟩

end YMEYM.BGSuffixCutSupport174
