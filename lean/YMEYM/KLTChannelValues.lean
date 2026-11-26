import AlgebraAppendicesFrozen
import YMEYM.BGRightCutGeneral140
import YMEYM.DiskLeadingCollapse
import YMEYM.PionProjectionRational

namespace PionProjection.KLTResidue

open YMEYM DiskPeriodBG

section
variable {K : Type*} [Field K] [CharZero K] (s : ℕ → ℕ → K)

private theorem pairValue (a b : ℕ) :
    RegularAt (tabEval s) (sp genTable a b) (sp s a b) := by
  have var (i j : ℕ) : RegularAt (tabEval s) (genTable i j) (s i j) := by
    simpa [genTable, tabEval] using
      (regularAt_of_base (ev := tabEval s) (MvPolynomial.X (i,j) : Tab))
  unfold sp
  split <;> exact var _ _

theorem channelValue (A : List ℕ) :
    RegularAt (tabEval s) (sA genTable A) (sA s A) := by
  induction A with
  | nil => exact regularAt_zero
  | cons a t ih =>
    exact (regularAt_list_sum t _ _ (fun b _ => pairValue s a b)).add ih

private theorem fst_sum {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.1 = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons p t ih => simp [ih]

private theorem numEval {A B : List ℕ}
    (h : ∀ a ∈ decomp2 A, ∀ v, (RegularAt (tabEval s) (phi genTable a.1 v).1 (phi s a.1 v).1) ∧
      RegularAt (tabEval s) (phi genTable a.2 v).1 (phi s a.2 v).1) :
    RegularAt (tabEval s) (numer genTable A B).1 (numer s A B).1 := by
  simp only [numer, numerAux, quadPart, fst_sum, List.map_map, Function.comp_apply,
    Function.comp_def]
  apply regularAt_list_sum
  intro a ha
  apply regularAt_list_sum
  intro b _
  have first := ((h a ha b.1).1).mul ((h a ha b.2).2)
  have second := ((h a ha b.2).1).mul ((h a ha b.1).2)
  simpa only [sub_eq_add_neg] using first.add second.neg

private theorem decomp_infix {A : List ℕ} {a : List ℕ × List ℕ} (h : a ∈ decomp2 A) :
    a.1 <:+: A ∧ a.2 <:+: A := by
  rw [← (decomp2_spec A a h).2.2]
  exact ⟨⟨[], a.2, by simp⟩, ⟨a.1, [], by simp⟩⟩

/-- Ordinary evaluation needs only denominators of contiguous subwords of the first word. -/
theorem currentValue (A B : List ℕ)
    (reg : ∀ U, U <:+: A → 2 ≤ U.length → sA s U ≠ 0) :
    RegularAt (tabEval s) (phi genTable A B).1 (phi s A B).1 := by
  induction hlen : A.length using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    by_cases perm : B.Perm A
    · cases A with
      | nil => simpa [phi_nil] using (regularAt_zero (ev := tabEval s))
      | cons a as =>
        cases as with
        | nil =>
          obtain rfl := List.perm_singleton.mp perm
          simpa [phi_single] using (regularAt_one (ev := tabEval s))
        | cons d ds =>
          have two : 2 ≤ (a :: d :: ds).length := by simp
          rw [phi_val genTable two perm, phi_val s two perm]
          refine (numEval s ?_).div (channelValue s _) (reg _ (List.infix_refl _) two)
          intro p hp v
          have sub := decomp_infix hp
          have lt := decomp2_len hp
          exact ⟨ih _ (hlen ▸ lt.1) p.1 v (fun U hs => reg U (hs.trans sub.1)) rfl,
            ih _ (hlen ▸ lt.2) p.2 v (fun U hs => reg U (hs.trans sub.2)) rfl⟩
    · rw [phi_zero_of_not_perm genTable perm, phi_zero_of_not_perm s perm]
      exact regularAt_zero

/-- The amputated current can be evaluated on its own cut. Its root inverse is absent. -/
theorem numeratorValue (A B : List ℕ)
    (reg : ∀ U, U <:+: A → 2 ≤ U.length → U.length < A.length → sA s U ≠ 0) :
    RegularAt (tabEval s) (numer genTable A B).1 (numer s A B).1 := by
  apply numEval
  intro p hp v
  have sub := decomp_infix hp
  have lt := decomp2_len hp
  exact ⟨currentValue s _ _ (fun U h m => reg U (h.trans sub.1) m
    (lt_of_le_of_lt h.sublist.length_le lt.1)),
    currentValue s _ _ (fun U h m => reg U (h.trans sub.2) m
    (lt_of_le_of_lt h.sublist.length_le lt.2))⟩

end
end PionProjection.KLTResidue
