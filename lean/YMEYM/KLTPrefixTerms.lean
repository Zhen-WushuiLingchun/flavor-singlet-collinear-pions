import YMEYM.KLTPrefixSplits

namespace PionProjection.KLTResidue
open YMEYM DiskPeriodBG

abbrev MarkedRegular {K : Type*} [Field K] (s : ℕ → ℕ → K) (A I : List ℕ) : Prop :=
  ∀ U, U <:+: A → 2 ≤ U.length → U ≠ I → sA s U ≠ 0

private theorem withinSplit {A : List ℕ} {p : List ℕ × List ℕ} (hp : p ∈ decomp2 A) :
    p.1 <:+: A ∧ p.2 <:+: A := by
  rw [← (decomp2_spec _ _ hp).2.2]
  exact ⟨⟨[],p.2,by simp⟩,⟨p.1,[],by simp⟩⟩

theorem markedTerm {K : Type*} [Field K] [CharZero K] (s : ℕ → ℕ → K)
    (a : ℕ) (U V X Y : List ℕ) (x : ℕ) (perm : V.Perm U)
    (nd : ((a::U) ++ X).Nodup) (hi : sA s (a::U) = 0)
    (reg : MarkedRegular s ((a::U) ++ X) (a::U))
    (p q : List ℕ × List ℕ) (hp : p ∈ decomp2 ((a::U) ++ X))
    (hq : q ∈ decomp2 ((a::V) ++ Y))
    (ih : ∀ (T W : List ℕ), T.length < X.length → T <+: X →
      RegularAt (tabEval s) (sA genTable (a::U) * (phi genTable ((a::U)++T) ((a::V)++W)).1)
        ((numer s (a::U) (a::V)).1 * (phi s (x::T) (x::W)).1)) :
    RegularAt (tabEval s)
      (sA genTable (a::U) * ((phi genTable p.1 q.1).1 * (phi genTable p.2 q.2).1))
      (if (a::U).length ≤ p.1.length ∧ (a::V).length ≤ q.1.length then
        (numer s (a::U) (a::V)).1 * ((phi s (x :: p.1.drop (a::U).length)
          (x :: q.1.drop (a::V).length)).1 * (phi s p.2 q.2).1)
       else 0) := by
  have embeds := withinSplit hp
  have rightFree : a ∉ p.2 := DiskLeadingCollapse.head_not_right (List.nodup_cons.mp nd).1 hp
  have goodRight : ∀ T, T <:+: p.2 → 2 ≤ T.length → sA s T ≠ 0 := by
    intro T ht h2
    apply reg T (ht.trans embeds.2) h2
    rintro rfl
    exact rightFree (ht.sublist.mem List.mem_cons_self)
  by_cases hl : (a::U).length ≤ p.1.length
  · by_cases hr : (a::V).length ≤ q.1.length
    · simp only [hl, hr, and_self, ite_true]
      have ep := splitTail hp hl
      have eq := splitTail hq hr
      have hlen := congrArg List.length ep.2
      have pos := List.length_pos_of_ne_nil (decomp2_spec _ _ hp).2.1
      simp only [List.length_append] at hlen
      have child := ih (p.1.drop (a::U).length) (q.1.drop (a::V).length) (by omega) ⟨p.2,ep.2⟩
      rw [←ep.1, ←eq.1] at child
      simpa only [mul_assoc] using child.mul (currentValue s p.2 q.2 goodRight)
    · have hlen := perm.length_eq
      have zn := DiskLeadingCollapse.phi_zero_length genTable p.1 q.1
        (by simp only [List.length_cons] at hl hr; omega)
      rw [if_neg (fun h => hr h.2), zn]
      simpa only [zero_mul, mul_zero] using (regularAt_zero (ev := tabEval s))
  · have goodLeft : ∀ T, T <:+: p.1 → 2 ≤ T.length → sA s T ≠ 0 := by
      intro T ht h2
      apply reg T (ht.trans embeds.1) h2
      rintro rfl
      exact hl ht.sublist.length_le
    have z := (channelValue s (a::U)).mul
      ((currentValue s p.1 q.1 goodLeft).mul (currentValue s p.2 q.2 goodRight))
    rw [if_neg (fun h => hl h.1)]
    simpa only [hi, zero_mul] using z

end PionProjection.KLTResidue
