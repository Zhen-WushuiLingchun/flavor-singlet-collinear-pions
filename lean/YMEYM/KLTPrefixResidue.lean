import YMEYM.KLTPrefixInduction

namespace PionProjection.KLTResidue
open YMEYM DiskPeriodBG

theorem prefixValue {K : Type*} [Field K] [CharZero K] (s : ℕ → ℕ → K)
    (a x : ℕ) (U V : List ℕ) (pVU : V.Perm U) (lenI : 2 ≤ (a::U).length)
    (hi : sA s (a::U) = 0) (X Y : List ℕ)
    (nd : ((a::U) ++ X).Nodup) (fresh : x ∉ X)
    (reg : MarkedRegular s ((a::U) ++ X) (a::U))
    (fold : ∀ v ∈ X, sp s x v = ((a::U).map fun i => sp s i v).sum) :
    RegularAt (tabEval s) (sA genTable (a::U) * (phi genTable ((a::U)++X) ((a::V)++Y)).1)
      ((numer s (a::U) (a::V)).1 * (phi s (x::X) (x::Y)).1) := by
  have p := pVU.cons a
  induction hlen : X.length using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    by_cases perm : Y.Perm X
    · by_cases hz : X = []
      · subst X
        obtain rfl := List.perm_nil.mp perm
        simp only [List.append_nil] at reg ⊢
        apply permutedPrefixBase s _ _ _ lenI p
        intro T ht t2 lt
        apply reg T ht t2
        rintro rfl
        exact lt_irrefl _ lt
      · have large : 2 ≤ ((a::U)++X).length := by simp only [List.length_append]; omega
        have two : 2 ≤ (x::X).length := by
          have hx := List.length_pos_of_ne_nil hz
          simp only [List.length_cons]; omega
        have massEq := collapsedChannel s (a::U) X x hi fold
        have nz : sA s ((a::U)++X) ≠ 0 := by
          apply reg _ (List.infix_refl _) large
          intro eq
          have same := congrArg List.length eq
          have pos := List.length_pos_of_ne_nil hz
          simp only [List.length_append] at same; omega
        have z := markedNumerator s a U V X Y x pVU nd fresh hi reg (by
          intro T W lt sub
          obtain ⟨endWord,he⟩ := sub
          have incl : (a::U)++T <+: (a::U)++X := ⟨endWord, by simp only [List.append_assoc, he]⟩
          have inX : T ⊆ X := (show T <+: X from ⟨endWord,he⟩).subset
          exact ih _ (hlen ▸ lt) T W (incl.sublist.nodup nd) (fun hin => fresh (inX hin))
            (fun S hs => reg S (hs.trans incl.isInfix))
            (fun v hv => fold v (inX hv)) rfl)
        have val := z.div (channelValue s ((a::U)++X)) nz
        rw [massEq] at val
        rw [phi_val genTable large (p.append perm), phi_val s two (perm.cons x)]
        simpa only [mul_div_assoc] using val
    · have op : ¬ ((a::V)++Y).Perm ((a::U)++X) := by
        intro both
        exact perm ((List.perm_append_left_iff _).mp ((p.symm.append_right Y).trans both))
      have cp : ¬ (x::Y).Perm (x::X) := by simpa using perm
      rw [phi_zero_of_not_perm genTable op, phi_zero_of_not_perm s cp]
      simpa only [mul_zero] using (regularAt_zero (ev := tabEval s))

theorem residueContract : ResidueContract.{u} := by
  intro K field char s a d b x ρ τ γ δ
  dsimp only
  intro nd fresh p1 p2 hi fold reg
  let U := ρ++[d]
  let V := τ++[d]
  have nd' : (((a::U)++γ)++[b]).Nodup := nd
  have pre := (List.nodup_append.mp nd').1
  have bc : b ∉ (a::U)++γ := fun hb =>
    (List.nodup_append.mp nd').2.2 b hb b (by simp) rfl
  have xf : x ∉ (a::U)++γ := fun hx => fresh (List.mem_append_left [b] hx)
  have xg : x ∉ γ := fun hx => xf (List.mem_append_right _ hx)
  have xb : x ≠ b := by intro eq; subst x; exact fresh (List.mem_append_right _ (by simp))
  have br : b ∉ x::γ := by
    simp only [List.mem_cons, not_or]
    exact ⟨Ne.symm xb, fun hb => bc (List.mem_append_right _ hb)⟩
  have val := prefixValue s a x U V (p1.append_right [d]) (by simp [U]) hi γ δ pre xg
    (by
      intro T ht two ne
      apply reg T (ht.trans (show (a::U)++γ <+: ((a::U)++γ)++[b] from ⟨_,rfl⟩).isInfix) two _ ne
      have le := ht.sublist.length_le
      change T.length < (((a::U)++γ)++[b]).length
      simp only [List.length_append, List.length_cons, List.length_nil] at le ⊢
      omega)
    (fun v hv => fold v (List.mem_append_left [b] hv))
  change RegularAt _ (_ * (numer _ ((a::(U++γ))++[b]) (b::a::(V++δ))).1)
    (_ * (numer _ ((x::γ)++[b]) (b::x::δ)).1)
  rw [DiskLeadingCollapse.numerator_collapse genTable a b (U++γ) (V++δ) (List.nodup_cons.mp pre).1 bc,
    DiskLeadingCollapse.numerator_collapse s x b γ δ xg br]
  simpa only [mul_neg, U, V, List.cons_append, List.append_assoc] using val.neg

end PionProjection.KLTResidue
