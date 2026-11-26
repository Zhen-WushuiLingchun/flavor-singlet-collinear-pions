import YMEYM.ConstrainedGramRowNormal

namespace YMEYM.ConstrainedGramPairRows
set_option autoImplicit false
noncomputable section
open MvPolynomial ConstrainedGramActual

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [LinearOrder ι]

attribute [local instance] ConstrainedGramActual.optionLinearOrder

local instance optionLT : LT (Option ι) :=
  (ConstrainedGramActual.optionLinearOrder (ι:=ι)).toLT

local instance optionBot : Bot (Option ι) := ⟨none⟩

@[simp] theorem option_some_lt (i j : ι) :
    (some i : Option ι) < some j ↔ i < j := by
  change ((i : WithBot ι) < (j : WithBot ι)) ↔ i < j
  exact WithBot.coe_lt_coe

@[simp] theorem option_none_lt (j : ι) : (none : Option ι) < some j := by
  change (⊥ : WithBot ι) < (j : WithBot ι)
  exact WithBot.bot_lt_coe j

@[simp] theorem option_not_lt_none (i : Option ι) : ¬i < none := by
  intro h
  change WithBot.LT i none at h
  cases h

def pairOptionEquiv : StrictPair (Option ι) ≃ (StrictPair ι ⊕ ι) where
  toFun e := match e with
    | ⟨(none,some j),h⟩ => .inr j
    | ⟨(some i,some j),h⟩ => .inl ⟨(i,j),by simpa using h⟩
    | ⟨(i,none),h⟩ => False.elim (by simpa using h)
  invFun e := match e with
    | .inl e => ⟨(some e.1.1,some e.1.2),by simpa using e.2⟩
    | .inr j => ⟨(none,some j),by simp⟩
  left_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    cases j with
    | none => simp at h
    | some j => cases i <;> rfl
  right_inv := by
    intro e
    cases e <;> rfl

def pairRename : Mandelstam (K:=K) (ι:=ι) ≃ₐ[K]
    ConstrainedGramRowNormal.Full (K:=K) (E:=StrictPair ι) (V:=ι) :=
  renameEquiv K pairOptionEquiv

theorem offEntry_pair_sum (i j : ι) :
    offEntry (K:=K) i j = ∑ e : StrictPair ι,
      ((if e.1.1=i ∧ e.1.2=j then X e else 0) +
       (if e.1.1=j ∧ e.1.2=i then X e else 0)) := by
  rw [Finset.sum_add_distrib]
  rcases lt_trichotomy i j with h | h | h
  · have hfirst : ∀ e : StrictPair ι, (e.1.1=i ∧ e.1.2=j) ↔ e=⟨(i,j),h⟩ := by
      intro e
      constructor
      · rintro ⟨h1,h2⟩
        exact Subtype.ext (Prod.ext h1 h2)
      · rintro rfl
        exact ⟨rfl,rfl⟩
    have hsecond : ∀ e : StrictPair ι, ¬(e.1.1=j ∧ e.1.2=i) := by
      intro e hh
      have he := e.2
      rw [hh.1,hh.2] at he
      exact (lt_asymm h he)
    simp [offEntry,h,not_lt_of_ge h.le,hfirst,hsecond]
  · subst j
    have he : ∀ e : StrictPair ι, ¬(e.1.1=i ∧ e.1.2=i) := by
      intro e hh
      have hlt := e.2
      rw [hh.1,hh.2] at hlt
      exact lt_irrefl _ hlt
    simp [he]
  · have hsecond : ∀ e : StrictPair ι, (e.1.1=j ∧ e.1.2=i) ↔ e=⟨(j,i),h⟩ := by
      intro e
      constructor
      · rintro ⟨h1,h2⟩
        exact Subtype.ext (Prod.ext h1 h2)
      · rintro rfl
        exact ⟨rfl,rfl⟩
    have hfirst : ∀ e : StrictPair ι, ¬(e.1.1=i ∧ e.1.2=j) := by
      intro e hh
      have he := e.2
      rw [hh.1,hh.2] at he
      exact lt_asymm h he
    simp [offEntry,h,not_lt_of_ge h.le,hfirst,hsecond]

theorem row_eq_incidence (i : ι) :
    row (K:=K) i = ConstrainedGramRowNormal.edgeSum
      (fun e : StrictPair ι => e.1.1) (fun e : StrictPair ι => e.1.2) X i := by
  unfold row
  simp_rw [offEntry_pair_sum]
  rw [Finset.sum_comm]
  unfold ConstrainedGramRowNormal.edgeSum
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_add_distrib]
  by_cases h1 : e.1.1=i <;> by_cases h2 : e.1.2=i <;> simp [h1,h2]

theorem rename_hard (i j : ι) :
    pairRename (K:=K) (offEntry (some i) (some j)) =
      rename (Sum.inl : StrictPair ι → StrictPair ι ⊕ ι) (offEntry i j) := by
  rcases lt_trichotomy i j with h | h | h
  · simp [pairRename,offEntry,option_some_lt,h,not_lt_of_ge h.le,renameEquiv,pairOptionEquiv]
  · subst j
    simp
  · simp [pairRename,offEntry,option_some_lt,h,not_lt_of_ge h.le,renameEquiv,pairOptionEquiv]

theorem rename_final_left (i : ι) :
    pairRename (K:=K) (offEntry none (some i)) = X (.inr i) := by
  simp [pairRename,offEntry,renameEquiv,pairOptionEquiv]

theorem rename_final_right (i : ι) :
    pairRename (K:=K) (offEntry (some i) none) = X (.inr i) := by
  simp [pairRename,offEntry,renameEquiv,pairOptionEquiv]

theorem rename_row (i : Option ι) :
    pairRename (K:=K) (row i) = ConstrainedGramRowNormal.row
      (fun e : StrictPair ι => e.1.1) (fun e : StrictPair ι => e.1.2) i := by
  cases i with
  | none =>
    simp [row,Fintype.sum_option,rename_final_left,ConstrainedGramRowNormal.row]
  | some i =>
    simp only [row,map_sum,map_add,Fintype.sum_option,rename_final_right,rename_hard,
      ConstrainedGramRowNormal.row]
    congr 1
    rw [←map_sum]
    change rename (Sum.inl : StrictPair ι → StrictPair ι ⊕ ι) (row (K:=K) i) = _
    rw [row_eq_incidence]
    simp only [ConstrainedGramRowNormal.edgeSum,map_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h1 : e.1.1=i <;> by_cases h2 : e.1.2=i <;> simp [h1,h2]

theorem rename_rowIdeal :
    Ideal.map (pairRename (K:=K) (ι:=ι)).toRingHom
      (rowIdeal (K:=K) (ν:=Option ι)) =
        ConstrainedGramRowNormal.rowIdeal (K:=K)
          (fun e : StrictPair ι => e.1.1) (fun e : StrictPair ι => e.1.2) := by
  rw [rowIdeal,Ideal.map_span,ConstrainedGramRowNormal.rowIdeal]
  congr 1
  ext p
  constructor
  · rintro ⟨f,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(rename_row i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨row i,⟨i,rfl⟩,rename_row i⟩

/-- The actual Mandelstam row quotient, with no assumption of reducedness,
is a free polynomial ring after one hard-pair elimination. -/
def actualQuotientEquiv (e₀ : StrictPair ι) :
    (Mandelstam (K:=K) (ι:=ι) ⧸ rowIdeal (K:=K) (ν:=Option ι)) ≃ₐ[K]
      MvPolynomial (ConstrainedGramRowNormal.Free e₀) K :=
  (Ideal.quotientEquivAlg _ _ pairRename rename_rowIdeal.symm).trans
    (ConstrainedGramRowNormal.quotientEquiv
      (fun e : StrictPair ι => e.1.1) (fun e : StrictPair ι => e.1.2) e₀)

end
end YMEYM.ConstrainedGramPairRows
