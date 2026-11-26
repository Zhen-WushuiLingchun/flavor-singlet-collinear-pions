import YMEYM.ConstrainedGramDictionary

/-! # Degree control for both concrete quotient substitutions -/
namespace YMEYM.ConstrainedGramDegree
set_option autoImplicit false
noncomputable section
open MvPolynomial ConstrainedGramActual ConstrainedGramExtraction ConstrainedGramDictionary

section General
variable {K α β : Type*} [CommSemiring K]

theorem totalDegree_algHom_le (φ : MvPolynomial α K →ₐ[K] MvPolynomial β K)
    (hφ : ∀ i, (φ (X i)).totalDegree ≤ 1) (p : MvPolynomial α K) :
    (φ p).totalDegree ≤ p.totalDegree := by
  classical
  have he : φ=aeval (fun i => φ (X i)) := by ext i; simp
  have hm (d : α→₀ℕ) (c : K) : (φ (monomial d c)).totalDegree ≤ d.degree := by
    rw [he,aeval_monomial,Finsupp.prod]
    apply (totalDegree_mul _ _).trans
    change (C c : MvPolynomial β K).totalDegree+_ ≤ _
    rw [totalDegree_C,zero_add]
    apply (totalDegree_finsetProd _ _).trans
    calc
      (∑ i ∈ d.support, ((φ (X i))^(d i)).totalDegree) ≤
          ∑ i ∈ d.support,d i := by
        apply Finset.sum_le_sum
        intro i _
        exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hφ i))
      _ = d.degree := rfl
  conv_lhs => rw [p.as_sum,map_sum]
  exact totalDegree_finsetSum_le (fun d hd => (hm d _).trans (le_totalDegree hd))

end General

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [LinearOrder ι]
attribute [local instance] ConstrainedGramActual.optionLinearOrder
local instance optionLT : LT (Option ι) :=
  (ConstrainedGramActual.optionLinearOrder (ι:=ι)).toLT

theorem entry_degree (i j : ι) : (entry (K:=K) i j).totalDegree=1 := by
  unfold entry
  split_ifs <;> exact totalDegree_X _

theorem offEntry_degree_le (i j : Option ι) : (offEntry (K:=K) i j).totalDegree≤1 := by
  unfold offEntry
  split_ifs <;> simp

theorem augmented_degree_le (i j : Option ι) : (augmented (K:=K) i j).totalDegree≤1 := by
  have hsum (j : ι) : (∑ i : ι,entry (K:=K) i j).totalDegree≤1 :=
    totalDegree_finsetSum_le (fun i _ => (entry_degree i j).le)
  have hsum' (i : ι) : (∑ j : ι,entry (K:=K) i j).totalDegree≤1 :=
    totalDegree_finsetSum_le (fun j _ => (entry_degree i j).le)
  have hall : (∑ i : ι,∑ j : ι,entry (K:=K) i j).totalDegree≤1 :=
    totalDegree_finsetSum_le (fun i _ => hsum' i)
  have htwo : (2 : Gram (K:=K) (ι:=ι)).totalDegree=0 := by
    rw [←map_ofNat (C : K →+* Gram (K:=K) (ι:=ι)),totalDegree_C]
  rcases i with _|i <;> rcases j with _|j
  all_goals
    simp only [augmented]
    apply (totalDegree_mul _ _).trans
    simp only [totalDegree_neg,htwo,zero_add]
  · exact hall
  · exact hsum j
  · exact hsum' i
  · exact (entry_degree i j).le

/-- A degree-d conserved scalar representative is mapped to a degree-at-most-d
Gram representative; no increase is hidden in the quotient dictionary. -/
theorem toGram_degree_le (p : Mandelstam (K:=K) (ι:=ι)) :
    (toGram p).totalDegree≤p.totalDegree := by
  apply totalDegree_algHom_le
  intro e
  simpa only [toGram,offEval,aeval_X] using augmented_degree_le e.1.1 e.1.2

theorem fromGram_degree_le (p : Gram (K:=K) (ι:=ι)) :
    (fromGram p).totalDegree≤p.totalDegree := by
  apply totalDegree_algHom_le
  intro e
  simp only [fromGram,aeval_X]
  apply (totalDegree_mul _ _).trans
  simpa only [totalDegree_C,zero_add] using offEntry_degree_le (some e.1.1) (some e.1.2)

end
end YMEYM.ConstrainedGramDegree
