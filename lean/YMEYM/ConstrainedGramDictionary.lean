import YMEYM.ConstrainedGramExtraction
import YMEYM.ConstrainedGramPairRows

/-!
# The exact conserved Mandelstam / Gram-linear quotient dictionary

The Gram variable is t_ij, whereas s_ij=2 t_ij. Diagonal Gram variables
vanish modulo the original linear shell ideal. The eliminated final leg
is minus the sum of the retained legs on both sides of the dictionary.
-/
namespace YMEYM.ConstrainedGramDictionary
set_option autoImplicit false
noncomputable section
open MvPolynomial ConstrainedGramActual ConstrainedGramExtraction

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [LinearOrder ι]
attribute [local instance] ConstrainedGramActual.optionLinearOrder
local instance optionLT : LT (Option ι) :=
  (ConstrainedGramActual.optionLinearOrder (ι:=ι)).toLT

theorem entry_symm (i j : ι) : entry (K:=K) i j=entry j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [entry,h.le,not_le_of_gt h]
  · rfl
  · simp [entry,h.le,not_le_of_gt h]

theorem offEntry_symm (i j : Option ι) : offEntry (K:=K) i j=offEntry j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [offEntry,h,not_lt_of_ge h.le]
  · rfl
  · simp [offEntry,h,not_lt_of_ge h.le]

def fromGram : Gram (K:=K) (ι:=ι) →ₐ[K] Mandelstam (K:=K) (ι:=ι) :=
  aeval (fun e => C (1/2:K) * offEntry (some e.1.1) (some e.1.2))

theorem fromGram_entry (i j : ι) :
    fromGram (K:=K) (entry i j)=C (1/2:K)*offEntry (some i) (some j) := by
  by_cases h : i≤j
  · simp [entry,h,fromGram]
  · simp only [entry,h,↓reduceDIte,fromGram,aeval_X]
    rw [offEntry_symm]

theorem fromGram_some (i : ι) : fromGram (K:=K) (shellLinear (some i))=0 := by
  simp [shellLinear,fromGram_entry]

theorem fromGram_none : fromGram (K:=K) (shellLinear (ι:=ι) none)=
    C (1/2:K)*((∑ i : ι,row (some i))-row none) := by
  simp only [shellLinear,map_sum,fromGram_entry,←Finset.mul_sum]
  congr 1
  have hs : (∑ i : ι,offEntry (K:=K) (some i) none)=
      ∑ i : ι,offEntry none (some i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact offEntry_symm _ _
  simp only [row,Fintype.sum_option,offEntry_self,zero_add,Finset.sum_add_distrib]
  rw [hs]
  abel

theorem fromGram_shell_mem (i : Option ι) :
    fromGram (K:=K) (shellLinear i)∈rowIdeal (K:=K) (ν:=Option ι) := by
  cases i with
  | some i => rw [fromGram_some]; exact Ideal.zero_mem _
  | none =>
    rw [fromGram_none]
    apply Ideal.mul_mem_left
    exact Ideal.sub_mem _ (Ideal.sum_mem _ (fun i _ => Ideal.subset_span ⟨some i,rfl⟩))
      (Ideal.subset_span ⟨none,rfl⟩)

theorem fromGram_ideal_le : Ideal.map (fromGram (K:=K) (ι:=ι)).toRingHom linearShellIdeal ≤
    rowIdeal (K:=K) (ν:=Option ι) := by
  rw [linearShellIdeal,Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact fromGram_shell_mem i

def augmented : Option ι → Option ι → Gram (K:=K) (ι:=ι)
  | some i,some j => 2*entry i j
  | none,some j => -2*∑ i : ι,entry i j
  | some i,none => -2*∑ j : ι,entry i j
  | none,none => 2*∑ i : ι,∑ j : ι,entry i j

theorem augmented_symm (i j : Option ι) : augmented (K:=K) i j=augmented j i := by
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · simp only [augmented]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => entry_symm i j)
  · simp only [augmented]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => entry_symm i j)
  · simp only [augmented,entry_symm i j]

theorem augmented_row (i : Option ι) : (∑ j,augmented (K:=K) i j)=0 := by
  cases i with
  | none =>
    simp only [Fintype.sum_option,augmented,←Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  | some i =>
    simp only [Fintype.sum_option,augmented,←Finset.mul_sum]
    ring

theorem augmented_diag (i : Option ι) : augmented (K:=K) i i=2*shellLinear i := by
  cases i <;> rfl

def toGram : Mandelstam (K:=K) (ι:=ι) →ₐ[K] Gram (K:=K) (ι:=ι) :=
  offEval augmented

theorem toGram_row (i : Option ι) : toGram (K:=K) (row i)=-2*shellLinear i := by
  rw [toGram,offEval_row _ augmented_symm augmented_row,augmented_diag]
  ring

theorem toGram_ideal_le : Ideal.map (toGram (K:=K) (ι:=ι)).toRingHom
    (rowIdeal (K:=K) (ν:=Option ι)) ≤ linearShellIdeal := by
  rw [rowIdeal,Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  rw [show (toGram (K:=K)).toRingHom (row i)=-2*shellLinear i from toGram_row i]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)

abbrev GramQ := Gram (K:=K) (ι:=ι) ⧸ linearShellIdeal
abbrev MandelstamQ := Mandelstam (K:=K) (ι:=ι) ⧸ rowIdeal (K:=K) (ν:=Option ι)

def gramToMandelstam : GramQ (K:=K) (ι:=ι) →ₐ[K] MandelstamQ (K:=K) (ι:=ι) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp fromGram) (by
    intro f hf
    change Ideal.Quotient.mk _ (fromGram f)=0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (fromGram_ideal_le (Ideal.mem_map_of_mem _ hf)))

def mandelstamToGram : MandelstamQ (K:=K) (ι:=ι) →ₐ[K] GramQ (K:=K) (ι:=ι) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp toGram) (by
    intro f hf
    change Ideal.Quotient.mk _ (toGram f)=0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (toGram_ideal_le (Ideal.mem_map_of_mem _ hf)))

theorem half_two {ν : Type*} : C (1/2:K)*(2 : MvPolynomial ν K)=1 := by
  calc
    C (1/2:K)*(2 : MvPolynomial ν K)=C ((1/2:K)*2) := by rw [map_mul,map_ofNat]
    _=1 := by norm_num

theorem toGram_fromGram_entry (i j : ι) :
    toGram (fromGram (K:=K) (entry i j))=
      entry i j-(if i=j then entry i i else 0) := by
  rw [fromGram_entry,map_mul]
  have hc : toGram (K:=K) (ι:=ι) (C (1/2:K))=C (1/2:K) := by simp [toGram,offEval]
  rw [hc,toGram,offEval_offEntry _ augmented_symm]
  simp only [augmented,Option.some.injEq]
  by_cases h : i=j
  · subst j; simp
  · rw [if_neg h,if_neg h,sub_zero,sub_zero,←mul_assoc,half_two,one_mul]

theorem toGram_fromGram_entry_quotient (i j : ι) :
    Ideal.Quotient.mk linearShellIdeal (toGram (fromGram (K:=K) (entry i j)))=
      Ideal.Quotient.mk linearShellIdeal (entry i j) := by
  rw [toGram_fromGram_entry,map_sub]
  have hz : Ideal.Quotient.mk linearShellIdeal (entry (K:=K) i i)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨some i,rfl⟩)
  by_cases h : i=j
  · subst j; simp [hz]
  · simp [h]

theorem fromGram_toGram_hard (i j : ι) :
    fromGram (toGram (K:=K) (offEntry (some i) (some j)))=offEntry (some i) (some j) := by
  rw [toGram,offEval_offEntry _ augmented_symm]
  simp only [augmented,Option.some.injEq]
  by_cases h : i=j
  · subst j; simp
  · rw [if_neg h,sub_zero,map_mul,map_ofNat,fromGram_entry]
    rw [←mul_assoc,mul_comm (2: Mandelstam (K:=K) (ι:=ι)) _,half_two,one_mul]

theorem fromGram_toGram_final (i : ι) :
    fromGram (toGram (K:=K) (offEntry none (some i)))=offEntry none (some i)-row (some i) := by
  rw [toGram,offEval_offEntry _ augmented_symm]
  simp only [show (none : Option ι) ≠ some i by simp,if_false,sub_zero,augmented,map_mul,map_neg,map_ofNat,map_sum,
    fromGram_entry,←Finset.mul_sum]
  have hhalf : (-2 : Mandelstam (K:=K) (ι:=ι))*C (1/2:K)=-1 := by
    rw [neg_mul,mul_comm (2: Mandelstam (K:=K) (ι:=ι)) _,half_two]
  rw [←mul_assoc,hhalf,neg_one_mul]
  have hs : (∑ j : ι,offEntry (K:=K) (some j) (some i))=
      ∑ j : ι,offEntry (some i) (some j) :=
    Finset.sum_congr rfl (fun j _ => offEntry_symm _ _)
  rw [hs]
  simp only [row,Fintype.sum_option,offEntry_symm (some i) none]
  abel

theorem mandelstam_quotient_row (i : Option ι) :
    Ideal.Quotient.mk (rowIdeal (K:=K) (ν:=Option ι)) (row i)=0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

theorem fromGram_toGram_X_quotient (e : StrictPair (Option ι)) :
    Ideal.Quotient.mk (rowIdeal (K:=K) (ν:=Option ι)) (fromGram (toGram (X e)))=
      Ideal.Quotient.mk (rowIdeal (K:=K) (ν:=Option ι)) (X e) := by
  rcases e with ⟨⟨i,j⟩,h⟩
  cases j with
  | none => exact False.elim (ConstrainedGramPairRows.option_not_lt_none i h)
  | some j =>
    have he : offEntry (K:=K) i (some j)=X ⟨(i,some j),h⟩ := by simp [offEntry,h]
    rw [←he]
    cases i with
    | none => rw [fromGram_toGram_final,map_sub,mandelstam_quotient_row,sub_zero]
    | some i => rw [fromGram_toGram_hard]

theorem to_from_quotient :
    (mandelstamToGram (K:=K) (ι:=ι)).comp gramToMandelstam=AlgHom.id K _ := by
  apply Ideal.Quotient.algHom_ext
  ext e
  change Ideal.Quotient.mk linearShellIdeal (toGram (fromGram (X e)))=
    Ideal.Quotient.mk linearShellIdeal (X e)
  have he : entry (K:=K) e.1.1 e.1.2=X e := by simp [entry,e.2]
  rw [←he]
  exact toGram_fromGram_entry_quotient _ _

theorem from_to_quotient :
    (gramToMandelstam (K:=K) (ι:=ι)).comp mandelstamToGram=AlgHom.id K _ := by
  apply Ideal.Quotient.algHom_ext
  ext e
  exact fromGram_toGram_X_quotient e

/-- Exact scheme-level equivalence R_N = T/L with s_ij=2 t_ij. -/
def quotientEquiv : MandelstamQ (K:=K) (ι:=ι) ≃ₐ[K] GramQ (K:=K) (ι:=ι) :=
  AlgEquiv.ofAlgHom mandelstamToGram gramToMandelstam to_from_quotient from_to_quotient

section Physical
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def gramPhysical (G : Matrix σ σ K) :
    Gram (K:=K) (ι:=ι) →ₐ[K] Component (K:=K) (ι:=ι) (σ:=σ) ⧸ shellIdeal G :=
  (Ideal.Quotient.mkₐ K _).comp (theta G)

theorem gramPhysical_shell_zero (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x) (i : Option ι) :
    gramPhysical (ι:=ι) G (shellLinear i)=0 := by
  change Ideal.Quotient.mk _ (theta G (shellLinear i))=0
  rw [theta_shellLinear G hs]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

def gramConstrained (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x) :
    GramQ (K:=K) (ι:=ι) →ₐ[K] Component (K:=K) (ι:=ι) (σ:=σ) ⧸ shellIdeal G :=
  Ideal.Quotient.liftₐ _ (gramPhysical G) (by
    have h : linearShellIdeal (K:=K) (ι:=ι) ≤ RingHom.ker (gramPhysical G).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact gramPhysical_shell_zero G hs i
    exact h)

theorem physical_fromGram_entry (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x) (i j : ι) :
    physical G (fromGram (entry i j))=gramPhysical (ι:=ι) G (entry i j) := by
  change Ideal.Quotient.mk _ (raw G (fromGram (entry i j)))=
    Ideal.Quotient.mk _ (theta G (entry i j))
  rw [fromGram_entry,map_mul]
  have hc : raw (ι:=ι) G (C (1/2:K))=C (1/2:K) := by simp [raw,offEval]
  rw [hc,raw,offEval_offEntry _ (physicalMatrix_symm G hs),theta_entry G hs]
  simp only [physicalMatrix,Option.some.injEq,momentum]
  by_cases h : i=j
  · subst j
    simp only [if_true,sub_self,mul_zero,map_zero]
    symm
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨some i,rfl⟩)
  · rw [if_neg h,sub_zero,←mul_assoc,half_two,one_mul]

theorem physical_fromGram (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x) :
    (physical (ι:=ι) G).comp fromGram=gramPhysical G := by
  ext e
  have he : entry (K:=K) e.1.1 e.1.2=X e := by simp [entry,e.2]
  change physical G (fromGram (X e))=gramPhysical G (X e)
  rw [←he]
  exact physical_fromGram_entry G hs _ _

/-- The actual component pullback agrees with the quotient dictionary.
The eliminated final momentum and both factors of two are included. -/
theorem constrained_dictionary (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x) :
    (constrained (ι:=ι) G hs).comp gramToMandelstam=gramConstrained G hs := by
  apply Ideal.Quotient.algHom_ext
  exact physical_fromGram G hs

theorem constrained_via_gram (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x) :
    constrained (ι:=ι) G hs=(gramConstrained G hs).comp mandelstamToGram := by
  rw [←constrained_dictionary G hs,AlgHom.comp_assoc,from_to_quotient,AlgHom.comp_id]

end Physical

end
end YMEYM.ConstrainedGramDictionary
