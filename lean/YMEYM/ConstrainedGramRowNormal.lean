import YMEYM.ConstrainedGramElimination

/-!
# Polynomial normal form for the conservation rows

This proves a polynomial kernel identity from the explicit substitutions.
No equality of ideals is inferred from agreement on points.
-/
namespace YMEYM.ConstrainedGramRowNormal
set_option autoImplicit false
noncomputable section
open MvPolynomial

variable {K E V : Type*} [Field K] [CharZero K]
variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

abbrev Free (e₀ : E) := {e : E // e ≠ e₀}
abbrev Full := MvPolynomial (E ⊕ V) K
abbrev Normal (e₀ : E) := MvPolynomial (Free e₀) K

def edgeSum {R : Type*} [AddCommMonoid R] (u v : E → V) (h : E → R) (i : V) : R :=
  ∑ e, ((if u e = i then h e else 0) + (if v e = i then h e else 0))

theorem sum_edgeSum {R : Type*} [AddCommMonoid R] (u v : E → V) (h : E → R) :
    (∑ i, edgeSum u v h i) = (∑ e, h e) + ∑ e, h e := by
  unfold edgeSum
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib]

theorem map_edgeSum {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (f : R →+ S) (u v : E → V) (h : E → R) (i : V) :
    f (edgeSum u v h i) = edgeSum u v (fun e => f (h e)) i := by
  simp only [edgeSum,map_sum,map_add,apply_ite,map_zero]

def row (u v : E → V) : Option V → Full (K:=K) (E:=E) (V:=V)
  | some i => X (.inr i) + edgeSum u v (fun e => X (.inl e)) i
  | none => ∑ i, X (.inr i)

def rowIdeal (u v : E → V) : Ideal (Full (K:=K) (E:=E) (V:=V)) :=
  Ideal.span (Set.range (row (K:=K) u v))

def base (e₀ : E) (e : E) : Normal (K:=K) e₀ :=
  if h : e ≠ e₀ then X ⟨e,h⟩ else 0

def hardNormal (e₀ : E) (e : E) : Normal (K:=K) e₀ :=
  base e₀ e - if e=e₀ then ∑ a, base e₀ a else 0

theorem sum_hardNormal (e₀ : E) : (∑ e, hardNormal (K:=K) e₀ e)=0 := by
  simp [hardNormal,Finset.sum_sub_distrib]

def forward (u v : E → V) (e₀ : E) :
    Full (K:=K) (E:=E) (V:=V) →ₐ[K] Normal (K:=K) e₀ :=
  aeval (Sum.elim (hardNormal e₀) (fun i => -edgeSum u v (hardNormal e₀) i))

def backward (e₀ : E) : Normal (K:=K) e₀ →ₐ[K] Full (K:=K) (E:=E) (V:=V) :=
  aeval (fun e => X (.inl e.1))

theorem forward_backward (u v : E → V) (e₀ : E) :
    (forward (K:=K) u v e₀).comp (backward e₀) = AlgHom.id K (Normal (K:=K) e₀) := by
  ext e
  simp [forward,backward,hardNormal,base,e.2]

theorem forward_row (u v : E → V) (e₀ : E) (i : Option V) :
    forward (K:=K) u v e₀ (row u v i)=0 := by
  cases i with
  | some i =>
    simp only [row,map_add]
    have hm := map_edgeSum (forward (K:=K) u v e₀).toAddMonoidHom u v
      (fun e => X (.inl e)) i
    change forward u v e₀ (edgeSum u v (fun e => X (.inl e)) i) =
      edgeSum u v (fun e => forward u v e₀ (X (.inl e))) i at hm
    rw [hm]
    simp only [forward,aeval_X,Sum.elim_inl,Sum.elim_inr,neg_add_cancel]
  | none =>
    simp only [row,map_sum,forward,aeval_X,Sum.elim_inr,Finset.sum_neg_distrib]
    rw [sum_edgeSum,sum_hardNormal]
    simp

theorem quotient_last (u v : E → V) (i : V) :
    Ideal.Quotient.mk (rowIdeal (K:=K) u v) (X (.inr i)) =
      -edgeSum u v (fun e => Ideal.Quotient.mk (rowIdeal (K:=K) u v) (X (.inl e))) i := by
  have h : Ideal.Quotient.mk (rowIdeal (K:=K) u v) (row u v (some i))=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨some i,rfl⟩)
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [row,map_add,edgeSum,map_sum,apply_ite,map_zero] using h

theorem quotient_hard_sum (u v : E → V) :
    (∑ e, Ideal.Quotient.mk (rowIdeal (K:=K) u v) (X (.inl e)))=0 := by
  let q := Ideal.Quotient.mk (rowIdeal (K:=K) u v)
  have h : (∑ i, q (X (.inr i)))=0 := by
    have hh : q (row u v none)=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨none,rfl⟩)
    simpa only [row,map_sum] using hh
  have hl : ∀ i, q (X (.inr i)) = -edgeSum u v (fun e => q (X (.inl e))) i :=
    quotient_last u v
  simp_rw [hl] at h
  rw [Finset.sum_neg_distrib,sum_edgeSum,neg_eq_zero] at h
  have ht : (2:K) • (∑ e, q (X (.inl e)))=0 := by
    simpa only [two_smul] using h
  have ht' := congrArg (fun x => (1/2:K) • x) ht
  simpa only [smul_smul,one_div_mul_cancel (by norm_num : (2:K)≠0),one_smul,smul_zero] using ht'

theorem quotient_backward_hard (u v : E → V) (e₀ : E) (e : E) :
    Ideal.Quotient.mk (rowIdeal (K:=K) u v) (backward (V:=V) e₀ (hardNormal e₀ e)) =
      Ideal.Quotient.mk (rowIdeal (K:=K) u v) (X (.inl e)) := by
  let q := Ideal.Quotient.mk (rowIdeal (K:=K) u v)
  have hb : ∀ a, q (backward (V:=V) e₀ (base (K:=K) e₀ a)) =
      q (X (.inl a)) - if a=e₀ then q (X (.inl e₀)) else 0 := by
    intro a
    by_cases ha : a=e₀
    · subst a
      simp [base,backward]
    · simp [base,backward,ha]
  have hs : (∑ a, q (backward (V:=V) e₀ (base (K:=K) e₀ a))) = -q (X (.inl e₀)) := by
    simp_rw [hb]
    simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [quotient_hard_sum]
    simp
  change q (backward e₀ (hardNormal e₀ e)) = q (X (.inl e))
  simp only [hardNormal,map_sub,apply_ite,map_sum,map_zero]
  rw [hb,hs]
  by_cases he : e=e₀ <;> simp [he]

theorem normalIdeal_le_rows (u v : E → V) (e₀ : E) :
    ConstrainedGramElimination.normalIdeal (forward (K:=K) u v e₀) (backward e₀) ≤
      rowIdeal (K:=K) u v := by
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,sub_eq_zero]
  cases a with
  | inl e =>
    simpa only [forward,aeval_X,Sum.elim_inl] using
      (quotient_backward_hard u v e₀ e).symm
  | inr i =>
    rw [quotient_last]
    simp only [forward,aeval_X,Sum.elim_inr,map_neg,edgeSum,map_sum,map_add,apply_ite,map_zero]
    simp only [quotient_backward_hard]

/-- Exact kernel of the explicit conservation substitution, at every size. -/
theorem kernel_forward (u v : E → V) (e₀ : E) :
    RingHom.ker (forward (K:=K) u v e₀).toRingHom = rowIdeal (K:=K) u v := by
  apply le_antisymm
  · rw [ConstrainedGramElimination.kernel_eq_normalIdeal _ _ (forward_backward u v e₀)]
    exact normalIdeal_le_rows u v e₀
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact forward_row u v e₀ i

theorem forward_surjective (u v : E → V) (e₀ : E) :
    Function.Surjective (forward (K:=K) u v e₀) := by
  intro p
  exact ⟨backward e₀ p,DFunLike.congr_fun (forward_backward u v e₀) p⟩

/-- Scheme-level polynomial presentation of the row quotient. -/
def quotientEquiv (u v : E → V) (e₀ : E) :
    (Full (K:=K) (E:=E) (V:=V) ⧸ rowIdeal (K:=K) u v) ≃ₐ[K] Normal (K:=K) e₀ :=
  (Ideal.quotientEquivAlgOfEq K (kernel_forward u v e₀).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (forward_surjective u v e₀))

theorem quotientEquiv_mk (u v : E → V) (e₀ : E) (p : Full (K:=K) (E:=E) (V:=V)) :
    quotientEquiv u v e₀ (Ideal.Quotient.mk _ p) = forward u v e₀ p := rfl

end
end YMEYM.ConstrainedGramRowNormal
