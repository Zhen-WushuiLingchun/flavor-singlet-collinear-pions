import Mathlib
import YMEYM.ConstrainedGramActual

/-!
# Non-circular linear elimination infrastructure and concrete variable values

This file contains two different kinds of results:
(1) a scheme-level polynomial retraction / kernel theorem, proved directly;
(2) the explicit all-multiplicity Mandelstam variable-value dictionary.
The final identification of the two presentations of the physical row ideal
is NOT claimed in this file. See README.md for the remaining application obligations.
-/

namespace YMEYM.ConstrainedGramElimination
set_option autoImplicit false
noncomputable section
open MvPolynomial

section PolynomialRetraction
variable {K α β : Type*} [CommRing K]

/-- Relations of an explicitly given polynomial normal form. -/
def normalIdeal (f : MvPolynomial α K →ₐ[K] MvPolynomial β K)
    (g : MvPolynomial β K →ₐ[K] MvPolynomial α K) : Ideal (MvPolynomial α K) :=
  Ideal.span (Set.range (fun a => X a - g (f (X a))))

/-- The quotient normal-form identity is derived on generators, not assumed. -/
theorem quotient_normal (f : MvPolynomial α K →ₐ[K] MvPolynomial β K)
    (g : MvPolynomial β K →ₐ[K] MvPolynomial α K)
    (p : MvPolynomial α K) :
    Ideal.Quotient.mk (normalIdeal f g) p =
      Ideal.Quotient.mk (normalIdeal f g) (g (f p)) := by
  let q := Ideal.Quotient.mkₐ K (normalIdeal f g)
  have h : q = (q.comp g).comp f := by
    ext a
    change Ideal.Quotient.mk (normalIdeal f g) (X a) =
      Ideal.Quotient.mk (normalIdeal f g) (g (f (X a)))
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨a,rfl⟩)
  exact DFunLike.congr_fun h p

/-- Exact polynomial kernel from a proved substitution retraction. The sole
hypothesis is an equality of the two explicit substitutions on the free
polynomial ring; no kernel, radical or quotient-exactness hypothesis occurs. -/
theorem kernel_eq_normalIdeal (f : MvPolynomial α K →ₐ[K] MvPolynomial β K)
    (g : MvPolynomial β K →ₐ[K] MvPolynomial α K)
    (hfg : f.comp g = AlgHom.id K (MvPolynomial β K)) :
    RingHom.ker f.toRingHom = normalIdeal f g := by
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [quotient_normal f g p]
    change f p = 0 at hp
    simp [hp]
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change f (X a - g (f (X a))) = 0
    have h := DFunLike.congr_fun hfg (f (X a))
    simp only [AlgHom.comp_apply,AlgHom.id_apply] at h
    simp [h]

end PolynomialRetraction

section ConcreteValues
variable {K E V : Type*} [Field K] [CharZero K]
variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

/-- Incidence sum. For physical kinematics E is the strict hard-pair set. -/
def edgeRow (u v : E → V) (h : E → K) (i : V) : K :=
  ∑ e, ((if u e = i then h e else 0) + (if v e = i then h e else 0))

/-- Every edge is counted twice, proved for arbitrary finite vertex/edge sets. -/
theorem sum_edgeRow (u v : E → V) (h : E → K) :
    (∑ i, edgeRow u v h i) = 2 * ∑ e, h e := by
  unfold edgeRow
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib,two_mul]

def conservation (u v : E → V) (s : E ⊕ V → K) : Option V → K
  | some i => s (.inr i) + edgeRow u v (fun e => s (.inl e)) i
  | none => ∑ i, s (.inr i)

abbrev ConservedValues (u v : E → V) :=
  {s : E ⊕ V → K // ∀ i, conservation u v s i = 0}

abbrev Free (e₀ : E) := {e : E // e ≠ e₀}

/-- Extend a free assignment by zero on the distinguished hard pair. -/
def base (e₀ : E) (z : Free e₀ → K) (e : E) : K :=
  if h : e ≠ e₀ then z ⟨e,h⟩ else 0

/-- Replace the distinguished pair by minus the sum of all other hard pairs. -/
def normalHard (e₀ : E) (z : Free e₀ → K) (e : E) : K :=
  base e₀ z e - if e=e₀ then ∑ a, base e₀ z a else 0

theorem sum_normalHard (e₀ : E) (z : Free e₀ → K) :
    (∑ e, normalHard e₀ z e) = 0 := by
  simp [normalHard,Finset.sum_sub_distrib]

def normalValues (u v : E → V) (e₀ : E) (z : Free e₀ → K) : E ⊕ V → K
  | .inl e => normalHard e₀ z e
  | .inr i => -edgeRow u v (normalHard e₀ z) i

theorem normalValues_conserved (u v : E → V) (e₀ : E) (z : Free e₀ → K) :
    ∀ i, conservation u v (normalValues u v e₀ z) i = 0 := by
  intro i
  cases i with
  | some i => simp [conservation,normalValues]
  | none =>
      simp only [conservation,normalValues,Finset.sum_neg_distrib]
      rw [sum_edgeRow,sum_normalHard]
      simp

theorem conserved_last (u v : E → V) (s : ConservedValues (K:=K) u v) (i : V) :
    s.1 (.inr i) = -edgeRow u v (fun e => s.1 (.inl e)) i := by
  have h := s.2 (some i)
  change s.1 (.inr i) + edgeRow u v (fun e => s.1 (.inl e)) i = 0 at h
  exact eq_neg_iff_add_eq_zero.mpr h

/-- The final conservation equation becomes twice the hard-pair sum. -/
theorem conserved_hard_sum (u v : E → V) (s : ConservedValues (K:=K) u v) :
    (∑ e, s.1 (.inl e)) = 0 := by
  have h := s.2 none
  change (∑ i, s.1 (.inr i)) = 0 at h
  simp_rw [conserved_last u v s] at h
  rw [Finset.sum_neg_distrib,sum_edgeRow] at h
  have htwo : (2 : K) * (∑ e, s.1 (.inl e)) = 0 := neg_eq_zero.mp h
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- Reconstruct a zero-sum hard assignment from its free coordinates. -/
theorem normalHard_restrict (e₀ : E) (h : E → K) (hz : ∑ e, h e = 0) :
    normalHard e₀ (fun e : Free e₀ => h e.1) = h := by
  have hb : ∀ e, base e₀ (fun a : Free e₀ => h a.1) e =
      h e - if e=e₀ then h e₀ else 0 := by
    intro e
    by_cases he : e=e₀
    · subst e
      simp [base]
    · simp [base,he]
  have hsum : (∑ e, base e₀ (fun a : Free e₀ => h a.1) e) = -h e₀ := by
    simp_rw [hb]
    simp [Finset.sum_sub_distrib,hz]
  funext e
  rw [normalHard,hb,hsum]
  by_cases he : e=e₀ <;> simp [he]

/-- Both substitutions and their inverses, at arbitrary multiplicity. This is
an equivalence of value assignments; it is not used to infer ideal equality
from equality on points. -/
def valuesEquiv (u v : E → V) (e₀ : E) :
    ConservedValues (K:=K) u v ≃ (Free e₀ → K) where
  toFun s e := s.1 (.inl e.1)
  invFun z := ⟨normalValues u v e₀ z,normalValues_conserved u v e₀ z⟩
  left_inv s := by
    apply Subtype.ext
    have hh := normalHard_restrict e₀ (fun e => s.1 (.inl e))
      (conserved_hard_sum u v s)
    funext t
    cases t with
    | inl e => exact congrFun hh e
    | inr i =>
        change -edgeRow u v (normalHard e₀ (fun e => s.1 (.inl e.1))) i = s.1 (.inr i)
        rw [hh]
        exact (conserved_last u v s i).symm
  right_inv z := by
    funext e
    simp [normalValues,normalHard,base,e.2]

end ConcreteValues

section PhysicalSpecialization
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [LinearOrder ι]

/-- Specialization to every hard unordered pair. For ι=Fin(N-1), choose
 e₀=(N-3,N-2) in zero-based indexing; this is paper pair (N-2,N-1). -/
def mandelstamValuesEquiv (e₀ : ConstrainedGramActual.StrictPair ι) :=
  valuesEquiv (K:=K)
    (fun e : ConstrainedGramActual.StrictPair ι => e.1.1)
    (fun e : ConstrainedGramActual.StrictPair ι => e.1.2) e₀

end PhysicalSpecialization
end
end YMEYM.ConstrainedGramElimination
