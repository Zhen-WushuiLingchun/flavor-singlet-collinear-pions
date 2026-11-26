import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

/-!
# Eliminating a linear constraint in the polynomial ideal

Paper v1.14 `lem:fixed-sum`, the affine-hyperplane step. Coefficients may
themselves be multivariate polynomials. The result concerns the defining ideal,
including nilpotents, rather than merely its closed points. Primeness after
elimination implies primeness of the original two-generator ideal.
-/

namespace YMEYM.LinearElimination

noncomputable section

open Polynomial

variable {R : Type*} [CommRing R]

/-- The exact ideal after imposing `X = a`, for any coefficient ring. -/
theorem span_pair_eq_comap (a : R) (F : R[X]) :
    Ideal.span ({X-C a, F} : Set R[X]) =
      (Ideal.span ({F.eval a} : Set R)).comap (evalRingHom a) := by
  ext p
  rw [Ideal.mem_span_pair, Ideal.mem_comap, Ideal.mem_span_singleton]
  change (∃ u v : R[X], u*(X-C a)+v*F=p) ↔ F.eval a ∣ p.eval a
  constructor
  · rintro ⟨u,v,rfl⟩
    refine ⟨v.eval a, ?_⟩
    simp [mul_comm]
  · rintro ⟨b,hb⟩
    have hd : X-C a ∣ p-C b*F := by
      apply dvd_iff_isRoot.mpr
      simp [IsRoot, hb, mul_comm]
    obtain ⟨u,hu⟩ := hd
    refine ⟨u,C b,?_⟩
    linear_combination -hu

/-- Prime reduced equations pull back to the full constraint ideal. -/
theorem prime_span_pair (a : R) (F : R[X])
    (h : (Ideal.span ({F.eval a} : Set R)).IsPrime) :
    (Ideal.span ({X-C a,F} : Set R[X])).IsPrime := by
  rw [span_pair_eq_comap]
  exact Ideal.comap_isPrime (evalRingHom a) _

theorem domain_after_linear_elimination (a : R) (F : R[X])
    (h : (Ideal.span ({F.eval a} : Set R)).IsPrime) :
    IsDomain (R[X] ⧸ Ideal.span ({X-C a,F} : Set R[X])) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr (prime_span_pair a F h)

end

end YMEYM.LinearElimination
