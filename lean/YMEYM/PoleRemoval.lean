import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Simple poles and the polynomial first difference

This module formalizes the one-variable algebra in paper v1.14, Appendix B.2.
The input is a rational function with a specified product of distinct linear
denominator factors. A residue is the numerator at a root divided by the
remaining denominator factors. Vanishing of all these residues removes the
whole denominator. A numerator-degree bound then bounds the polynomial quotient.

Identifying this representation with a physical conserved shift, showing that
all channel roots have been included and are simple, and deriving the degree
bound from the interaction are physical inputs outside this module.
-/

namespace YMEYM

noncomputable section

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-- The monic denominator for a finite set of simple channel roots. -/
def channelDenominator (s : Finset K) : K[X] := ∏ a ∈ s, (X - C a)

/-- The residue of `p / channelDenominator s` at a member of `s`. -/
def simpleResidue (s : Finset K) (p : K[X]) (a : K) : K :=
  p.eval a / ∏ b ∈ s.erase a, (a - b)

theorem residue_denominator_ne_zero (s : Finset K) (a : K) :
    (∏ b ∈ s.erase a, (a - b)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro b hb
  exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).1)

theorem simpleResidue_eq_zero_iff (s : Finset K) (p : K[X]) (a : K) :
    simpleResidue s p a = 0 ↔ p.eval a = 0 := by
  rw [simpleResidue, div_eq_iff (residue_denominator_ne_zero s a)]
  simp

/-- Individual root conditions imply cancellation of the entire simple denominator. -/
theorem channelDenominator_dvd (s : Finset K) (p : K[X])
    (hzero : ∀ a ∈ s, simpleResidue s p a = 0) :
    channelDenominator s ∣ p := by
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    exact pairwise_coprime_X_sub_C (s := fun x : K => x) Function.injective_id hab
  · intro a ha
    exact dvd_iff_isRoot.mpr ((simpleResidue_eq_zero_iff s p a).mp (hzero a ha))

omit [DecidableEq K] in
theorem channelDenominator_ne_zero (s : Finset K) : channelDenominator s ≠ 0 := by
  exact (monic_prod_X_sub_C (fun x : K => x) s).ne_zero

omit [DecidableEq K] in
theorem channelDenominator_natDegree (s : Finset K) :
    (channelDenominator s).natDegree = s.card := by
  simp [channelDenominator]

omit [DecidableEq K] in
theorem channelDenominator_eval_ne_zero (s : Finset K) (z : K)
    (hz : ∀ a ∈ s, z ≠ a) : (channelDenominator s).eval z ≠ 0 := by
  simp only [channelDenominator, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr (fun a ha => sub_ne_zero.mpr (hz a ha))

omit [DecidableEq K] in
/-- A soft factor away from the channels survives cancellation of their denominator. -/
theorem soft_factor_dvd_quotient (s : Finset K) (p q : K[X]) (a : K) (w : ℕ)
    (ha : ∀ b ∈ s, a ≠ b) (hfactor : p = channelDenominator s * q)
    (hsoft : (X - C a)^w ∣ p) : (X - C a)^w ∣ q := by
  have hcop : IsCoprime (X - C a) (channelDenominator s) := by
    apply IsCoprime.prod_right
    intro b hb
    exact pairwise_coprime_X_sub_C (s := fun x : K => x) Function.injective_id (ha b hb)
  apply hcop.pow_left.dvd_of_dvd_mul_left
  rwa [← hfactor]

/-- Zero residues plus the degree bound produce an actual polynomial quotient. -/
theorem polynomial_of_zero_residues (s : Finset K) (p : K[X]) (d : ℕ)
    (hzero : ∀ a ∈ s, simpleResidue s p a = 0)
    (hdegree : p.natDegree ≤ s.card + d) :
    ∃ q : K[X], p = channelDenominator s * q ∧ q.natDegree ≤ d ∧
      ∀ z : K, (∀ a ∈ s, z ≠ a) →
        p.eval z / (channelDenominator s).eval z = q.eval z := by
  obtain ⟨q, hq⟩ := channelDenominator_dvd s p hzero
  refine ⟨q, hq, ?_, ?_⟩
  · by_cases hq0 : q = 0
    · simp [hq0]
    · have hdeg : p.natDegree = s.card + q.natDegree := by
        rw [hq, natDegree_mul (channelDenominator_ne_zero s) hq0,
          channelDenominator_natDegree]
      omega
  · intro z hz
    rw [hq, eval_mul]
    apply (div_eq_iff (channelDenominator_eval_ne_zero s z hz)).mpr
    exact mul_comm _ _

end

end YMEYM
