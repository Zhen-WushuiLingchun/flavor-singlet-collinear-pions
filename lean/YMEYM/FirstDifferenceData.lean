import YMEYM.PoleRemoval

/-!
# The explicit interface between a shifted amplitude and polynomial uniqueness

`ShiftData K n` has `n` pion soft points and one singlet soft point. Its denominator
is a product of distinct channel roots; its numerator degree is at most the
denominator degree plus eight. All soft points are distinct and avoid channels.

The data are algebraic representations, not a definition of an NLSM amplitude.
The physical derivation of their properties remains an obligation when applying
this interface to the manuscript. The theorem below proves, rather than assumes,
that zero simple residues and individual numerator soft factors yield a polynomial
contact with the same individual soft factors and the required degree bound.

Here `channels` represents the remaining nonsoft poles. Removal of a channel
forced to coincide with a soft point, as discussed before the manuscript's
degree count, is a prior obligation rather than a result of this interface.
-/

namespace YMEYM

noncomputable section

open Polynomial

variable (K : Type*) [Field K]

/-- Algebraic data for a once-inserted, degree-eight first difference on a shift. -/
structure ShiftData (n : ℕ) where
  numerator : K[X]
  channels : Finset K
  softPoint : Option (Fin n) → K
  softPoint_injective : Function.Injective softPoint
  softPoint_regular : ∀ i b, b ∈ channels → softPoint i ≠ b
  zero_regular : ∀ b ∈ channels, (0 : K) ≠ b
  degree_bound : numerator.natDegree ≤ channels.card + 8

variable {K} [DecidableEq K] {n : ℕ}

/-- Value of the represented first difference at the undeformed point. -/
def ShiftData.atZero (d : ShiftData K n) : K :=
  d.numerator.eval 0 / (channelDenominator d.channels).eval 0

/-- Exact algebraic simple-residue conditions. -/
def ShiftData.zeroResidues (d : ShiftData K n) : Prop :=
  ∀ b ∈ d.channels, simpleResidue d.channels d.numerator b = 0

/-- Numerator divisibility expresses an Adler zero because soft points avoid poles. -/
def ShiftData.pionSoft (d : ShiftData K n) : Prop :=
  ∀ i : Fin n, (X - C (d.softPoint (some i))) ∣ d.numerator

/-- Algebraic order at least three at the singlet soft point. -/
def ShiftData.singletSoft (d : ShiftData K n) : Prop :=
  (X - C (d.softPoint none))^3 ∣ d.numerator

/-- The passage from rational first difference to a bounded polynomial is explicit. -/
theorem shifted_contact_exists (d : ShiftData K n)
    (hr : d.zeroResidues) (hp : d.pionSoft) (hs : d.singletSoft) :
    ∃ q : K[X], d.numerator = channelDenominator d.channels * q ∧
      q.natDegree ≤ 8 ∧
      (∀ i : Fin n, (X - C (d.softPoint (some i))) ∣ q) ∧
      (X - C (d.softPoint none))^3 ∣ q ∧ d.atZero = q.eval 0 := by
  obtain ⟨q, hfactor, hdegree, heval⟩ :=
    polynomial_of_zero_residues d.channels d.numerator 8 hr d.degree_bound
  refine ⟨q, hfactor, hdegree, ?_, ?_, ?_⟩
  · intro i
    have h := soft_factor_dvd_quotient d.channels d.numerator q
      (d.softPoint (some i)) 1 (d.softPoint_regular (some i)) hfactor
      (by simpa using hp i)
    simpa using h
  · exact soft_factor_dvd_quotient d.channels d.numerator q
      (d.softPoint none) 3 (d.softPoint_regular none) hfactor hs
  · exact heval 0 d.zero_regular

end

end YMEYM
