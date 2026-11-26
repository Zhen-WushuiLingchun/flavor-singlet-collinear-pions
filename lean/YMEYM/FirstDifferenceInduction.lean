import YMEYM.FirstDifferenceData
import YMEYM.SoftUniqueness

/-!
# From zero residues to equality at every odd multiplicity

The algebraic theorem `shifted_difference_zero` combines denominator removal,
preservation of the soft factors, and the soft-weight degree bound. The second
theorem propagates a five-state seed by strong induction.

The index `m` counts pion pairs: there are `2*m` pions and one singlet. Kinematic
configuration types `Configuration m` are arbitrary. The representation, soft
conditions, and consequence of factorization are explicit arguments. This file
does not construct those arguments for the disk or chiral amplitude families.
-/

namespace YMEYM

noncomputable section

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- A represented first difference with at least six pions vanishes identically. -/
theorem shifted_difference_zero {n : ℕ} (d : ShiftData K n) (hn : 6 ≤ n)
    (hr : d.zeroResidues) (hp : d.pionSoft) (hs : d.singletSoft) :
    d.numerator = 0 ∧ d.atZero = 0 := by
  obtain ⟨q, hfactor, hdegree, hpion, hsinglet, hvalue⟩ :=
    shifted_contact_exists d hr hp hs
  have hinj : Function.Injective (fun i : Fin n => d.softPoint (some i)) := by
    intro i j hij
    exact Option.some.inj (d.softPoint_injective hij)
  have hdistinct : ∀ i : Fin n, d.softPoint (some i) ≠ d.softPoint none := by
    intro i hi
    exact Option.some_ne_none i (d.softPoint_injective hi)
  have hq : q = 0 :=
    SoftUniqueness.eq_zero_of_pion_singlet hn hinj hdistinct hpion hsinglet hdegree
  constructor
  · simpa [hq] using hfactor
  · simpa [hq] using hvalue

/-- Conditional all-multiplicity uniqueness with every physical interface visible.

`same_residues` expresses the consequence of factorization and lower-multiplicity
agreement. It does not assume equality at the current multiplicity. `represents`
identifies the rational shift at zero with the difference to be proved zero.
Actual amplitude constructions must supply these arguments, including nonempty
physical configuration spaces and the conserved-shift data.
-/
theorem all_multiplicity_uniqueness
    {Configuration : ℕ → Type*}
    (A B : (m : ℕ) → Configuration m → K)
    (data : (m : ℕ) → Configuration m → ShiftData K (2 * m))
    (seed : ∀ k, B 2 k = A 2 k)
    (represents : ∀ m, 3 ≤ m → ∀ k, (data m k).atZero = B m k - A m k)
    (pion_soft : ∀ m, 3 ≤ m → ∀ k, (data m k).pionSoft)
    (singlet_soft : ∀ m, 3 ≤ m → ∀ k, (data m k).singletSoft)
    (same_residues : ∀ m, 3 ≤ m →
      (∀ j, 2 ≤ j → j < m → ∀ k, B j k = A j k) →
      ∀ k, (data m k).zeroResidues) :
    ∀ m, 2 ≤ m → ∀ k, B m k = A m k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm k
    by_cases hseed : m = 2
    · subst m
      exact seed k
    · have hm3 : 3 ≤ m := by omega
      have hres := same_residues m hm3 (fun j hj hjm => ih j hjm hj) k
      have hzero := (shifted_difference_zero (data m k) (by omega)
        hres (pion_soft m hm3 k) (singlet_soft m hm3 k)).2
      exact sub_eq_zero.mp ((represents m hm3 k).symm.trans hzero)

end

end YMEYM
