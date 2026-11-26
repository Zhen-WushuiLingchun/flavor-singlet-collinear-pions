import YMEYM.FiniteCommonKernel20261003
import YMEYM.InteriorGramCutClassification20261003

/-! One unrestricted Gram point on C = B_I = 0 avoids every proper hard
channel and every half channel except the chosen complementary pair. -/

set_option autoImplicit false

namespace YMEYM.InteriorGramCutOpenDomain20261003

noncomputable section

open FiniteEdgeGram20261003 InteriorGramCutClassification20261003
open FiniteCommonKernel20261003

variable {h : ℕ} {K : Type*} [Field K]

abbrev HardIndex (h : ℕ) :=
  {U : Finset (Fin h) // 2 ≤ U.card ∧ U.card < h}

abbrev HalfIndex (I : Finset (Fin h)) :=
  {U : Finset (Fin h) // 0 < U.card ∧ U.card < h ∧ U ≠ I ∧ U ≠ Iᶜ}

abbrev ExcludedChannel (I : Finset (Fin h)) := HardIndex h ⊕ HalfIndex I

def excludedCoeff (I : Finset (Fin h)) : ExcludedChannel I → Edge h → K
  | .inl U => hardCoeff U.val
  | .inr U => halfCoeff U.val

/-- The actual finite simultaneous avoidance condition in unrestricted edges. -/
def InteriorOpenDomain (I : Finset (Fin h)) (x : Edge h → K) : Prop :=
  totalMass x = 0 ∧ crossMass I x = 0 ∧
    (∀ U : Finset (Fin h), 2 ≤ U.card → U.card < h → hardMass U x ≠ 0) ∧
    (∀ U : Finset (Fin h), 0 < U.card → U.card < h → U ≠ I → U ≠ Iᶜ →
      halfMass U x ≠ 0)

variable [CharZero K]

theorem excludedCoeff_not_mem_cutSpan {I : Finset (Fin h)}
    (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card) (c : ExcludedChannel I) :
    excludedCoeff (K := K) I c ∉ cutSpan I := by
  cases c with
  | inl U =>
      exact hardCoeff_not_mem_cutSpan_of_card_lt hI hJ U.property.1 U.property.2
  | inr U =>
      obtain ⟨hU0, hUlt, hUI, hUJ⟩ := U.property
      intro hh
      have hor := (halfCoeff_mem_cutSpan_iff_of_card_lt hI hJ hU0 hUlt).mp hh
      exact hor.elim hUI hUJ

/-- No channel nonvanishing or common witness is an input to this theorem. -/
theorem exists_interior_common_nonzero {I : Finset (Fin h)}
    (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card) :
    ∃ x : Edge h → K, totalMass x = 0 ∧ crossMass I x = 0 ∧
      (∀ U : Finset (Fin h), 2 ≤ U.card → U.card < h → hardMass U x ≠ 0) ∧
      (∀ U : Finset (Fin h), 0 < U.card → U.card < h → U ≠ I → U ≠ Iᶜ →
        halfMass U x ≠ 0) := by
  obtain ⟨x, hC, hB, hall⟩ := exists_common_kernel_avoiding
    (totalCoeff h) (crossCoeff I) (excludedCoeff (K := K) I)
    (excludedCoeff_not_mem_cutSpan hI hJ)
  refine ⟨x, ?_, hB, ?_, ?_⟩
  · simpa [coefficientPair, totalCoeff, totalMass] using hC
  · intro U hU2 hUlt
    simpa only [excludedCoeff, coefficientPair, hardMass] using
      hall (.inl ⟨U, hU2, hUlt⟩)
  · intro U hU0 hUlt hUI hUJ
    simpa only [excludedCoeff, coefficientPair, eval_halfCoeff] using
      hall (.inr ⟨U, hU0, hUlt, hUI, hUJ⟩)

theorem exists_interiorOpenDomain {I : Finset (Fin h)}
    (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card) :
    ∃ x : Edge h → K, InteriorOpenDomain I x :=
  exists_interior_common_nonzero hI hJ

end

end YMEYM.InteriorGramCutOpenDomain20261003
