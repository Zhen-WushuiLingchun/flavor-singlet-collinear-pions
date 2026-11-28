import PionToolkit.GenericCuts

open MvPolynomial

namespace PionToolkit.Examples.GenericCuts

/-- A bivariate contact polynomial is determined away from one coordinate hyperplane. -/
theorem zeroOffCoordinate {K : Type*} [Field K] [IsAlgClosed K]
    (p : MvPolynomial Bool K)
    (h : ∀ x : Bool → K, x true ≠ 0 → aeval x p = 0) : p = 0 := by
  have hg : (X true : MvPolynomial Bool K) ∉ (⊥ : Ideal (MvPolynomial Bool K)) := by
    simp
  have hp := YMEYM.GenericCutCancellation.mem_of_forall_aeval_eq_zero_on_regularLocus
    (⊥ : Ideal (MvPolynomial Bool K)) (P := p) hg
    (fun x _ hx => h x (by simpa using hx))
  simpa using hp

/-- The zero multiplier gives an empty test locus, even for the nonzero constant one. -/
theorem emptyTestLocus {K : Type*} [Field K] :
    (∀ x : Bool → K, aeval x (0 : MvPolynomial Bool K) ≠ 0 →
      aeval x (1 : MvPolynomial Bool K) = 0) ∧ (1 : MvPolynomial Bool K) ≠ 0 := by
  simp

end PionToolkit.Examples.GenericCuts
