import PionToolkit.Poles

open Polynomial YMEYM

namespace PionToolkit.Examples

/-- With two specified simple poles and a cubic numerator bound, zero residues leave an affine quotient. -/
theorem twoSimplePolesCancel (p : ℚ[X]) (hneg : p.eval (-3) = 0) (hpos : p.eval 5 = 0)
    (hdegree : p.natDegree ≤ 3) :
    ∃ q : ℚ[X], p = channelDenominator {(-3 : ℚ), 5} * q ∧ q.natDegree ≤ 1 ∧
      ∀ z : ℚ, (∀ a ∈ ({(-3 : ℚ), 5} : Finset ℚ), z ≠ a) →
        p.eval z / (channelDenominator {(-3 : ℚ), 5}).eval z = q.eval z := by
  refine polynomial_of_zero_residues {(-3 : ℚ), 5} p 1 ?_ ?_
  · intro a ha
    apply (simpleResidue_eq_zero_iff _ _ _).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hneg
    · exact hpos
  · have hcard : ({(-3 : ℚ), 5} : Finset ℚ).card = 2 := by decide
    simpa only [hcard] using hdegree

/-- A numerator vanishing only at the first channel cannot cancel both denominator factors. -/
theorem missingSecondResidueCounterexample :
    ¬ (∀ p : ℚ[X], p.eval (-3) = 0 → p.natDegree ≤ 3 →
      ∃ q : ℚ[X], p = channelDenominator {(-3 : ℚ), 5} * q) := by
  intro cancellation
  have hzero : (X - C (-3 : ℚ)).eval (-3) = 0 := by simp
  have hdegree : (X - C (-3 : ℚ)).natDegree ≤ 3 := by
    rw [natDegree_X_sub_C]
    decide
  obtain ⟨q, hq⟩ := cancellation _ hzero hdegree
  have hroot : (channelDenominator ({(-3 : ℚ), 5} : Finset ℚ)).eval (5 : ℚ) = 0 := by
    simp only [channelDenominator, eval_prod, eval_sub, eval_X, eval_C]
    have hmem : (5 : ℚ) ∈ ({(-3 : ℚ), 5} : Finset ℚ) := by simp
    exact Finset.prod_eq_zero hmem (sub_self _)
  have hvalue : (X - C (-3 : ℚ)).eval 5 = (channelDenominator {(-3 : ℚ), 5} * q).eval 5 :=
    congrArg (fun f : ℚ[X] => f.eval 5) hq
  rw [eval_mul, hroot, zero_mul, eval_sub, eval_X, eval_C] at hvalue
  norm_num at hvalue

end PionToolkit.Examples
