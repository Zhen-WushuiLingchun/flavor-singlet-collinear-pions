import PionToolkit.Soft

open Polynomial YMEYM.SoftUniqueness

namespace PionToolkit.Examples

/-- Two distinct double zeros force a polynomial of degree at most three to vanish. -/
theorem twoWeightedSoftPointsForceZero (p : ℚ[X])
    (hdegree : p.natDegree ≤ 3) (hneg : (X - C (-2 : ℚ)) ^ 2 ∣ p)
    (hpos : (X - C (3 : ℚ)) ^ 2 ∣ p) : p = 0 := by
  let points : Bool → ℚ := fun b => if b then 3 else -2
  have hinj : Function.Injective points := by
    intro i j hij
    cases i <;> cases j
    · rfl
    · norm_num [points] at hij
    · norm_num [points] at hij
    · rfl
  refine eq_zero_of_natDegree_lt_sum_weights hinj (fun _ => 2) ?_ hdegree ?_
  · intro i
    cases i
    · exact hneg
    · exact hpos
  · decide

/-- At the total weight, the product of the two prescribed factors survives. -/
theorem softWeightEqualityCounterexample :
    ¬ (∀ p : ℚ[X], p.natDegree ≤ 4 →
      (X - C (-2 : ℚ)) ^ 2 ∣ p → (X - C (3 : ℚ)) ^ 2 ∣ p → p = 0) := by
  intro uniqueness
  let points : Bool → ℚ := fun b => if b then 3 else -2
  have hdegree : (softProduct points (fun _ => 2)).natDegree ≤ 4 := by
    rw [natDegree_softProduct]
    decide
  have hzero := uniqueness _ hdegree (pow_X_sub_C_dvd_softProduct points (fun _ => 2) false)
    (pow_X_sub_C_dvd_softProduct points (fun _ => 2) true)
  exact softProduct_ne_zero points (fun _ => 2) hzero

end PionToolkit.Examples
