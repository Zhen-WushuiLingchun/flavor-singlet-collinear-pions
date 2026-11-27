import YMEYM.Round8Supplement

set_option autoImplicit false

namespace PionProjection.TracePair

noncomputable section

open scoped BigOperators

universe u

theorem reducedPfaffian_of_minor (minor : MinorIdentityContract.{u}) :
    ReducedPfaffianContract.{u} := by
  intro K _ _ n z kk i j p q he hi hij hj hp hpq hq hsym hsep hsum hscat
  let A : ℕ → ℕ → K := fun a b => if a = b then 0 else kk a b / (z a - z b)
  let all : List ℕ := (List.range n).map (· + 1)
  change (∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, A a b * z b = 0) ∧
    (-1 : K) ^ (i + j) / (z i - z j) * PfaffianPhase.pf A (all.filter fun a => a ≠ i ∧ a ≠ j) =
      (-1 : K) ^ (p + q) / (z p - z q) * PfaffianPhase.pf A (all.filter fun a => a ≠ p ∧ a ≠ q)
  have hdiag (a : ℕ) : A a a = 0 := by simp [A]
  have hskew (a b : ℕ) : A a b = -A b a := by
    by_cases h : a = b
    · simp [h, hdiag]
    · simp only [A, h, Ne.symm h, if_false]
      rw [hsym b a, show z b - z a = -(z a - z b) by ring, div_neg, neg_neg]
  have hdiff {a b : ℕ} (ha : 1 ≤ a) (han : a ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n)
      (hne : a ≠ b) : z a - z b ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact hsep a b ha hab hbn
    · exact (hsep b a hb hba han).symm
  have hone (a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
      ∑ b ∈ Finset.Icc 1 n, A a b * (1 : K) = 0 := by
    simpa only [mul_one] using hscat a ha han
  have hz (a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
      ∑ b ∈ Finset.Icc 1 n, A a b * z b = 0 := by
    have hterm (b : ℕ) (hb : b ∈ Finset.Icc 1 n) :
        A a b * z b = z a * A a b - if a = b then 0 else kk a b := by
      by_cases h : a = b
      · simp [h, hdiag]
      · have hd := hdiff ha han (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2 h
        simp only [A, h, if_false]
        field_simp
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hA : ∑ b ∈ Finset.Icc 1 n, A a b = 0 := by simpa only [mul_one] using hone a ha han
    rw [hA, hsum a ha han, mul_zero, sub_zero]
  refine ⟨hz, ?_⟩
  have h := minor K n A (fun _ => 1) z i j p q he hi hij hj hp hpq hq hskew hdiag hone hz
  change (-1 : K) ^ (i + j) * PfaffianPhase.pf A (all.filter fun a => a ≠ i ∧ a ≠ j) *
      ((1 : K) * z q - 1 * z p) =
    (-1 : K) ^ (p + q) * PfaffianPhase.pf A (all.filter fun a => a ≠ p ∧ a ≠ q) *
      ((1 : K) * z j - 1 * z i) at h
  simp only [one_mul] at h
  have hijz : z i - z j ≠ 0 := sub_ne_zero.mpr (hsep i j hi hij hj)
  have hpqz : z p - z q ≠ 0 := sub_ne_zero.mpr (hsep p q hp hpq hq)
  suffices hh :
      ((-1 : K) ^ (i + j) * PfaffianPhase.pf A (all.filter fun a => a ≠ i ∧ a ≠ j)) /
          (z i - z j) =
        ((-1 : K) ^ (p + q) * PfaffianPhase.pf A (all.filter fun a => a ≠ p ∧ a ≠ q)) /
          (z p - z q) by
    simpa only [div_mul_eq_mul_div] using hh
  apply (div_eq_div_iff hijz hpqz).mpr
  rw [show z p - z q = -(z q - z p) by ring, show z i - z j = -(z j - z i) by ring,
    mul_neg, mul_neg, h]

#print axioms reducedPfaffian_of_minor

end
end PionProjection.TracePair

