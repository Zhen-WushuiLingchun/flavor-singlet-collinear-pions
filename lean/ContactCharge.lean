import YMEYM.HiddenZerosFrozen
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
universe u

namespace PionProjection.HiddenZeros

open scoped BigOperators

theorem charge_sum_eq_virtuality {K : Type u} [Field K] [CharZero K]
    (r : ℕ) (s : Fin r → Fin r → K) :
    ∑ i, charge r s i = -2 * virtuality r s := by
  simp only [charge, virtuality, Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_div]
  ring

/-- The symmetric complete-graph table with the prescribed signed row sums. -/
private def chargeTable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℚ) (i j : ι) : ℚ :=
  if i = j then 0 else
    -(t i + t j - (∑ a, t a) / ((Fintype.card ι : ℚ) - 1)) / ((Fintype.card ι : ℚ) - 2)

private theorem chargeTable_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℚ) (i j : ι) : chargeTable t i j = chargeTable t j i := by
  by_cases h : i = j
  · subst j
    rfl
  simp [chargeTable, h, Ne.symm h, add_comm (t i) (t j)]

private theorem chargeTable_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℚ) (i : ι) : chargeTable t i i = 0 := by
  simp [chargeTable]

private theorem chargeTable_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℚ) (i : ι) (hc : 3 ≤ Fintype.card ι) :
    -(∑ j, chargeTable t i j) = t i := by
  let d : ℕ := Fintype.card ι
  let allOthers : Finset ι := Finset.univ.erase i
  have hs : ∑ j ∈ allOthers, t j = (∑ j, t j) - t i := by
    apply eq_sub_of_add_eq
    exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hcOthers : allOthers.card = d - 1 := by simp [allOthers, d]
  have hcCast : (allOthers.card : ℚ) = (d : ℚ) - 1 := by
    rw [hcOthers, Nat.cast_sub (by omega)]
    norm_num
  have hD1 : (d : ℚ) - 1 ≠ 0 := by
    have hd : (3 : ℚ) ≤ d := by exact_mod_cast hc
    linarith
  have hD2 : (d : ℚ) - 2 ≠ 0 := by
    have hd : (3 : ℚ) ≤ d := by exact_mod_cast hc
    linarith
  have hsum : ∑ j ∈ allOthers, chargeTable t i j = ∑ j, chargeTable t i j := by
    simpa only [chargeTable_diag, add_zero] using
      (Finset.sum_erase_add (s := Finset.univ) (chargeTable t i) (Finset.mem_univ i))
  rw [← hsum]
  have hpoint (j : ι) (hj : j ∈ allOthers) : chargeTable t i j =
      -((t i + t j - (∑ a, t a) / ((d : ℚ) - 1)) / ((d : ℚ) - 2)) := by
    rw [chargeTable, ite_eq_right (Finset.mem_erase.mp hj).1.symm, neg_div]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_div]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcCast, hs]
  field_simp
  ring

theorem charge_map : ChargeMapContract := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ r s _
    exact charge_sum_eq_virtuality r s
  · intro r t hr
    exact ⟨chargeTable t, ⟨chargeTable_symm t, chargeTable_diag t⟩,
      fun i => chargeTable_sum t i (by simpa using hr)⟩
  · intro r t hr ht
    let s := chargeTable t
    have hrow : ∀ i, charge r s i = t i := fun i => chargeTable_sum t i (by simpa using hr)
    refine ⟨s, ⟨chargeTable_symm t, chargeTable_diag t⟩, ?_, hrow⟩
    have h := charge_sum_eq_virtuality r s
    simp only [hrow, ht] at h
    linarith
  · norm_num [Matrix.det_fin_three]

/-- Extend a symmetric table on the remaining pions by a zero row and column. -/
theorem exists_zero_row_of_charge {r : ℕ} (i : Fin r) (t : Fin r → ℚ)
    (hr : 4 ≤ r) (hi : t i = 0) (ht : ∑ j, t j = 0) :
    ∃ s : Fin r → Fin r → ℚ,
      IsTable r s ∧ virtuality r s = 0 ∧ (∀ j, s i j = 0) ∧ ∀ j, charge r s j = t j := by
  let J := {j : Fin r // j ≠ i}
  have hJ : Fintype.card J = r - 1 := by
    change Fintype.card {j : Fin r // ¬ (j = i)} = r - 1
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  let table := chargeTable (ι := J) fun j => t j
  let s (a b : Fin r) := if ha : a ≠ i then if hb : b ≠ i then table ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
  have hsym (a b : Fin r) : s a b = s b a := by
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [s, ha, hb, table, chargeTable_symm]
  have hdiag (a : Fin r) : s a a = 0 := by
    by_cases ha : a = i <;> simp [s, ha, table, chargeTable_diag]
  have hzero (j : Fin r) : s i j = 0 := by simp [s]
  have hrow (a : Fin r) : charge r s a = t a := by
    by_cases ha : a = i
    · subst a
      simp [charge, hzero, hi]
    have hsum : ∑ j : J, s a j = ∑ j, s a j := by
      rw [← Finset.subtype_univ (fun j : Fin r => j ≠ i), Finset.sum_subtype_eq_sum_filter]
      apply Finset.sum_filter_of_ne
      intro j _ hj
      by_contra! hji
      exact hj (by simp [s, hji])
    have htable (j : J) : s a j = table ⟨a, ha⟩ j := by simp [s, ha, j.property]
    rw [charge, ← hsum]
    simp_rw [htable]
    exact chargeTable_sum (fun j : J => t j) ⟨a, ha⟩ (by rw [hJ]; omega)
  refine ⟨s, ⟨hsym, hdiag⟩, ?_, hzero, hrow⟩
  have h := charge_sum_eq_virtuality r s
  simp only [hrow, ht] at h
  linarith

theorem skinny_reach : SkinnyReachContract := by
  intro r i t hr hi ht
  obtain ⟨s, htab, hshell, hzero, hcharge⟩ := exists_zero_row_of_charge i t hr hi ht
  exact ⟨s, htab, hshell, ⟨(hcharge i).trans hi, fun j _ _ => hzero j⟩, hcharge⟩

end PionProjection.HiddenZeros
