import YMEYM.ActualSplitMomWord20261003
import YMEYM.FiniteEdgeGram20261003

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/actual-splitmom-gram-dictionary-20261003/ActualFiniteGramMass20261003.lean`.
Original SHA-256 `fa1b05104cbd9b3438ac8d0cdd546e9bbba4402b555c06051d2bca719c6ebe43`. -/

set_option autoImplicit false

namespace YMEYM.ActualFiniteGramMass20261003

open YMEYM.TensorGenerators275 YMEYM.ActualSplitMomWord20261003 YMEYM.FiniteEdgeGram20261003

open scoped BigOperators

noncomputable section

variable {h : ℕ} {K σ : Type*} [Field K] [Fintype σ]

def actualEdgeGram (G : Matrix σ σ K) (p : ℕ → σ → K) : Edge h → K :=
  fun e => 2 * dot G (p (e.1.1.val + 1)) (p (e.1.2.val + 1))

theorem dot_finset_sum_left {ι : Type*} (G : Matrix σ σ K)
    (s : Finset ι) (a : ι → σ → K) (b : σ → K) :
    dot G (∑ i ∈ s, a i) b = ∑ i ∈ s, dot G (a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_left]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, dot_add_left, ih]

theorem dot_finset_sum_right {ι : Type*} (G : Matrix σ σ K)
    (s : Finset ι) (a : σ → K) (b : ι → σ → K) :
    dot G a (∑ i ∈ s, b i) = ∑ i ∈ s, dot G a (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_right]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, dot_add_right, ih]

theorem edge_sum_eq (F : Fin h → Fin h → K) :
    (∑ e : Edge h, F e.1.1 e.1.2) =
      ∑ i : Fin h, ∑ j : Fin h, if i < j then F i j else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun ij : Fin h × Fin h => ij.1 < ij.2))
    (by simp) (fun ij => F ij.1 ij.2), Finset.sum_filter, Fintype.sum_prod_type]

theorem symmetric_zero_diagonal_sum (F : Fin h → Fin h → K)
    (hs : ∀ i j, F i j = F j i) (hz : ∀ i, F i i = 0) :
    (∑ i : Fin h, ∑ j : Fin h, F i j) =
      ∑ e : Edge h, 2 * F e.1.1 e.1.2 := by
  classical
  have hsplit : ∀ i j, F i j = (if i < j then F i j else 0) +
      (if j < i then F j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, not_lt.mpr hij.le]
    · simp [hz]
    · simp [hij, not_lt.mpr hij.le, hs i j]
  calc
    (∑ i : Fin h, ∑ j : Fin h, F i j) =
        (∑ i : Fin h, ∑ j : Fin h, if i < j then F i j else 0) +
          (∑ i : Fin h, ∑ j : Fin h, if j < i then F j i else 0) := by
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
      simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ i : Fin h, ∑ j : Fin h, if i < j then F i j else 0) := by
      rw [Finset.sum_comm (f := fun i j : Fin h => if j < i then F j i else 0)]
      ring
    _ = ∑ e : Edge h, 2 * F e.1.1 e.1.2 := by
      rw [← edge_sum_eq, Finset.mul_sum]

omit [Fintype σ] in
theorem hardVectorSum_eq_ite (p : ℕ → σ → K) (U : Finset (Fin h)) :
    hardVectorSum p U = ∑ i : Fin h, if i ∈ U then p (i.val + 1) else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp [hardVectorSum]

theorem actual_hard_mass (G : Matrix σ σ K) (hG : G.IsSymm) (p : ℕ → σ → K)
    (hk : ∀ i : Fin h, dot G (p (i.val + 1)) (p (i.val + 1)) = 0)
    (U : Finset (Fin h)) :
    dot G (hardVectorSum p U) (hardVectorSum p U) = hardMass U (actualEdgeGram G p) := by
  classical
  let F : Fin h → Fin h → K := fun i j =>
    if i ∈ U ∧ j ∈ U then dot G (p (i.val + 1)) (p (j.val + 1)) else 0
  have hs : ∀ i j, F i j = F j i := by
    intro i j
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [F, hi, hj, dot_comm hG]
  have hz : ∀ i, F i i = 0 := by intro i; simp [F, hk i]
  have he : dot G (hardVectorSum p U) (hardVectorSum p U) =
      ∑ i : Fin h, ∑ j : Fin h, F i j := by
    rw [hardVectorSum_eq_ite, dot_finset_sum_left]
    simp_rw [dot_finset_sum_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
      simp [F, hi, hj, dot_zero_left, dot_zero_right]
  rw [he, symmetric_zero_diagonal_sum F hs hz]
  unfold hardMass
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hi : e.1.1 ∈ U <;> by_cases hj : e.1.2 ∈ U <;>
    simp [F, hardCoeff, hardPair, actualEdgeGram, hi, hj]

theorem actual_parent_mass (G : Matrix σ σ K) (hG : G.IsSymm) (p : ℕ → σ → K)
    (hk : ∀ i : Fin h, dot G (p (i.val + 1)) (p (i.val + 1)) = 0) :
    dot G (Pdisk h p) (Pdisk h p) = totalMass (actualEdgeGram G p : Edge h → K) := by
  rw [Pdisk_eq_neg_hardVectorSum, dot_neg_left, dot_neg_right, neg_neg,
    actual_hard_mass G hG p hk Finset.univ]
  simp [hardMass, totalMass, hardCoeff, hardPair]

theorem totalMass_partition (U : Finset (Fin h)) (x : Edge h → K) :
    totalMass x = hardMass U x + hardMass Uᶜ x + crossMass U x := by
  classical
  unfold totalMass hardMass crossMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hi : e.1.1 ∈ U <;> by_cases hj : e.1.2 ∈ U <;>
    simp [hardCoeff, hardPair, crossCoeff, crossPair, edgeCross, hi, hj]

theorem actual_cross_mass (G : Matrix σ σ K) (hG : G.IsSymm) (p : ℕ → σ → K)
    (hk : ∀ i : Fin h, dot G (p (i.val + 1)) (p (i.val + 1)) = 0)
    (U : Finset (Fin h)) :
    crossMass U (actualEdgeGram G p) =
      2 * dot G (hardVectorSum p U) (hardVectorSum p Uᶜ) := by
  have ht := totalMass_partition U (actualEdgeGram G p)
  rw [← actual_parent_mass G hG p hk, Pdisk_eq_neg_hardVectorSum,
    dot_neg_left, dot_neg_right, neg_neg, ← hardVectorSum_add_compl p U,
    dot_add_left, dot_add_right, dot_add_right,
    dot_comm hG (hardVectorSum p Uᶜ) (hardVectorSum p U),
    ← actual_hard_mass G hG p hk U, ← actual_hard_mass G hG p hk Uᶜ] at ht
  linear_combination -ht

omit [Fintype σ] in
/-- Two actual parents together leave precisely the complementary hard sum. -/
theorem hardVectorSum_add_parent (p : ℕ → σ → K) (U : Finset (Fin h)) :
    hardVectorSum p U + Pdisk h p = -hardVectorSum p Uᶜ := by
  rw [Pdisk_eq_neg_hardVectorSum, ← hardVectorSum_add_compl p U]
  abel

section HalfParent

variable [CharZero K]

theorem actual_half_mass (G : Matrix σ σ K) (hG : G.IsSymm) (p : ℕ → σ → K)
    (hk : ∀ i : Fin h, dot G (p (i.val + 1)) (p (i.val + 1)) = 0)
    (U : Finset (Fin h)) :
    dot G (hardVectorSum p U + (2 : K)⁻¹ • Pdisk h p)
      (hardVectorSum p U + (2 : K)⁻¹ • Pdisk h p) =
        halfMass U (actualEdgeGram G p) := by
  have hP : Pdisk h p = -(hardVectorSum p U + hardVectorSum p Uᶜ) := by
    rw [Pdisk_eq_neg_hardVectorSum, ← hardVectorSum_add_compl p U]
  have hs : dot G (hardVectorSum p Uᶜ) (hardVectorSum p U) =
      dot G (hardVectorSum p U) (hardVectorSum p Uᶜ) := dot_comm hG _ _
  unfold halfMass
  rw [← actual_parent_mass G hG p hk, actual_cross_mass G hG p hk U, hP]
  simp only [dot_add_left, dot_add_right, dot_neg_left, dot_neg_right,
    dot_smul_left, dot_smul_right, hs]
  field_simp
  ring

end HalfParent

end

end YMEYM.ActualFiniteGramMass20261003

