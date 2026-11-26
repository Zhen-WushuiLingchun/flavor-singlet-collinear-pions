import YMEYM.CayleyGramDeformation

/-! A null-total-preserving Gram perturbation on distinct external positions.
The two distinguished positions modify one off-diagonal pair. Every proper
subset with at least two positions still has a nonzero deformation coefficient.
This is a kinematic lemma, not a disk sewing assumption. -/
namespace YMEYM.ConservingGramPerturbation
noncomputable section

variable {K α : Type*} [Field K] [CharZero K] [Fintype α] [DecidableEq α]

def coefficient (u v i j : α) : K :=
  (if i = j then 0 else 1) -
  ((Fintype.card α : K) * ((Fintype.card α : K) - 1) / 2) *
    ((if i = u then 1 else 0) * (if j = v then 1 else 0) +
     (if i = v then 1 else 0) * (if j = u then 1 else 0))

theorem coefficient_symmetric (u v i j : α) :
    coefficient (K := K) u v i j = coefficient u v j i := by
  unfold coefficient
  have he : (if i = j then (0 : K) else 1) = (if j = i then 0 else 1) := by
    simp only [eq_comm]
  rw [he]
  ring

theorem coefficient_diagonal (u v : α) (huv : u ≠ v) (i : α) :
    coefficient (K := K) u v i i = 0 := by
  unfold coefficient
  by_cases hi : i = u
  · subst i; simp [huv]
  · simp [hi]

def subsetCoefficient (u v : α) (s : Finset α) : K :=
  ∑ i ∈ s, ∑ j ∈ s, coefficient u v i j

theorem offdiag_sum (s : Finset α) (i : α) (hi : i ∈ s) :
    (∑ j ∈ s, (if i = j then (0 : K) else 1)) = (s.card : K) - 1 := by
  have hf : ∀ j : α, (if i = j then (0 : K) else 1) =
      1 - if j = i then 1 else 0 := by intro j; by_cases h : i = j <;> simp [h, eq_comm]
  simp_rw [hf]
  simp [Finset.sum_sub_distrib, hi]

theorem subsetCoefficient_eq (u v : α) (s : Finset α) :
    subsetCoefficient (K := K) u v s =
      (s.card : K) * ((s.card : K) - 1) -
        if u ∈ s ∧ v ∈ s then (Fintype.card α : K) * ((Fintype.card α : K) - 1) else 0 := by
  classical
  unfold subsetCoefficient coefficient
  simp only [Finset.sum_sub_distrib]
  have hmain : (∑ i ∈ s, ∑ j ∈ s, (if i = j then (0 : K) else 1)) =
      (s.card : K) * ((s.card : K) - 1) := by
    calc
      _ = ∑ _i ∈ s, ((s.card : K) - 1) := Finset.sum_congr rfl fun i hi => offdiag_sum s i hi
      _ = _ := by simp [nsmul_eq_mul]; ring
  rw [hmain]
  simp only [mul_add, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases hu : u ∈ s <;> by_cases hv : v ∈ s <;>
    simp [hu, hv, ← Finset.sum_mul, ← Finset.mul_sum] <;> ring

theorem subsetCoefficient_univ (u v : α) :
    subsetCoefficient (K := K) u v Finset.univ = 0 := by
  rw [subsetCoefficient_eq]
  simp

theorem subsetCoefficient_ne_zero (u v : α) (s : Finset α)
    (h2 : 2 ≤ s.card) (hproper : s.card < Fintype.card α) :
    subsetCoefficient (K := K) u v s ≠ 0 := by
  rw [subsetCoefficient_eq]
  have hm : (s.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (s.card : K) - 1 ≠ 0 := by
    intro h
    have he : (s.card : K) = (1 : ℕ) := by simpa using sub_eq_zero.mp h
    have := Nat.cast_injective he
    omega
  split_ifs with h
  · have hnat : s.card * (s.card - 1) < Fintype.card α * (Fintype.card α - 1) := by
      have : s.card - 1 < Fintype.card α - 1 := by omega
      nlinarith
    have hs : (s.card : K) - 1 = ((s.card - 1 : ℕ) : K) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hn : (Fintype.card α : K) - 1 = ((Fintype.card α - 1 : ℕ) : K) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hs, hn, ← Nat.cast_mul, ← Nat.cast_mul, sub_ne_zero]
    exact fun he => (Nat.ne_of_lt hnat) (Nat.cast_injective he)
  · simpa using mul_ne_zero hm hm1

end
end YMEYM.ConservingGramPerturbation
