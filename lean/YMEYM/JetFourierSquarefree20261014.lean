import YMEYM.JetFourierNoether20261014

/-! Proper-divisor coefficient inputs, retaining literal025 Euler and stress.
Repeated positions outside the target need not satisfy equations of motion.
The general coefficient lemma is stronger than squarefree specialization. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace YMEYM.JetFourierSquarefree20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.CyclicPositionDerivation20261014
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.JetFourierNoether20261014
open MvPolynomial
open scoped BigOperators Classical
noncomputable section
variable {K : Type*} [CommRing K] {A ι : Type*} [Fintype A] [Fintype ι] {n : ℕ}

theorem left_le_target_of_antidiagonal (d e m : Fin n →₀ ℕ) (h : d + e = m) :
    d ≤ m := by
  intro j
  rw [← h, Finsupp.add_apply]
  exact Nat.le_add_right _ _

theorem coefficient_product_of_proper_divisors (E G : Variables K n)
    (m : Fin n →₀ ℕ)
    (hE : ∀ d : Fin n →₀ ℕ, d ≤ m → d ≠ m → E.coeff d = 0)
    (hG : G.coeff 0 = 0) : (E * G).coeff m = 0 := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hs : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases hz : x.2 = 0
  · simp [hz, hG]
  · have hne : x.1 ≠ m := by
      intro hm
      apply hz
      have hc : m + x.2 = m + 0 := by simpa only [hm, add_zero] using hs
      exact add_left_cancel hc
    rw [hE x.1 (left_le_target_of_antidiagonal _ _ _ hs) hne, zero_mul]

theorem coefficient_product_of_proper_degree_below_target (E G : Variables K n)
    (m : Fin n →₀ ℕ)
    (hE : ∀ d : Fin n →₀ ℕ, d ≤ m → positionDegree d < positionDegree m →
      E.coeff d = 0)
    (hG : G.coeff 0 = 0) : (E * G).coeff m = 0 := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hs : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases hz : x.2 = 0
  · simp [hz, hG]
  · have hp : 0 < positionDegree x.2 := by
      exact Nat.pos_of_ne_zero (fun h => hz ((positionDegree_eq_zero _).mp h))
    have hsum : positionDegree x.1 + positionDegree x.2 = positionDegree m := by
      rw [← positionDegree_add, hs]
    have hlt : positionDegree x.1 < positionDegree m := by omega
    rw [hE x.1 (left_le_target_of_antidiagonal _ _ _ hs) hlt, zero_mul]

theorem actual_fourier_noether_coefficient_at (q : ι → Fin n → K)
    (f : A → Variables K n) (half : K) (hhalf : 2 * half = 1)
    (L : Low (R := K) (A := A) (ι := ι)) (g : ι → ι → K) (nu : ι)
    (m : Fin n →₀ ℕ) :
    (∑ mu : ι, positionWeight (q mu) m *
      (fourierStress q f half L g mu nu).coeff m) =
      -(∑ a : A, fourierEuler q f half L a *
        raisedFieldDerivative q f g a nu).coeff m := by
  have h := congrArg (fun p : Variables K n => p.coeff m)
    (actual_fourier_noether q f half hhalf L g nu)
  simpa only [MvPolynomial.coeff_sum, coefficient_positionDeriv,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] using h

theorem actual_fourier_ward_at_of_proper_divisor_euler (q : ι → Fin n → K)
    (f : A → Variables K n) (half : K) (hhalf : 2 * half = 1)
    (L : Low (R := K) (A := A) (ι := ι)) (g : ι → ι → K) (nu : ι)
    (m : Fin n →₀ ℕ)
    (hE : ∀ a : A, ∀ d : Fin n →₀ ℕ, d ≤ m → d ≠ m →
      (fourierEuler q f half L a).coeff d = 0) :
    (∑ mu : ι, positionWeight (q mu) m *
      (fourierStress q f half L g mu nu).coeff m) = 0 := by
  rw [actual_fourier_noether_coefficient_at q f half hhalf L g nu m,
    MvPolynomial.coeff_sum]
  have hh : ∀ a : A, (fourierEuler q f half L a *
      raisedFieldDerivative q f g a nu).coeff m = 0 := by
    intro a
    exact coefficient_product_of_proper_divisors _ _ m (hE a)
      (coefficient_raisedFieldDerivative_zero q f g a nu)
  simp only [hh, Finset.sum_const_zero, neg_zero]

theorem actual_fourier_ward_at_of_proper_degree_euler (q : ι → Fin n → K)
    (f : A → Variables K n) (half : K) (hhalf : 2 * half = 1)
    (L : Low (R := K) (A := A) (ι := ι)) (g : ι → ι → K) (nu : ι)
    (m : Fin n →₀ ℕ)
    (hE : ∀ a : A, ∀ d : Fin n →₀ ℕ, d ≤ m →
      positionDegree d < positionDegree m → (fourierEuler q f half L a).coeff d = 0) :
    (∑ mu : ι, positionWeight (q mu) m *
      (fourierStress q f half L g mu nu).coeff m) = 0 := by
  rw [actual_fourier_noether_coefficient_at q f half hhalf L g nu m,
    MvPolynomial.coeff_sum]
  have hh : ∀ a : A, (fourierEuler q f half L a *
      raisedFieldDerivative q f g a nu).coeff m = 0 := by
    intro a
    exact coefficient_product_of_proper_degree_below_target _ _ m (hE a)
      (coefficient_raisedFieldDerivative_zero q f g a nu)
  simp only [hh, Finset.sum_const_zero, neg_zero]

/-- At the physical squarefree target only its proper positional divisors
need satisfy the actual evaluated Euler equations. The whole target is free. -/
theorem actual_fourier_ward_of_squarefree_proper_euler (q : ι → Fin n → K)
    (f : A → Variables K n) (half : K) (hhalf : 2 * half = 1)
    (L : Low (R := K) (A := A) (ι := ι)) (g : ι → ι → K) (nu : ι)
    (hE : ∀ a : A, ∀ d : Fin n →₀ ℕ, d ≤ allDegree n → d ≠ allDegree n →
      (fourierEuler q f half L a).coeff d = 0) :
    (∑ mu : ι, (∑ j : Fin n, q mu j) *
      (fourierStress q f half L g mu nu).coeff (allDegree n)) = 0 := by
  have h := actual_fourier_ward_at_of_proper_divisor_euler q f half hhalf L g nu
    (allDegree n) hE
  simpa only [positionWeight, allDegree_apply, Nat.cast_one, mul_one] using h

theorem actual_fourier_ward_of_squarefree_proper_degree_euler (q : ι → Fin n → K)
    (f : A → Variables K n) (half : K) (hhalf : 2 * half = 1)
    (L : Low (R := K) (A := A) (ι := ι)) (g : ι → ι → K) (nu : ι)
    (hE : ∀ a : A, ∀ d : Fin n →₀ ℕ, d ≤ allDegree n → positionDegree d < n →
      (fourierEuler q f half L a).coeff d = 0) :
    (∑ mu : ι, (∑ j : Fin n, q mu j) *
      (fourierStress q f half L g mu nu).coeff (allDegree n)) = 0 := by
  have he : ∀ a : A, ∀ d : Fin n →₀ ℕ, d ≤ allDegree n →
      positionDegree d < positionDegree (allDegree n) →
      (fourierEuler q f half L a).coeff d = 0 := by
    simpa only [positionDegree_all] using hE
  have h := actual_fourier_ward_at_of_proper_degree_euler q f half hhalf L g nu
    (allDegree n) he
  simpa only [positionWeight, allDegree_apply, Nat.cast_one, mul_one] using h

end
end YMEYM.JetFourierSquarefree20261014
