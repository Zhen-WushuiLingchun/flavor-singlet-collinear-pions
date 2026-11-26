import YMEYM.JetFourierEvaluation20261014

/-! Actual025 second-jet Noether identity after finite Fourier evaluation.
The proper-degree Euler input is explicit and is weaker than stationarity.
No whole-hard propagator, target Ward assumption, or total-weight-zero input. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace YMEYM.JetFourierNoether20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.CyclicPositionDerivation20261014
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.JetFourierEvaluation20261014
open MvPolynomial
open scoped BigOperators Classical
noncomputable section
variable {K : Type*} [CommRing K] {A ι : Type*} [Fintype A] [Fintype ι] {n : ℕ}

def raisedFieldDerivative (q : ι → Fin n → K) (f : A → Variables K n)
    (g : ι → ι → K) (a : A) (nu : ι) : Variables K n :=
  ∑ sigma : ι, g nu sigma • positionDeriv (q sigma) (f a)

theorem evaluateJet_raisedV (q : ι → Fin n → K) (f : A → Variables K n)
    (g : ι → ι → K) (a : A) (nu : ι) :
    evaluateJet q f (raisedV g a nu) = raisedFieldDerivative q f g a nu := by
  simp only [raisedV, raisedFieldDerivative, map_sum, MvPolynomial.C_mul',
    map_smul, evaluateJet_v]

def fourierStress (q : ι → Fin n → K) (f : A → Variables K n)
    (half : K) (L : Low (R := K) (A := A) (ι := ι))
    (g : ι → ι → K) (mu nu : ι) : Variables K n :=
  evaluateJet q f (stress half L g mu nu)

def fourierEuler (q : ι → Fin n → K) (f : A → Variables K n)
    (half : K) (L : Low (R := K) (A := A) (ι := ι))
    (a : A) : Variables K n := evaluateJet q f (euler half L a)

theorem actual_fourier_noether (q : ι → Fin n → K) (f : A → Variables K n)
    (half : K) (hhalf : 2 * half = 1)
    (L : Low (R := K) (A := A) (ι := ι)) (g : ι → ι → K) (nu : ι) :
    (∑ mu : ι, positionDeriv (q mu) (fourierStress q f half L g mu nu)) =
      -∑ a : A, fourierEuler q f half L a * raisedFieldDerivative q f g a nu := by
  have h := congrArg (evaluateJet q f) (actual_second_jet_noether half hhalf L g nu)
  simpa only [map_sum, map_neg, map_mul, evaluateJet_total, evaluateJet_raisedV,
    fourierStress, fourierEuler] using h

theorem actual_fourier_noether_coefficient (q : ι → Fin n → K)
    (f : A → Variables K n) (half : K) (hhalf : 2 * half = 1)
    (L : Low (R := K) (A := A) (ι := ι)) (g : ι → ι → K) (nu : ι) :
    (∑ mu : ι, (∑ j : Fin n, q mu j) *
      (fourierStress q f half L g mu nu).coeff (allDegree n)) =
      -(∑ a : A, fourierEuler q f half L a *
        raisedFieldDerivative q f g a nu).coeff (allDegree n) := by
  have h := congrArg (fun p : Variables K n => p.coeff (allDegree n))
    (actual_fourier_noether q f half hhalf L g nu)
  simpa only [MvPolynomial.coeff_sum, coefficient_all_positionDeriv,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] using h

def positionDegree (d : Fin n →₀ ℕ) : ℕ := ∑ j : Fin n, d j

theorem positionDegree_add (d e : Fin n →₀ ℕ) :
    positionDegree (d + e) = positionDegree d + positionDegree e := by
  simp only [positionDegree, Finsupp.add_apply, Finset.sum_add_distrib]

theorem positionDegree_eq_zero (d : Fin n →₀ ℕ) :
    positionDegree d = 0 ↔ d = 0 := by
  constructor
  · intro hd
    apply Finsupp.ext
    intro j
    have hj : d j ≤ positionDegree d :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ j)
    simp only [Finsupp.zero_apply]
    omega
  · intro hd
    simp [positionDegree, hd]

theorem positionDegree_all : positionDegree (allDegree n) = n := by
  simp [positionDegree, allDegree_apply]

theorem coefficient_product_of_proper_degree (E G : Variables K n)
    (hE : ∀ d : Fin n →₀ ℕ, positionDegree d < n → E.coeff d = 0)
    (hG : G.coeff 0 = 0) : (E * G).coeff (allDegree n) = 0 := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hs : x.1 + x.2 = allDegree n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases hz : x.2 = 0
  · simp [hz, hG]
  · have hp : 0 < positionDegree x.2 := by
      have hne : positionDegree x.2 ≠ 0 := fun h => hz ((positionDegree_eq_zero _).mp h)
      exact Nat.pos_of_ne_zero hne
    have hsum : positionDegree x.1 + positionDegree x.2 = n := by
      rw [← positionDegree_add, hs, positionDegree_all]
    have hlt : positionDegree x.1 < n := by omega
    rw [hE x.1 hlt, zero_mul]

theorem coefficient_positionDeriv_zero (s : Fin n → K) (f : Variables K n) :
    (positionDeriv s f).coeff 0 = 0 := by
  rw [coefficient_positionDeriv]
  simp [positionWeight]

theorem coefficient_raisedFieldDerivative_zero (q : ι → Fin n → K)
    (f : A → Variables K n) (g : ι → ι → K) (a : A) (nu : ι) :
    (raisedFieldDerivative q f g a nu).coeff 0 = 0 := by
  simp only [raisedFieldDerivative, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    coefficient_positionDeriv_zero, smul_zero, Finset.sum_const_zero]

/-- The stated input concerns actual evaluated025 Euler expressions,
not arbitrary substitute E's and not the target Ward coefficient. -/
theorem actual_fourier_ward_of_proper_euler (q : ι → Fin n → K)
    (f : A → Variables K n) (half : K) (hhalf : 2 * half = 1)
    (L : Low (R := K) (A := A) (ι := ι)) (g : ι → ι → K) (nu : ι)
    (hE : ∀ a : A, ∀ d : Fin n →₀ ℕ, positionDegree d < n →
      (fourierEuler q f half L a).coeff d = 0) :
    (∑ mu : ι, (∑ j : Fin n, q mu j) *
      (fourierStress q f half L g mu nu).coeff (allDegree n)) = 0 := by
  rw [actual_fourier_noether_coefficient q f half hhalf L g nu,
    MvPolynomial.coeff_sum]
  have hh : ∀ a : A, (fourierEuler q f half L a *
      raisedFieldDerivative q f g a nu).coeff (allDegree n) = 0 := by
    intro a
    exact coefficient_product_of_proper_degree _ _ (hE a)
      (coefficient_raisedFieldDerivative_zero q f g a nu)
  simp only [hh, Finset.sum_const_zero, neg_zero]

end
end YMEYM.JetFourierNoether20261014
