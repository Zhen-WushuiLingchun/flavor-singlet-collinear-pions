import YMEYM.CyclicColorEvaluation20261014
import YMEYM.QTDSWordDerivation121

/-! Actual polynomial Fourier derivations and their ordered matrix extension.
The constructor is mkDerivation; the Euler sum and coefficient eigenvalues
are consequences, never hypotheses or assigned definitions. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace YMEYM.CyclicPositionDerivation20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.QTDSLocalAlgebra119
open MvPolynomial Matrix
open scoped BigOperators Classical
noncomputable section
variable {K : Type*} [CommRing K] {n : ℕ}

def positionDeriv (s : Fin n → K) : Derivation K (Variables K n) (Variables K n) :=
  MvPolynomial.mkDerivation K (fun j => s j • X j)
def positionWeight (s : Fin n → K) (d : Fin n →₀ ℕ) : K :=
  ∑ j : Fin n, s j * (d j : K)

@[simp] theorem derivation_sum_apply {ι : Type*} [Fintype ι]
    (ds : ι → Derivation K (Variables K n) (Variables K n)) (f : Variables K n) :
    (∑ i, ds i) f = ∑ i, ds i f := by
  let ev : Derivation K (Variables K n) (Variables K n) →+ Variables K n :=
    { toFun := fun D => D f, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum ev ds Finset.univ

@[simp] theorem positionDeriv_X (s : Fin n → K) (j : Fin n) :
    positionDeriv s (X j) = s j • X j := by simp [positionDeriv]
@[simp] theorem positionDeriv_C (s : Fin n → K) (c : K) : positionDeriv s (C c) = 0 := by
  exact MvPolynomial.derivation_C _ _

theorem positionDeriv_eq_euler (s : Fin n → K) :
    positionDeriv s = ∑ j : Fin n, s j • ((X j : Variables K n) • pderiv j) := by
  apply MvPolynomial.derivation_ext
  intro i
  simp [Derivation.smul_apply,Pi.single_apply,smul_eq_mul]

theorem positionDeriv_monomial (s : Fin n → K) (d : Fin n →₀ ℕ) (c : K) :
    positionDeriv s (monomial d c) = positionWeight s d • monomial d c := by
  rw [positionDeriv_eq_euler]
  rw [derivation_sum_apply]
  simp only [Derivation.smul_apply]
  change (∑ j : Fin n, s j • (X j * pderiv j (monomial d c))) = _
  simp only [MvPolynomial.X_mul_pderiv_monomial]
  have ht : ∀ j : Fin n, s j • (d j • (monomial d c : Variables K n)) =
      (s j * (d j : K)) • monomial d c := by
    intro j
    rw [← Nat.cast_smul_eq_nsmul K (d j),smul_smul]
  simp only [ht]
  exact Finset.sum_smul.symm

theorem coefficient_positionDeriv (s : Fin n → K) (f : Variables K n) (d : Fin n →₀ ℕ) :
    (positionDeriv s f).coeff d = positionWeight s d * f.coeff d := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hf,hg,mul_add]
  | monomial e c =>
    rw [positionDeriv_monomial]
    simp only [MvPolynomial.coeff_smul,smul_eq_mul,MvPolynomial.coeff_monomial]
    by_cases h : e=d
    · simp [h]
    · simp [h]

theorem coefficient_all_positionDeriv (s : Fin n → K) (f : Variables K n) :
    (positionDeriv s f).coeff (allDegree n) =
      (∑ j : Fin n, s j) * f.coeff (allDegree n) := by
  rw [coefficient_positionDeriv]
  simp only [positionWeight,allDegree_apply,Nat.cast_one,mul_one]

theorem positionDeriv_commute (s r : Fin n → K) (f : Variables K n) :
    positionDeriv s (positionDeriv r f) = positionDeriv r (positionDeriv s f) := by
  apply MvPolynomial.ext
  intro d
  simp only [coefficient_positionDeriv]
  ring

theorem coefficient_all_positionDeriv_two (s r : Fin n → K) (f : Variables K n) :
    (positionDeriv s (positionDeriv r f)).coeff (allDegree n) =
      (∑ j : Fin n, s j) * (∑ j : Fin n, r j) * f.coeff (allDegree n) := by
  rw [coefficient_all_positionDeriv,coefficient_all_positionDeriv]
  ring

/-- Entrywise extension preserves the actual ordered matrix multiplication. -/
def matrixDeriv (s : Fin n → K) : NCDerivation (Matrix (Fin n) (Fin n) (Variables K n)) where
  toAdd :=
    { toFun := fun A i j => positionDeriv s (A i j)
      map_zero' := by apply Matrix.ext; intro i j; exact map_zero (positionDeriv s)
      map_add' := by intro A B; apply Matrix.ext; intro i j; exact map_add (positionDeriv s) _ _ }
  leibniz := by
    intro A B
    apply Matrix.ext
    intro i j
    change positionDeriv s (∑ k, A i k * B k j) =
      (∑ k, positionDeriv s (A i k) * B k j) + (∑ k, A i k * positionDeriv s (B k j))
    rw [map_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Derivation.leibniz]
    change A i k * positionDeriv s (B k j) + B k j * positionDeriv s (A i k) = _
    ring

@[simp] theorem matrixDeriv_entry (s : Fin n → K)
    (A : Matrix (Fin n) (Fin n) (Variables K n)) (i j : Fin n) :
    (matrixDeriv s).apply A i j = positionDeriv s (A i j) := rfl

theorem matrixDeriv_smul (s : Fin n → K) (c : K)
    (A : Matrix (Fin n) (Fin n) (Variables K n)) :
    (matrixDeriv s).apply (c • A) = c • (matrixDeriv s).apply A := by
  apply Matrix.ext
  intro i j
  simp only [matrixDeriv_entry,Matrix.smul_apply,Derivation.map_smul]

theorem matrixDeriv_single (s : Fin n → K) (i j : Fin n) (p : Variables K n) :
    (matrixDeriv s).apply (Matrix.single i j p) = Matrix.single i j (positionDeriv s p) := by
  apply Matrix.ext
  intro a b
  simp only [matrixDeriv_entry,Matrix.single_apply]
  split_ifs <;> simp

theorem matrixDeriv_trace (s : Fin n → K)
    (A : Matrix (Fin n) (Fin n) (Variables K n)) :
    Matrix.trace ((matrixDeriv s).apply A) = positionDeriv s (Matrix.trace A) := by
  simp only [Matrix.trace,diag,matrixDeriv_entry,map_sum]

theorem matrixDeriv_commute (s r : Fin n → K)
    (A : Matrix (Fin n) (Fin n) (Variables K n)) :
    (matrixDeriv s).apply ((matrixDeriv r).apply A) =
      (matrixDeriv r).apply ((matrixDeriv s).apply A) := by
  apply Matrix.ext
  intro i j
  simp only [matrixDeriv_entry]
  exact positionDeriv_commute s r _

theorem coefficient_trace_matrixDeriv (s : Fin n → K)
    (A : Matrix (Fin n) (Fin n) (Variables K n)) :
    (Matrix.trace ((matrixDeriv s).apply A)).coeff (allDegree n) =
      (∑ j : Fin n, s j) * (Matrix.trace A).coeff (allDegree n) := by
  rw [matrixDeriv_trace]
  exact coefficient_all_positionDeriv s _

theorem no_inner_if_trace_derivative_nonzero (s : Fin n → K)
    (A : Matrix (Fin n) (Fin n) (Variables K n))
    (h : (Matrix.trace ((matrixDeriv s).apply A)).coeff (allDegree n) ≠ 0) :
    ¬ ∃ H : Matrix (Fin n) (Fin n) (Variables K n),
      (matrixDeriv s).apply A = H*A-A*H := by
  rintro ⟨H,hH⟩
  apply h
  rw [hH,Matrix.trace_sub,Matrix.trace_mul_comm H A,sub_self]
  rfl

end
end YMEYM.CyclicPositionDerivation20261014
