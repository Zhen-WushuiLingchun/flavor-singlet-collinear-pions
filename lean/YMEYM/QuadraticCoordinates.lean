import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
import YMEYM.QuadricCut
import Mathlib.Tactic

/-!
# Polynomial pullback of actual linear coordinates

The substitution is explicitly built from the matrix columns of the linear
map. Composition, inverse and polynomial evaluation are then proved. This
will transport the known canonical quadric ideal along a genuine coordinate
change, rather than assume that its polynomial-ring equivalence exists.
-/

namespace YMEYM.LinearPolynomialChange

noncomputable section

open MvPolynomial

variable {K : Type*} [Field K]
variable {σ τ υ : Type*} [Fintype σ] [DecidableEq σ]
variable [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]

omit [Fintype τ] [DecidableEq τ] in
theorem coordinate_expansion (f : (σ → K) →ₗ[K] (τ → K)) (x : σ → K) (i : τ) :
    f x i = ∑ j : σ, x j * f (Pi.single j 1) i := by
  have hx : (∑ j : σ, x j • Pi.single j (1:K)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hx]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Contravariant polynomial substitution induced by a linear map. -/
def pullback (f : (σ → K) →ₗ[K] (τ → K)) : MvPolynomial τ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun i => ∑ j : σ, C (f (Pi.single j 1) i) * X j)

omit [Fintype τ] [DecidableEq τ] in
theorem aeval_pullback (f : (σ → K) →ₗ[K] (τ → K)) (x : σ → K)
    (P : MvPolynomial τ K) : aeval x (pullback f P) = aeval (f x) P := by
  have h : (aeval x).comp (pullback f) = aeval (f x) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply, pullback, aeval_X, map_sum, map_mul, aeval_C]
    rw [coordinate_expansion f x i]
    apply Finset.sum_congr rfl
    intro j hj
    simp [mul_comm]
  exact congrArg (fun h : MvPolynomial τ K →ₐ[K] K => h P) h

theorem pullback_id : pullback (LinearMap.id : (σ → K) →ₗ[K] (σ → K)) = AlgHom.id K _ := by
  apply algHom_ext
  intro i
  simp [pullback, Pi.single_apply]

variable [Infinite K]

omit [Fintype υ] [DecidableEq υ] in
/-- Evaluation on the infinite ground field proves equality of the explicit
substitution polynomials, not only a pointwise identity on sampled points. -/
theorem pullback_comp (f : (σ → K) →ₗ[K] (τ → K)) (g : (τ → K) →ₗ[K] (υ → K)) :
    pullback (g.comp f) = (pullback f).comp (pullback g) := by
  apply algHom_ext
  intro i
  apply MvPolynomial.funext
  intro x
  change aeval x (pullback (g.comp f) (X i)) = aeval x (pullback f (pullback g (X i)))
  rw [aeval_pullback, aeval_pullback, aeval_pullback]
  rfl

/-- An invertible linear change gives an explicit polynomial algebra equivalence. -/
def coordinateEquiv (e : (σ → K) ≃ₗ[K] (τ → K)) :
    MvPolynomial τ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (pullback e.toLinearMap) (pullback e.symm.toLinearMap)
    (by rw [← pullback_comp, LinearEquiv.symm_comp, pullback_id])
    (by rw [← pullback_comp, LinearEquiv.comp_symm, pullback_id])

theorem coordinateEquiv_aeval (e : (σ → K) ≃ₗ[K] (τ → K)) (x : σ → K)
    (P : MvPolynomial τ K) : aeval x (coordinateEquiv e P) = aeval (e x) P :=
  aeval_pullback e.toLinearMap x P

end

end YMEYM.LinearPolynomialChange

namespace YMEYM.QuadraticCoordinates

noncomputable section

open MvPolynomial LinearPolynomialChange

variable {K : Type*} [Field K] [CharZero K]
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The polynomial with the coefficients of a bilinear form in the actual
coordinate basis. -/
def bilinearPolynomial (B : LinearMap.BilinForm K (σ → K)) : MvPolynomial σ K :=
  ∑ i : σ, ∑ j : σ, C (B (Pi.single i 1) (Pi.single j 1)) * X i * X j

omit [CharZero K] in
theorem aeval_bilinearPolynomial (B : LinearMap.BilinForm K (σ → K)) (x : σ → K) :
    aeval x (bilinearPolynomial B) = B x x := by
  have hx : (∑ j : σ, x j • Pi.single j (1:K)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [bilinearPolynomial, map_sum, map_mul, aeval_C, aeval_X,
    Algebra.algebraMap_self_apply]
  conv_rhs => rw [← hx]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The polynomial ring coordinate representative of a quadratic form. -/
def formPolynomial [Invertible (2:K)] (Q : QuadraticForm K (σ → K)) : MvPolynomial σ K :=
  bilinearPolynomial (QuadraticMap.associated Q)

omit [CharZero K] in
theorem aeval_formPolynomial [Invertible (2:K)] (Q : QuadraticForm K (σ → K)) (x : σ → K) :
    aeval x (formPolynomial Q) = Q x := by
  rw [formPolynomial, aeval_bilinearPolynomial, QuadraticMap.associated_eq_self_apply]

/-- A polynomial representative of the normalized nondegenerate form. -/
def sumSquares (σ : Type*) [Fintype σ] (c : K) : MvPolynomial σ K :=
  (∑ i : σ, X i^2) + C c

omit [CharZero K] [DecidableEq σ] in
theorem aeval_sumSquares (c : K) (x : σ → K) :
    aeval x (sumSquares σ c) = (∑ i : σ, x i^2) + c := by
  simp [sumSquares]

omit [CharZero K] in
theorem diagonal_eq_sumSquares {ι : Type*} [Fintype ι] (c : K) :
    QuadricCut.diagonalQuadric (ι := ι) (κ := Empty) c =
      sumSquares (QuadricCut.Var ι Empty) c := by
  rw [QuadricCut.diagonalQuadric_eq]
  simp only [sumSquares, QuadricCut.Var, Fintype.sum_option, Fintype.sum_sum_type,
    Fintype.sum_empty, add_zero]
  simp only [QuadricCut.xVar, QuadricCut.yVar, QuadricCut.zVar]
  ring

omit [CharZero K] [DecidableEq σ] in
theorem rename_sumSquares {τ : Type*} [Fintype τ] (e : σ ≃ τ) (c : K) :
    renameEquiv K e (sumSquares σ c) = sumSquares τ c := by
  change rename e ((∑ i : σ, (X i : MvPolynomial σ K)^2)+C c) = _
  simp only [map_add, map_sum, map_pow, rename_X, rename_C, sumSquares]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

variable [IsAlgClosed K]

omit [DecidableEq σ] in
/-- Every sum-of-squares affine quadric in dimension at least three is prime.
The coordinate enumeration is constructed from the dimension inequality. -/
theorem prime_sumSquares (h3 : 3≤Fintype.card σ) (c : K) : Prime (sumSquares σ c) := by
  classical
  let d := Fintype.card σ
  let : Nonempty (Fin (d-2)) := ⟨⟨0,by dsimp [d]; omega⟩⟩
  let e : QuadricCut.Var (Fin (d-2)) Empty ≃ σ := Fintype.equivOfCardEq (by
    simp only [QuadricCut.Var, Fintype.card_option, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_empty]
    dsimp [d]
    omega)
  obtain ⟨im,him⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) two_pos
  have h := QuadricCut.prime_diagonalQuadric (ι := Fin (d-2)) (κ := Empty)
    (by rw [← pow_two]; exact him) (by norm_num) c
  rw [diagonal_eq_sumSquares] at h
  rw [← rename_sumSquares e c]
  exact (MulEquiv.prime_iff (renameEquiv K e)).mpr h

omit [CharZero K] in
/-- The actual isometry from Mathlib induces the polynomial substitution
carrying the normalized quadric to the given quadratic polynomial. -/
theorem formPolynomial_as_coordinate_image [Invertible (2:K)]
    {τ : Type*} [Fintype τ] [DecidableEq τ]
    (Q : QuadraticForm K (σ → K))
    (e : Q.IsometryEquiv (QuadraticMap.weightedSumSquares K (1 : τ → K))) (c : K) :
    coordinateEquiv e.toLinearEquiv (sumSquares τ c) = formPolynomial Q + C c := by
  apply MvPolynomial.funext
  intro x
  change aeval x (coordinateEquiv e.toLinearEquiv (sumSquares τ c)) =
    aeval x (formPolynomial Q+C c)
  rw [coordinateEquiv_aeval, aeval_sumSquares, map_add, aeval_formPolynomial, aeval_C]
  have he := e.map_app' x
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.one_apply, one_smul] at he
  change (∑ i : τ, e.toLinearEquiv x i * e.toLinearEquiv x i) = Q x at he
  simpa only [pow_two, Algebra.algebraMap_self_apply] using congrArg (fun y : K => y+c) he

/-- Primeness for an arbitrary nondegenerate quadratic form plus any constant.
The coordinate equivalence is obtained from the form, not assumed as input. -/
theorem prime_formPolynomial_add_constant [Invertible (2:K)]
    (Q : QuadraticForm K (σ → K))
    (hQ : (QuadraticMap.associated Q).SeparatingLeft) (h3 : 3≤Fintype.card σ) (c : K) :
    Prime (formPolynomial Q+C c) := by
  obtain ⟨e⟩ := Q.equivalent_weightedSumSquares_of_isAlgClosed hQ
  have hd : 3≤Fintype.card (Fin (Module.finrank K (σ → K))) := by
    simpa using h3
  rw [← formPolynomial_as_coordinate_image Q e c]
  exact (MulEquiv.prime_iff (coordinateEquiv e.toLinearEquiv)).mpr (prime_sumSquares hd c)

theorem span_formPolynomial_add_constant_isPrime [Invertible (2:K)]
    (Q : QuadraticForm K (σ → K))
    (hQ : (QuadraticMap.associated Q).SeparatingLeft) (h3 : 3≤Fintype.card σ) (c : K) :
    (Ideal.span ({formPolynomial Q+C c} : Set (MvPolynomial σ K))).IsPrime :=
  (Ideal.span_singleton_prime (prime_formPolynomial_add_constant Q hQ h3 c).ne_zero).mpr
    (prime_formPolynomial_add_constant Q hQ h3 c)

end

end YMEYM.QuadraticCoordinates
