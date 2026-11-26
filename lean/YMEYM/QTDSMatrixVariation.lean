import YMEYM.QTDSBlockTrace119
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
The literal QTDS trace density, arbitrary finite matrices and arbitrary tangent
directions. First variation means the coefficient of the central polynomial
parameter; the derivative jets vary linearly. The complete trace-divergence
boundary is retained. No stationarity, nondegeneracy of an abstract trace, or
upper-triangular restriction is assumed. Derivations are exactly 119's API.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace YMEYM.QTDSMatrixVariation
open YMEYM.QTDSLocalAlgebra119
noncomputable section
variable {R : Type*} [CommRing R] {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q]
local notation "M" => Matrix n n R

def contract (g : Matrix q q R) (f : q → q → R) : R := ∑ μ, ∑ ν, g μ ν * f μ ν

theorem contract_congr (g : Matrix q q R) {f h : q → q → R}
    (e : ∀ μ ν, f μ ν = h μ ν) : contract g f = contract g h := by
  simp only [contract, e]

theorem contract_add (g : Matrix q q R) (f h : q → q → R) :
    contract g (fun μ ν => f μ ν + h μ ν) = contract g f + contract g h := by
  simp only [contract, mul_add, Finset.sum_add_distrib]

theorem contract_swap (g : Matrix q q R) (hg : g.IsSymm) (f : q → q → R) :
    contract g (fun μ ν => f ν μ) = contract g f := by
  unfold contract
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  rw [show g ν μ = g μ ν from congrFun (congrFun hg μ) ν]

theorem trace_four_rotate (A B C E : M) :
    Matrix.trace (A * B * C * E) = Matrix.trace (B * C * E * A) := by
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm A (B * C * E)

theorem trace_four_half (A B C E : M) :
    Matrix.trace (A * B * C * E) = Matrix.trace (C * E * A * B) := by
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (A * B) (C * E)

/-- The central parameter varies a matrix and its fixed derivative jet. -/
def affine (A U : M) : Polynomial M := Polynomial.C A + Polynomial.X * Polynomial.C U

theorem affine_coeff_zero (A U : M) : (affine A U).coeff 0 = A := by simp [affine]
theorem affine_coeff_one (A U : M) : (affine A U).coeff 1 = U := by simp [affine]

/-- Coefficient expansion of the literal two- and four-field matrix density. -/
theorem pair_coeff_one (A B C U V W : M) :
    (affine A U * affine C W + affine A U * affine B V * affine A U * affine B V).coeff 1 =
      U * C + A * W + U * B * A * B + A * V * A * B +
        A * B * U * B + A * B * A * V := by
  simp only [Polynomial.coeff_add, Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero,
    affine_coeff_zero, affine_coeff_one]
  noncomm_ring

/-- The frozen paper's literal local matrix density. -/
def density (g : Matrix q q R) (D : q → NCDerivation M) (X B : M) : R :=
  contract g fun μ ν => Matrix.trace
    ((D μ).apply X * (D ν).apply B + (D μ).apply X * B * (D ν).apply X * B)

/-- First variation is defined by coefficient extraction, before any trace identities. -/
def firstVariation (g : Matrix q q R) (D : q → NCDerivation M) (X B U V : M) : R :=
  contract g fun μ ν => Matrix.trace
    ((affine ((D μ).apply X) ((D μ).apply U) * affine ((D ν).apply B) ((D ν).apply V) +
      affine ((D μ).apply X) ((D μ).apply U) * affine B V *
        affine ((D ν).apply X) ((D ν).apply U) * affine B V).coeff 1)

/-- The literal matrix-density polynomial before taking its trace or a coefficient. -/
def densityPolynomial (g : Matrix q q R) (D : q → NCDerivation M) (X B U V : M) : Polynomial M :=
  ∑ μ, ∑ ν, g μ ν •
    (affine ((D μ).apply X) ((D μ).apply U) * affine ((D ν).apply B) ((D ν).apply V) +
      affine ((D μ).apply X) ((D μ).apply U) * affine B V *
        affine ((D ν).apply X) ((D ν).apply U) * affine B V)

theorem densityPolynomial_coeff_zero (g : Matrix q q R) (D : q → NCDerivation M)
    (X B U V : M) : Matrix.trace ((densityPolynomial g D X B U V).coeff 0) = density g D X B := by
  simp only [densityPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
    Polynomial.coeff_add, Polynomial.mul_coeff_zero, affine_coeff_zero,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, density, contract]

theorem densityPolynomial_coeff_one (g : Matrix q q R) (D : q → NCDerivation M)
    (X B U V : M) : Matrix.trace ((densityPolynomial g D X B U V).coeff 1) =
      firstVariation g D X B U V := by
  simp only [densityPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, firstVariation, contract]

/-- The arbitrary-pair coefficient formula; both derivative slots are kept distinct. -/
theorem variation_expansion (g : Matrix q q R) (D : q → NCDerivation M) (X B U V : M) :
    firstVariation g D X B U V = contract g (fun μ ν => Matrix.trace
      ((D μ).apply U * (D ν).apply B + (D μ).apply X * (D ν).apply V +
       (D μ).apply U * B * (D ν).apply X * B + (D μ).apply X * V * (D ν).apply X * B +
       (D μ).apply X * B * (D ν).apply U * B + (D μ).apply X * B * (D ν).apply X * V)) := by
  unfold firstVariation
  apply contract_congr
  intro μ ν
  simp only [Polynomial.coeff_add, Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero,
    affine_coeff_zero, affine_coeff_one]
  congr 1
  noncomm_ring

def eulerXPair (D : q → NCDerivation M) (X B : M) (μ ν : q) : M :=
  -((D μ).apply ((D ν).apply B)) -
    (D μ).apply (B * (D ν).apply X * B) - (D μ).apply (B * (D ν).apply X * B)

def eulerBPair (D : q → NCDerivation M) (X B : M) (μ ν : q) : M :=
  -((D μ).apply ((D ν).apply X)) +
    (D μ).apply X * B * (D ν).apply X + (D μ).apply X * B * (D ν).apply X

def eulerX (g : Matrix q q R) (D : q → NCDerivation M) (X B : M) : M :=
  ∑ μ, ∑ ν, g μ ν • eulerXPair D X B μ ν

def eulerB (g : Matrix q q R) (D : q → NCDerivation M) (X B : M) : M :=
  ∑ μ, ∑ ν, g μ ν • eulerBPair D X B μ ν

def boundaryPair (D : q → NCDerivation M) (X B U V : M) (ν : q) : M :=
  U * ((D ν).apply B + B * (D ν).apply X * B + B * (D ν).apply X * B) +
    V * (D ν).apply X

/-- Complete total-derivative term. For entrywise coefficient derivations this
is the scalar divergence of the trace current; no vanished boundary is assumed. -/
def boundary (g : Matrix q q R) (D : q → NCDerivation M) (X B U V : M) : R :=
  contract g fun μ ν => Matrix.trace ((D μ).apply (boundaryPair D X B U V ν))

theorem pair_integration_by_parts (D : q → NCDerivation M) (X B U V : M) (μ ν : q) :
    Matrix.trace
      ((D μ).apply U * (D ν).apply B + (D μ).apply V * (D ν).apply X +
        (D μ).apply U * B * (D ν).apply X * B + (D μ).apply U * B * (D ν).apply X * B +
        V * (D μ).apply X * B * (D ν).apply X + V * (D μ).apply X * B * (D ν).apply X) =
      Matrix.trace (U * eulerXPair D X B μ ν + V * eulerBPair D X B μ ν) +
        Matrix.trace ((D μ).apply (boundaryPair D X B U V ν)) := by
  unfold boundaryPair eulerXPair eulerBPair
  rw [← Matrix.trace_add]
  congr 1
  simp only [NCDerivation.map_add, NCDerivation.map_mul]
  noncomm_ring

/-- Symmetry and cyclicity combine exactly the two X and two B variations. -/
theorem variation_symmetric (g : Matrix q q R) (hg : g.IsSymm)
    (D : q → NCDerivation M) (X B U V : M) :
    firstVariation g D X B U V = contract g (fun μ ν => Matrix.trace
      ((D μ).apply U * (D ν).apply B + (D μ).apply V * (D ν).apply X +
        (D μ).apply U * B * (D ν).apply X * B + (D μ).apply U * B * (D ν).apply X * B +
        V * (D μ).apply X * B * (D ν).apply X + V * (D μ).apply X * B * (D ν).apply X)) := by
  have hk : contract g (fun μ ν => Matrix.trace ((D μ).apply X * (D ν).apply V)) =
      contract g (fun μ ν => Matrix.trace ((D μ).apply V * (D ν).apply X)) := by
    rw [← contract_swap g hg (fun μ ν => Matrix.trace ((D μ).apply X * (D ν).apply V))]
    apply contract_congr
    intro μ ν
    exact Matrix.trace_mul_comm _ _
  have hu : contract g (fun μ ν => Matrix.trace ((D μ).apply X * B * (D ν).apply U * B)) =
      contract g (fun μ ν => Matrix.trace ((D μ).apply U * B * (D ν).apply X * B)) := by
    rw [← contract_swap g hg (fun μ ν => Matrix.trace ((D μ).apply X * B * (D ν).apply U * B))]
    apply contract_congr
    intro μ ν
    exact trace_four_half _ _ _ _
  have hv1 : contract g (fun μ ν => Matrix.trace ((D μ).apply X * V * (D ν).apply X * B)) =
      contract g (fun μ ν => Matrix.trace (V * (D μ).apply X * B * (D ν).apply X)) := by
    rw [← contract_swap g hg (fun μ ν => Matrix.trace ((D μ).apply X * V * (D ν).apply X * B))]
    apply contract_congr
    intro μ ν
    exact trace_four_rotate _ _ _ _
  have hv2 : contract g (fun μ ν => Matrix.trace ((D μ).apply X * B * (D ν).apply X * V)) =
      contract g (fun μ ν => Matrix.trace (V * (D μ).apply X * B * (D ν).apply X)) := by
    apply contract_congr
    intro μ ν
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm
      ((D μ).apply X * B * (D ν).apply X) V
  rw [variation_expansion]
  simp only [Matrix.trace_add, contract_add]
  rw [hk, hu, hv1, hv2]
  ring

/-- General finite first-variation identity with its complete boundary term. -/
theorem firstVariation_eq_euler_add_boundary (g : Matrix q q R) (hg : g.IsSymm)
    (D : q → NCDerivation M) (X B U V : M) :
    firstVariation g D X B U V =
      Matrix.trace (U * eulerX g D X B + V * eulerB g D X B) + boundary g D X B U V := by
  rw [variation_symmetric g hg]
  rw [contract_congr g (pair_integration_by_parts D X B U V), contract_add]
  congr 1
  simp only [eulerX, eulerB, Finset.mul_sum, Matrix.trace_add, Matrix.trace_sum,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, contract, mul_add, Finset.sum_add_distrib]

end
end YMEYM.QTDSMatrixVariation
