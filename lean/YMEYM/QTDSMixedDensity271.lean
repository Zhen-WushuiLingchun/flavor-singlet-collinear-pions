import YMEYM.QTDSBlockTrace119
import YMEYM.QTDSMatrixVariation
import YMEYM.QTDSFourierMatrix
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Component 271: the mixed Lorentz-derivative block density behind `eq:qtds-action`

Paper `manuscript/paper-v1.15.tex` (SHA-256 `de5b92d3...c9a`), `eq:qtds-action` and
`app:qtds-proof`:
`(1/2) Tr[∂_μ Π R ∂^μ Π R] = Tr[∂_μ X ∂^μ B] + Tr[∂_μ X B ∂^μ X B]`,
`Π = (0 X; Y 0)`, `R = (1 + Π²)⁻¹`, `B = Y (1 + X Y)⁻¹`.

Component 119 proves the single-derivation version (`QTDSBlockTrace119.kinetic_two_terms`).
Here the two derivative slots carry two different derivations `D μ`, `D ν`, contracted with a
metric `g`. The block currents are multiplied in their order; the lower diagonal block is moved
to the upper one by one use of the cyclic law of the trace, which exchanges the two derivation
labels; the symmetry of `g` then relabels `μ ↔ ν`. No matrices are commuted.

Parts: (A) an arbitrary ring with an abstract cyclic trace (119 objects); (B) literal finite
matrices, the frozen package `QTDSMatrixVariation.density` and the frozen Fourier derivations
`QTDSFourierMatrix.fourierInner`; (C) the literal block matrix `Matrix.fromBlocks 0 X Y 0` on
`Matrix (n ⊕ n) (n ⊕ n) K` with `R = (1 + Π ^ 2)⁻¹` (Mathlib matrix inverse); (D) the Fourier
derivations, for which the pointwise term is already symmetric in `μ ν`; (E) a kernel-checked
counterexample over `ℚ` showing that for general derivations the symmetry of `g` is needed.

Local density identity only: no function spaces, integration, boundary terms, Euler-Lagrange
chain rule, `|_alt` word selection, `prop:finite-source`, Theorem 1 or Theorem 2.
-/

set_option autoImplicit false

namespace YMEYM.QTDSMixedDensity271

open YMEYM.QTDSLocalAlgebra119 YMEYM.QTDSBlockTrace119

/-! ## A. Abstract ring with an abstract cyclic trace -/

section Abstract

variable {A : Type*} [Ring A]

/-- A1: the two-derivation current pair; no trace and no symmetry. -/
theorem current_pair_mixed (m : LocalMap A) (D₁ D₂ : NCDerivation A) :
    (D₁.apply m.X * m.RY) * (D₂.apply m.Y * m.RX) =
      D₁.apply m.X * D₂.apply m.B + D₁.apply m.X * m.B * D₂.apply m.X * m.B := by
  have h : m.RY * D₂.apply m.Y * m.RX =
      D₂.apply m.B + m.B * D₂.apply m.X * m.B := by
    rw [m.deriv_B D₂]
    noncomm_ring
  calc
    (D₁.apply m.X * m.RY) * (D₂.apply m.Y * m.RX) =
        D₁.apply m.X * (m.RY * D₂.apply m.Y * m.RX) := by noncomm_ring
    _ = D₁.apply m.X * D₂.apply m.B + D₁.apply m.X * m.B * D₂.apply m.X * m.B := by
      rw [h]
      noncomm_ring

/-- A2: the ordered product of two block currents (blocks multiplied in their order). -/
theorem blockCurrent_mul (m : LocalMap A) (D₁ D₂ : NCDerivation A) :
    blockCurrent m D₁ * blockCurrent m D₂ =
      diag2 ((D₁.apply m.X * m.RY) * (D₂.apply m.Y * m.RX))
        ((D₁.apply m.Y * m.RX) * (D₂.apply m.X * m.RY)) := by
  rw [block_current_eq, block_current_eq, offdiag_mul_offdiag]

variable {K : Type*} [Field K]

/-- A3a: the unsymmetrised pointwise identity `blockTrace (C₁ C₂) = F 1 2 + F 2 1`.
The lower block is moved to the upper one by a single use of the cyclic law, which exchanges
the two derivation labels; no symmetry of a metric is used. -/
theorem blockTrace_blockCurrent_mul (m : LocalMap A) (D₁ D₂ : NCDerivation A)
    (τ : CyclicTrace A K) :
    blockTrace τ (blockCurrent m D₁ * blockCurrent m D₂) =
      (τ.apply (D₁.apply m.X * D₂.apply m.B) +
          τ.apply (D₁.apply m.X * m.B * D₂.apply m.X * m.B)) +
        (τ.apply (D₂.apply m.X * D₁.apply m.B) +
          τ.apply (D₂.apply m.X * m.B * D₁.apply m.X * m.B)) := by
  rw [blockCurrent_mul, trace_diag, τ.cyclic_apply (D₁.apply m.Y * m.RX),
    current_pair_mixed, current_pair_mixed, τ.map_add, τ.map_add]

variable {q : Type*} [Fintype q]

/-- Relabelling `μ ↔ ν` in a double sum (no hypothesis). -/
theorem sum_sum_mul_add_swap (g F : q → q → K) :
    ∑ μ, ∑ ν, g μ ν * (F μ ν + F ν μ) = ∑ μ, ∑ ν, (g μ ν + g ν μ) * F μ ν := by
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

/-- A3b: the metric sum sees only the symmetric part of `g` (no hypothesis on `g` or `K`). -/
theorem mixed_block_density_symm_part (m : LocalMap A) (D : q → NCDerivation A)
    (τ : CyclicTrace A K) (g : q → q → K) :
    ∑ μ, ∑ ν, g μ ν * blockTrace τ (blockCurrent m (D μ) * blockCurrent m (D ν)) =
      ∑ μ, ∑ ν, (g μ ν + g ν μ) *
        (τ.apply ((D μ).apply m.X * (D ν).apply m.B) +
          τ.apply ((D μ).apply m.X * m.B * (D ν).apply m.X * m.B)) := by
  have h := sum_sum_mul_add_swap g (fun μ ν =>
    τ.apply ((D μ).apply m.X * (D ν).apply m.B) +
      τ.apply ((D μ).apply m.X * m.B * (D ν).apply m.X * m.B))
  simp only [blockTrace_blockCurrent_mul]
  exact h

/-- A3c: symmetric metric, without the factor `1/2` (no hypothesis on `K`). -/
theorem mixed_block_density_two (m : LocalMap A) (D : q → NCDerivation A)
    (τ : CyclicTrace A K) (g : q → q → K) (hg : ∀ μ ν, g μ ν = g ν μ) :
    ∑ μ, ∑ ν, g μ ν * blockTrace τ (blockCurrent m (D μ) * blockCurrent m (D ν)) =
      2 * ∑ μ, ∑ ν, g μ ν *
        (τ.apply ((D μ).apply m.X * (D ν).apply m.B) +
          τ.apply ((D μ).apply m.X * m.B * (D ν).apply m.X * m.B)) := by
  rw [mixed_block_density_symm_part, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  rw [← hg μ ν]
  ring

/-- A3: the mixed Lorentz-derivative block density (`eq:qtds-action` as a local identity on an
abstract ring). Only `2 ≠ 0` is used. -/
theorem mixed_block_density (h2 : (2 : K) ≠ 0) (m : LocalMap A) (D : q → NCDerivation A)
    (τ : CyclicTrace A K) (g : q → q → K) (hg : ∀ μ ν, g μ ν = g ν μ) :
    (1 / 2 : K) *
        ∑ μ, ∑ ν, g μ ν * blockTrace τ (blockCurrent m (D μ) * blockCurrent m (D ν)) =
      ∑ μ, ∑ ν, g μ ν *
        (τ.apply ((D μ).apply m.X * (D ν).apply m.B) +
          τ.apply ((D μ).apply m.X * m.B * (D ν).apply m.X * m.B)) := by
  rw [mixed_block_density_two m D τ g hg, ← mul_assoc, one_div, inv_mul_cancel₀ h2, one_mul]

end Abstract

/-! ## B. Literal finite matrices and the frozen package density -/

noncomputable section Matrices

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- B4: the matrix trace as a 119 `CyclicTrace` (auxiliary instance of the frozen structure). -/
def traceCyclic : CyclicTrace (Matrix n n K) K where
  toAdd := Matrix.traceAddMonoidHom n K
  cyclic := fun a b => Matrix.trace_mul_comm a b

theorem traceCyclic_apply (a : Matrix n n K) :
    (traceCyclic : CyclicTrace (Matrix n n K) K).apply a = Matrix.trace a := rfl

variable {q : Type*} [Fintype q]

/-- B5: the mixed block density equals the frozen package density
`QTDSMatrixVariation.density` (literal `Matrix.trace`, arbitrary derivation family). -/
theorem mixed_density_eq_package_density (h2 : (2 : K) ≠ 0) (m : LocalMap (Matrix n n K))
    (D : q → NCDerivation (Matrix n n K)) (g : Matrix q q K) (hg : g.IsSymm) :
    (1 / 2 : K) * QTDSMatrixVariation.contract g
        (fun μ ν => blockTrace traceCyclic (blockCurrent m (D μ) * blockCurrent m (D ν))) =
      QTDSMatrixVariation.density g D m.X m.B := by
  have hg' : ∀ μ ν, g μ ν = g ν μ := fun μ ν => (congrFun (congrFun hg μ) ν).symm
  unfold QTDSMatrixVariation.density QTDSMatrixVariation.contract
  rw [mixed_block_density h2 m D traceCyclic g hg']
  simp only [traceCyclic_apply, Matrix.trace_add]

/-- B6: specialisation to the frozen Fourier derivations of the finite-matrix package. -/
theorem fourier_mixed_density_eq_package_density [DecidableEq q] (h2 : (2 : K) ≠ 0)
    (m : LocalMap (Matrix n n K)) (im : K) (h : n → q → K) (g : Matrix q q K)
    (hg : g.IsSymm) :
    (1 / 2 : K) * QTDSMatrixVariation.contract g
        (fun μ ν => blockTrace traceCyclic
          (blockCurrent m (QTDSFourierMatrix.fourierInner im h μ) *
            blockCurrent m (QTDSFourierMatrix.fourierInner im h ν))) =
      QTDSMatrixVariation.density g (QTDSFourierMatrix.fourierInner im h) m.X m.B :=
  mixed_density_eq_package_density h2 m (QTDSFourierMatrix.fourierInner im h) g hg

/-- B7: the local map built from literal matrices `X`, `Y` with `1 + X Y` invertible. -/
def localMapOfMatrices (X Y : Matrix n n K) (hXY : IsUnit (1 + X * Y)) :
    LocalMap (Matrix n n K) where
  X := X
  Y := Y
  unit := hXY.unit
  unit_eq := hXY.unit_spec

/-- B7 variant: invertibility of `1 + X Y` supplied through its determinant. -/
def localMapOfDet (X Y : Matrix n n K) (hdet : IsUnit (1 + X * Y).det) :
    LocalMap (Matrix n n K) :=
  localMapOfMatrices X Y ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)

theorem localMapOfMatrices_X (X Y : Matrix n n K) (hXY : IsUnit (1 + X * Y)) :
    (localMapOfMatrices X Y hXY).X = X := rfl

theorem localMapOfMatrices_Y (X Y : Matrix n n K) (hXY : IsUnit (1 + X * Y)) :
    (localMapOfMatrices X Y hXY).Y = Y := rfl

/-- `R_X = (1 + X Y)⁻¹` with the Mathlib matrix inverse, for every 119 local map. -/
theorem RX_eq_inv (m : LocalMap (Matrix n n K)) : m.RX = (1 + m.X * m.Y)⁻¹ :=
  (Matrix.inv_eq_right_inv m.one_add_XY_mul_RX).symm

/-- `R_Y = (1 + Y X)⁻¹` with the Mathlib matrix inverse, for every 119 local map. -/
theorem RY_eq_inv (m : LocalMap (Matrix n n K)) : m.RY = (1 + m.Y * m.X)⁻¹ :=
  (Matrix.inv_eq_right_inv m.one_add_YX_mul_RY).symm

/-- The paper's literal `B = Y (1 + X Y)⁻¹`, for every 119 local map on matrices. -/
theorem B_eq_mul_inv (m : LocalMap (Matrix n n K)) : m.B = m.Y * (1 + m.X * m.Y)⁻¹ := by
  rw [← RX_eq_inv]
  rfl

/-- B5 on the literal variables: right side `density g D X (Y * (1 + X * Y)⁻¹)`. -/
theorem literal_mixed_density (h2 : (2 : K) ≠ 0) (X Y : Matrix n n K)
    (hXY : IsUnit (1 + X * Y)) (D : q → NCDerivation (Matrix n n K)) (g : Matrix q q K)
    (hg : g.IsSymm) :
    (1 / 2 : K) * QTDSMatrixVariation.contract g
        (fun μ ν => blockTrace traceCyclic
          (blockCurrent (localMapOfMatrices X Y hXY) (D μ) *
            blockCurrent (localMapOfMatrices X Y hXY) (D ν))) =
      QTDSMatrixVariation.density g D X (Y * (1 + X * Y)⁻¹) := by
  rw [mixed_density_eq_package_density h2 _ D g hg, B_eq_mul_inv]
  rfl

end Matrices

/-! ## C. The literal block matrix `Π = fromBlocks 0 X Y 0` -/

noncomputable section Blocks

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- C8: the literal off-diagonal block field `Π = (0 X; Y 0)`. -/
def PiBlock (X Y : Matrix n n K) : Matrix (n ⊕ n) (n ⊕ n) K := Matrix.fromBlocks 0 X Y 0

/-- C8: the block resolvent built from the 119 inverses `R_X`, `R_Y`. -/
def RBlock (m : LocalMap (Matrix n n K)) : Matrix (n ⊕ n) (n ⊕ n) K :=
  Matrix.fromBlocks m.RX 0 0 m.RY

theorem PiBlock_sq (X Y : Matrix n n K) :
    PiBlock X Y ^ 2 = Matrix.fromBlocks (X * Y) 0 0 (Y * X) := by
  rw [pow_two, PiBlock, Matrix.fromBlocks_multiply]
  simp

theorem one_add_PiBlock_sq (X Y : Matrix n n K) :
    1 + PiBlock X Y ^ 2 = Matrix.fromBlocks (1 + X * Y) 0 0 (1 + Y * X) := by
  rw [PiBlock_sq, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  simp

theorem one_add_PiBlock_sq_mul_RBlock (m : LocalMap (Matrix n n K)) :
    (1 + PiBlock m.X m.Y ^ 2) * RBlock m = 1 := by
  rw [one_add_PiBlock_sq, RBlock, Matrix.fromBlocks_multiply]
  simp [m.one_add_XY_mul_RX, m.one_add_YX_mul_RY, Matrix.fromBlocks_one]

theorem RBlock_mul_one_add_PiBlock_sq (m : LocalMap (Matrix n n K)) :
    RBlock m * (1 + PiBlock m.X m.Y ^ 2) = 1 := by
  rw [one_add_PiBlock_sq, RBlock, Matrix.fromBlocks_multiply]
  simp [m.RX_mul_one_add_XY, m.RY_mul_one_add_YX, Matrix.fromBlocks_one]

/-- C8: `R = (1 + Π ^ 2)⁻¹` (Mathlib matrix inverse). -/
theorem RBlock_eq_inv (m : LocalMap (Matrix n n K)) :
    RBlock m = (1 + PiBlock m.X m.Y ^ 2)⁻¹ :=
  (Matrix.inv_eq_right_inv (one_add_PiBlock_sq_mul_RBlock m)).symm

/-- C8 on literal variables: `(1 + Π ^ 2)⁻¹ = diag((1 + X Y)⁻¹, (1 + Y X)⁻¹)`. -/
theorem inv_one_add_PiBlock_sq (X Y : Matrix n n K) (hXY : IsUnit (1 + X * Y)) :
    (1 + PiBlock X Y ^ 2)⁻¹ = Matrix.fromBlocks (1 + X * Y)⁻¹ 0 0 (1 + Y * X)⁻¹ := by
  have h := RBlock_eq_inv (localMapOfMatrices X Y hXY)
  rw [RBlock, RX_eq_inv, RY_eq_inv] at h
  exact h.symm

/-- C9: the blockwise action of a derivation on `(n ⊕ n) × (n ⊕ n)` matrices. -/
def blockMap (D : NCDerivation (Matrix n n K)) (A : Matrix (n ⊕ n) (n ⊕ n) K) :
    Matrix (n ⊕ n) (n ⊕ n) K :=
  Matrix.fromBlocks (D.apply A.toBlocks₁₁) (D.apply A.toBlocks₁₂) (D.apply A.toBlocks₂₁)
    (D.apply A.toBlocks₂₂)

theorem derivation_apply_zero (D : NCDerivation (Matrix n n K)) : D.apply 0 = 0 := D.toAdd.map_zero

theorem blockMap_fromBlocks (D : NCDerivation (Matrix n n K)) (a b c d : Matrix n n K) :
    blockMap D (Matrix.fromBlocks a b c d) =
      Matrix.fromBlocks (D.apply a) (D.apply b) (D.apply c) (D.apply d) := by
  simp only [blockMap, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]

theorem blockMap_add (D : NCDerivation (Matrix n n K)) (A B : Matrix (n ⊕ n) (n ⊕ n) K) :
    blockMap D (A + B) = blockMap D A + blockMap D B := by
  rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_add,
    blockMap_fromBlocks, blockMap_fromBlocks, blockMap_fromBlocks, Matrix.fromBlocks_add,
    D.map_add, D.map_add, D.map_add, D.map_add]

theorem blockMap_mul (D : NCDerivation (Matrix n n K)) (A B : Matrix (n ⊕ n) (n ⊕ n) K) :
    blockMap D (A * B) = blockMap D A * B + A * blockMap D B := by
  rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B,
    Matrix.fromBlocks_multiply, blockMap_fromBlocks, blockMap_fromBlocks, blockMap_fromBlocks,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp only [D.map_add, D.map_mul]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel

/-- C9: the blockwise extension of a derivation is a derivation (ordered Leibniz rule). -/
def blockDeriv (D : NCDerivation (Matrix n n K)) :
    NCDerivation (Matrix (n ⊕ n) (n ⊕ n) K) where
  toAdd :=
    { toFun := blockMap D
      map_zero' := by
        rw [← Matrix.fromBlocks_zero, blockMap_fromBlocks, derivation_apply_zero, Matrix.fromBlocks_zero]
      map_add' := blockMap_add D }
  leibniz := blockMap_mul D

theorem blockDeriv_apply (D : NCDerivation (Matrix n n K)) (A : Matrix (n ⊕ n) (n ⊕ n) K) :
    (blockDeriv D).apply A = blockMap D A := rfl

/-- C9: `blockDeriv D (fromBlocks a b c d) = fromBlocks (D a) (D b) (D c) (D d)`. -/
theorem blockDeriv_fromBlocks (D : NCDerivation (Matrix n n K)) (a b c d : Matrix n n K) :
    (blockDeriv D).apply (Matrix.fromBlocks a b c d) =
      Matrix.fromBlocks (D.apply a) (D.apply b) (D.apply c) (D.apply d) :=
  blockMap_fromBlocks D a b c d

theorem blockDeriv_PiBlock (D : NCDerivation (Matrix n n K)) (X Y : Matrix n n K) :
    (blockDeriv D).apply (PiBlock X Y) = Matrix.fromBlocks 0 (D.apply X) (D.apply Y) 0 := by
  rw [PiBlock, blockDeriv_fromBlocks, derivation_apply_zero]

/-- The literal block current `(∂Π) R` in block form (paper `eq:qtds-block-current`). -/
theorem literal_block_current (m : LocalMap (Matrix n n K)) (D : NCDerivation (Matrix n n K)) :
    (blockDeriv D).apply (PiBlock m.X m.Y) * (1 + PiBlock m.X m.Y ^ 2)⁻¹ =
      Matrix.fromBlocks 0 (D.apply m.X * m.RY) (D.apply m.Y * m.RX) 0 := by
  rw [← RBlock_eq_inv, blockDeriv_PiBlock, RBlock, Matrix.fromBlocks_multiply]
  simp

omit [DecidableEq n] in
theorem trace_fromBlocks (a b c d : Matrix n n K) :
    Matrix.trace (Matrix.fromBlocks a b c d) = Matrix.trace a + Matrix.trace d := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂]

theorem offBlock_mul_offBlock (a b c d : Matrix n n K) :
    Matrix.fromBlocks 0 a b 0 * Matrix.fromBlocks 0 c d 0 =
      Matrix.fromBlocks (a * d) 0 0 (b * c) := by
  rw [Matrix.fromBlocks_multiply]
  simp

/-- The literal trace of a product of two block currents is the 119 block trace of the
ordered product of the two 119 block currents. -/
theorem literal_trace_current_mul (m : LocalMap (Matrix n n K))
    (D₁ D₂ : NCDerivation (Matrix n n K)) :
    Matrix.trace ((blockDeriv D₁).apply (PiBlock m.X m.Y) * (1 + PiBlock m.X m.Y ^ 2)⁻¹ *
        ((blockDeriv D₂).apply (PiBlock m.X m.Y) * (1 + PiBlock m.X m.Y ^ 2)⁻¹)) =
      blockTrace traceCyclic (blockCurrent m D₁ * blockCurrent m D₂) := by
  rw [literal_block_current, literal_block_current, offBlock_mul_offBlock, trace_fromBlocks,
    blockCurrent_mul, trace_diag, traceCyclic_apply, traceCyclic_apply]

variable {q : Type*} [Fintype q]

/-- C10 for a 119 local map on matrices. -/
theorem kinetic_density_of_localMap (h2 : (2 : K) ≠ 0) (m : LocalMap (Matrix n n K))
    (D : q → NCDerivation (Matrix n n K)) (g : Matrix q q K) (hg : g.IsSymm) :
    (1 / 2 : K) * ∑ μ, ∑ ν, g μ ν *
        Matrix.trace ((blockDeriv (D μ)).apply (PiBlock m.X m.Y) *
            (1 + PiBlock m.X m.Y ^ 2)⁻¹ *
          ((blockDeriv (D ν)).apply (PiBlock m.X m.Y) * (1 + PiBlock m.X m.Y ^ 2)⁻¹)) =
      QTDSMatrixVariation.density g D m.X m.B := by
  have h := mixed_density_eq_package_density h2 m D g hg
  unfold QTDSMatrixVariation.contract at h
  simp only [literal_trace_current_mul]
  exact h

/-- C10: the paper's left-hand side of `eq:qtds-action`, literally: `Π = (0 X; Y 0)`,
`R = (1 + Π ^ 2)⁻¹`, `B = Y (1 + X Y)⁻¹`, two derivations contracted with a symmetric `g`. -/
theorem literal_kinetic_density (h2 : (2 : K) ≠ 0) (X Y : Matrix n n K)
    (hXY : IsUnit (1 + X * Y)) (D : q → NCDerivation (Matrix n n K)) (g : Matrix q q K)
    (hg : g.IsSymm) :
    (1 / 2 : K) * ∑ μ, ∑ ν, g μ ν *
        Matrix.trace ((blockDeriv (D μ)).apply (PiBlock X Y) * (1 + PiBlock X Y ^ 2)⁻¹ *
          ((blockDeriv (D ν)).apply (PiBlock X Y) * (1 + PiBlock X Y ^ 2)⁻¹)) =
      QTDSMatrixVariation.density g D X (Y * (1 + X * Y)⁻¹) := by
  have h := kinetic_density_of_localMap h2 (localMapOfMatrices X Y hXY) D g hg
  rw [B_eq_mul_inv] at h
  exact h

/-- C10 for the frozen Fourier derivations of the finite-matrix package. -/
theorem literal_fourier_kinetic_density [DecidableEq q] (h2 : (2 : K) ≠ 0)
    (X Y : Matrix n n K) (hXY : IsUnit (1 + X * Y)) (im : K) (h : n → q → K)
    (g : Matrix q q K) (hg : g.IsSymm) :
    (1 / 2 : K) * ∑ μ, ∑ ν, g μ ν *
        Matrix.trace ((blockDeriv (QTDSFourierMatrix.fourierInner im h μ)).apply (PiBlock X Y) *
            (1 + PiBlock X Y ^ 2)⁻¹ *
          ((blockDeriv (QTDSFourierMatrix.fourierInner im h ν)).apply (PiBlock X Y) *
            (1 + PiBlock X Y ^ 2)⁻¹)) =
      QTDSMatrixVariation.density g (QTDSFourierMatrix.fourierInner im h) X
        (Y * (1 + X * Y)⁻¹) :=
  literal_kinetic_density h2 X Y hXY (QTDSFourierMatrix.fourierInner im h) g hg

theorem diagBlock_sq (a d : Matrix n n K) :
    Matrix.fromBlocks a 0 0 d ^ 2 = Matrix.fromBlocks (a ^ 2) 0 0 (d ^ 2) := by
  rw [pow_two, pow_two, pow_two, Matrix.fromBlocks_multiply]
  simp

theorem offBlock_pow_four (a b : Matrix n n K) :
    Matrix.fromBlocks 0 a b 0 ^ 4 = Matrix.fromBlocks ((a * b) ^ 2) 0 0 ((b * a) ^ 2) := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two (Matrix.fromBlocks 0 a b 0),
    offBlock_mul_offBlock, diagBlock_sq]

/-- The literal quartic block trace equals the 119 block trace of the fourth power. -/
theorem literal_trace_current_pow_four (m : LocalMap (Matrix n n K))
    (D : NCDerivation (Matrix n n K)) :
    Matrix.trace (((blockDeriv D).apply (PiBlock m.X m.Y) * (1 + PiBlock m.X m.Y ^ 2)⁻¹) ^ 4) =
      blockTrace traceCyclic ((blockCurrent m D) ^ 4) := by
  rw [literal_block_current, offBlock_pow_four, trace_fromBlocks, block_current_eq,
    show (4 : ℕ) = 2 * 2 from rfl, offdiag_even_power, trace_diag, traceCyclic_apply,
    traceCyclic_apply]

/-- C11 for a 119 local map on matrices (one derivation; `eq:qtds-operator`,
`eq:qtds-three-terms`), from 119 `quartic_source_three_terms`. -/
theorem quartic_operator_of_localMap [CharZero K] (m : LocalMap (Matrix n n K))
    (D : NCDerivation (Matrix n n K)) :
    (1 / 48 : K) *
        Matrix.trace (((blockDeriv D).apply (PiBlock m.X m.Y) *
          (1 + PiBlock m.X m.Y ^ 2)⁻¹) ^ 4) =
      (1 / 24 : K) * Matrix.trace ((D.apply m.X * D.apply m.B +
        D.apply m.X * m.B * D.apply m.X * m.B) ^ 2) := by
  rw [literal_trace_current_pow_four, quartic_source_three_terms m D traceCyclic,
    ← trace_square_three_terms]
  rfl

/-- C11: the literal one-derivation quartic operator,
`(1/48) Tr[((DΠ) R)^4] = (1/24) Tr[((DX)(DB) + (DX) B (DX) B)^2]`, `B = Y (1 + X Y)⁻¹`. -/
theorem literal_quartic_operator [CharZero K] (X Y : Matrix n n K) (hXY : IsUnit (1 + X * Y))
    (D : NCDerivation (Matrix n n K)) :
    (1 / 48 : K) *
        Matrix.trace (((blockDeriv D).apply (PiBlock X Y) * (1 + PiBlock X Y ^ 2)⁻¹) ^ 4) =
      (1 / 24 : K) * Matrix.trace ((D.apply X * D.apply (Y * (1 + X * Y)⁻¹) +
        D.apply X * (Y * (1 + X * Y)⁻¹) * D.apply X * (Y * (1 + X * Y)⁻¹)) ^ 2) := by
  have h := quartic_operator_of_localMap (localMapOfMatrices X Y hXY) D
  rw [B_eq_mul_inv] at h
  exact h

end Blocks

/-! ## D. Fourier derivations and the role of the symmetry of `g` -/

noncomputable section Fourier

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
  {q : Type*} [Fintype q] [DecidableEq q]

omit [Field K] [DecidableEq n] [Fintype n] in
theorem toBlocks11_apply (A : Matrix (n ⊕ n) (n ⊕ n) K) (i j : n) :
    A.toBlocks₁₁ i j = A (Sum.inl i) (Sum.inl j) := rfl

omit [Field K] [DecidableEq n] [Fintype n] in
theorem toBlocks12_apply (A : Matrix (n ⊕ n) (n ⊕ n) K) (i j : n) :
    A.toBlocks₁₂ i j = A (Sum.inl i) (Sum.inr j) := rfl

omit [Field K] [DecidableEq n] [Fintype n] in
theorem toBlocks21_apply (A : Matrix (n ⊕ n) (n ⊕ n) K) (i j : n) :
    A.toBlocks₂₁ i j = A (Sum.inr i) (Sum.inl j) := rfl

omit [Field K] [DecidableEq n] [Fintype n] in
theorem toBlocks22_apply (A : Matrix (n ⊕ n) (n ⊕ n) K) (i j : n) :
    A.toBlocks₂₂ i j = A (Sum.inr i) (Sum.inr j) := rfl

/-- The blockwise extension of the frozen Fourier derivation is the frozen Fourier derivation
of the doubled index set `n ⊕ n` with the same momentum potential on both copies. -/
theorem blockDeriv_fourierInner (im : K) (h : n → q → K) (μ : q)
    (A : Matrix (n ⊕ n) (n ⊕ n) K) :
    (blockDeriv (QTDSFourierMatrix.fourierInner im h μ)).apply A =
      (QTDSFourierMatrix.fourierInner im (Sum.elim h h) μ).apply A := by
  ext s t
  rcases s with i | i <;> rcases t with j | j <;>
    simp [blockDeriv_apply, blockMap, QTDSFourierMatrix.fourierInner_entry,
      QTDSFourierMatrix.edgeMomentum, toBlocks11_apply, toBlocks12_apply, toBlocks21_apply,
      toBlocks22_apply]

/-- C10 for the Fourier derivations without the auxiliary `blockDeriv`: the derivative of the
literal `Π` is the frozen Fourier derivation of the doubled index set `n ⊕ n`. -/
theorem fourier_kinetic_density_doubled (h2 : (2 : K) ≠ 0) (X Y : Matrix n n K)
    (hXY : IsUnit (1 + X * Y)) (im : K) (h : n → q → K) (g : Matrix q q K) (hg : g.IsSymm) :
    (1 / 2 : K) * ∑ μ, ∑ ν, g μ ν *
        Matrix.trace ((QTDSFourierMatrix.fourierInner im (Sum.elim h h) μ).apply (PiBlock X Y) *
            (1 + PiBlock X Y ^ 2)⁻¹ *
          ((QTDSFourierMatrix.fourierInner im (Sum.elim h h) ν).apply (PiBlock X Y) *
            (1 + PiBlock X Y ^ 2)⁻¹)) =
      QTDSMatrixVariation.density g (QTDSFourierMatrix.fourierInner im h) X
        (Y * (1 + X * Y)⁻¹) := by
  simp only [← blockDeriv_fourierInner]
  exact literal_kinetic_density h2 X Y hXY (QTDSFourierMatrix.fourierInner im h) g hg

/-- For the Fourier derivations the kinetic trace is pointwise symmetric in `μ ν`. -/
theorem trace_fourier_pair_symm (im : K) (h : n → q → K) (μ ν : q) (A C : Matrix n n K) :
    Matrix.trace ((QTDSFourierMatrix.fourierInner im h μ).apply A *
        (QTDSFourierMatrix.fourierInner im h ν).apply C) =
      Matrix.trace ((QTDSFourierMatrix.fourierInner im h ν).apply A *
        (QTDSFourierMatrix.fourierInner im h μ).apply C) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, QTDSFourierMatrix.fourierInner_entry,
    QTDSFourierMatrix.edgeMomentum, Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- For the Fourier derivations the mixed block density identity holds for EVERY metric `g`
(no symmetry hypothesis): the pointwise term is already symmetric. -/
theorem fourier_mixed_density_any_metric (h2 : (2 : K) ≠ 0) (m : LocalMap (Matrix n n K))
    (im : K) (h : n → q → K) (g : Matrix q q K) :
    (1 / 2 : K) * QTDSMatrixVariation.contract g
        (fun μ ν => blockTrace traceCyclic
          (blockCurrent m (QTDSFourierMatrix.fourierInner im h μ) *
            blockCurrent m (QTDSFourierMatrix.fourierInner im h ν))) =
      QTDSMatrixVariation.density g (QTDSFourierMatrix.fourierInner im h) m.X m.B := by
  have hpt : ∀ μ ν, blockTrace traceCyclic
      (blockCurrent m (QTDSFourierMatrix.fourierInner im h μ) *
        blockCurrent m (QTDSFourierMatrix.fourierInner im h ν)) =
      2 * Matrix.trace ((QTDSFourierMatrix.fourierInner im h μ).apply m.X *
          (QTDSFourierMatrix.fourierInner im h ν).apply m.B +
        (QTDSFourierMatrix.fourierInner im h μ).apply m.X * m.B *
          (QTDSFourierMatrix.fourierInner im h ν).apply m.X * m.B) := by
    intro μ ν
    rw [blockTrace_blockCurrent_mul, traceCyclic_apply, traceCyclic_apply, traceCyclic_apply,
      traceCyclic_apply, trace_fourier_pair_symm im h ν μ m.X m.B,
      QTDSMatrixVariation.trace_four_half ((QTDSFourierMatrix.fourierInner im h ν).apply m.X)
        m.B ((QTDSFourierMatrix.fourierInner im h μ).apply m.X) m.B, Matrix.trace_add]
    ring
  unfold QTDSMatrixVariation.contract QTDSMatrixVariation.density QTDSMatrixVariation.contract
  simp only [hpt]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  have hhalf : (1 / 2 : K) * 2 = 1 := by rw [one_div, inv_mul_cancel₀ h2]
  linear_combination
    (g μ ν * Matrix.trace ((QTDSFourierMatrix.fourierInner im h μ).apply m.X *
        (QTDSFourierMatrix.fourierInner im h ν).apply m.B +
      (QTDSFourierMatrix.fourierInner im h μ).apply m.X * m.B *
        (QTDSFourierMatrix.fourierInner im h ν).apply m.X * m.B)) * hhalf

end Fourier

/-! ## E. Kernel-checked witness: for general derivations the symmetry of `g` is needed -/

noncomputable section Witness

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- An inner derivation `A ↦ H A - A H` (auxiliary; used only for the witness). -/
def innerDer (H : Matrix n n K) : NCDerivation (Matrix n n K) where
  toAdd :=
    { toFun := fun A => H * A - A * H
      map_zero' := by simp
      map_add' := by
        intro A B
        noncomm_ring }
  leibniz := by
    intro A B
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    noncomm_ring

theorem innerDer_apply (H A : Matrix n n K) : (innerDer H).apply A = H * A - A * H := rfl

/-- Witness local map over `ℚ`: `X = E₀₁`, `Y = E₀₀`; `X Y = 0`, so the unit is `1`. -/
def witnessMap : LocalMap (Matrix (Fin 2) (Fin 2) ℚ) where
  X := !![0, 1; 0, 0]
  Y := !![1, 0; 0, 0]
  unit := 1
  unit_eq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Witness derivations `D₀ = [E₀₀, ·]`, `D₁ = [E₁₀, ·]` (non-commuting). -/
def witnessDer : Fin 2 → NCDerivation (Matrix (Fin 2) (Fin 2) ℚ) :=
  ![innerDer !![1, 0; 0, 0], innerDer !![0, 0; 1, 0]]

theorem witnessMap_X : witnessMap.X = !![0, 1; 0, 0] := rfl

theorem witnessMap_RX : witnessMap.RX = 1 := by
  show (((1 : (Matrix (Fin 2) (Fin 2) ℚ)ˣ)⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) :
    Matrix (Fin 2) (Fin 2) ℚ) = 1
  rw [inv_one, Units.val_one]

theorem witnessMap_B : witnessMap.B = !![1, 0; 0, 0] := by
  show !![1, 0; 0, 0] * witnessMap.RX = !![1, 0; 0, 0]
  rw [witnessMap_RX, mul_one]

/-- The pointwise term `F μ ν` is not symmetric: `F 0 1 = 1`, `F 1 0 = 0`. -/
theorem witness_F_asymm :
    Matrix.trace ((witnessDer 0).apply witnessMap.X * (witnessDer 1).apply witnessMap.B +
        (witnessDer 0).apply witnessMap.X * witnessMap.B * (witnessDer 1).apply witnessMap.X *
          witnessMap.B) = 1 ∧
      Matrix.trace ((witnessDer 1).apply witnessMap.X * (witnessDer 0).apply witnessMap.B +
        (witnessDer 1).apply witnessMap.X * witnessMap.B * (witnessDer 0).apply witnessMap.X *
          witnessMap.B) = 0 := by
  rw [witnessMap_B, witnessMap_X]
  simp [witnessDer, innerDer_apply, Matrix.trace_fin_two]

/-- The hypothesis `g.IsSymm` of `mixed_density_eq_package_density` cannot be dropped for
general (non-commuting) derivations: with `g = E₀₁` the identity fails (`1/2 ≠ 1`). -/
theorem symmetric_metric_needed :
    ∃ (m : LocalMap (Matrix (Fin 2) (Fin 2) ℚ))
      (D : Fin 2 → NCDerivation (Matrix (Fin 2) (Fin 2) ℚ)) (g : Matrix (Fin 2) (Fin 2) ℚ),
      (1 / 2 : ℚ) * QTDSMatrixVariation.contract g
          (fun μ ν => blockTrace traceCyclic (blockCurrent m (D μ) * blockCurrent m (D ν))) ≠
        QTDSMatrixVariation.density g D m.X m.B := by
  refine ⟨witnessMap, witnessDer, !![0, 1; 0, 0], ?_⟩
  obtain ⟨h01, h10⟩ := witness_F_asymm
  unfold QTDSMatrixVariation.contract QTDSMatrixVariation.density QTDSMatrixVariation.contract
  simp only [blockTrace_blockCurrent_mul, traceCyclic_apply, Fin.sum_univ_two]
  rw [Matrix.trace_add] at h01 h10
  simp [h01, h10]

end Witness

end YMEYM.QTDSMixedDensity271
