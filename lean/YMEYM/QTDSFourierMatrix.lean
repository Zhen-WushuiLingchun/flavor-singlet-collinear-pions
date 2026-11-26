import YMEYM.QTDSMatrixVariation
import YMEYM.QTDSQuarticAction238

/-!
Concrete finite-matrix Fourier model. Momentum potentials h encode positions;
forward edges carry h_j-h_i, the reverse root edge carries its negative. All
variations are taken on arbitrary matrices, before path backgrounds are imposed.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace YMEYM.QTDSFourierMatrix
open YMEYM.QTDSLocalAlgebra119 YMEYM.QTDSMatrixVariation
noncomputable section
variable {K : Type*} [Field K] {n q : Type*} [Fintype n] [DecidableEq n]
  [Fintype q] [DecidableEq q]
local notation "M" => Matrix n n K

/-- The commutator has the sign giving positive forward-edge momentum. -/
def fourierInner (im : K) (h : n → q → K) (μ : q) : NCDerivation M where
  toAdd := {
    toFun := fun A => im • (A * Matrix.diagonal (fun i => h i μ) - Matrix.diagonal (fun i => h i μ) * A)
    map_zero' := by simp
    map_add' := by
      intro A B
      rw [← smul_add]
      congr 1
      noncomm_ring }
  leibniz := by
    intro A B
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_mul_assoc, mul_smul_comm, ← smul_add]
    congr 1
    noncomm_ring

def edgeMomentum (h : n → q → K) (i j : n) : q → K := h j - h i

theorem fourierInner_entry (im : K) (h : n → q → K) (μ : q) (A : M) (i j : n) :
    (fourierInner im h μ).apply A i j = im * edgeMomentum h i j μ * A i j := by
  simp only [fourierInner, NCDerivation.apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    smul_eq_mul, edgeMomentum, Pi.sub_apply]
  ring

theorem trace_fourierInner (im : K) (h : n → q → K) (μ : q) (A : M) :
    Matrix.trace ((fourierInner im h μ).apply A) = 0 := by
  change Matrix.trace (im • (A * Matrix.diagonal _ - Matrix.diagonal _ * A)) = 0
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm A]
  simp

theorem boundary_eq_zero (g : Matrix q q K) (im : K) (h : n → q → K) (X B U V : M) :
    boundary g (fourierInner im h) X B U V = 0 := by
  simp [boundary, contract, trace_fourierInner]

theorem firstVariation_eq_trace_euler (g : Matrix q q K) (hg : g.IsSymm)
    (im : K) (h : n → q → K) (X B U V : M) :
    firstVariation g (fourierInner im h) X B U V =
      Matrix.trace (U * eulerX g (fourierInner im h) X B + V * eulerB g (fourierInner im h) X B) := by
  rw [firstVariation_eq_euler_add_boundary g hg, boundary_eq_zero, add_zero]

/-- Concrete trace duality. No nondegeneracy is required from an abstract cyclic trace. -/
theorem reverseRootProbe_reads_entry (A : M) (i j : n) :
    Matrix.trace (Matrix.single j i (1 : K) * A) = A i j := by
  simp [Matrix.trace_single_mul]

theorem matrix_eq_zero_of_all_probes (A : M)
    (h : ∀ U : M, Matrix.trace (U * A) = 0) : A = 0 := by
  ext i j
  simpa only [reverseRootProbe_reads_entry, Matrix.zero_apply] using h (Matrix.single j i (1 : K))

theorem reverseRoot_momentum (im : K) (h : n → q → K) (μ : q) (i j : n) :
    (fourierInner im h μ).apply (Matrix.single j i (1 : K)) j i =
      -im * edgeMomentum h i j μ := by
  rw [fourierInner_entry]
  simp only [Matrix.single_apply_same, mul_one, edgeMomentum, Pi.sub_apply]
  ring

theorem rootProbe_plus (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (h : n → q → K) (X B : M) (i j : n) :
    firstVariation g (fourierInner im h) X B 0 (Matrix.single j i (1 : K)) =
      eulerB g (fourierInner im h) X B i j := by
  rw [firstVariation_eq_trace_euler g hg]
  simp only [zero_mul, zero_add, reverseRootProbe_reads_entry]

theorem rootProbe_minus (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (h : n → q → K) (X B : M) (i j : n) :
    firstVariation g (fourierInner im h) X B (Matrix.single j i (1 : K)) 0 =
      eulerX g (fourierInner im h) X B i j := by
  rw [firstVariation_eq_trace_euler g hg]
  simp only [zero_mul, add_zero, reverseRootProbe_reads_entry]

/-- The linear root term has the same two derivative factors as the frozen action. -/
theorem contracted_second_entry (g : Matrix q q K) (im : K) (h : n → q → K)
    (A : M) (i j : n) :
    (∑ μ, ∑ ν, g μ ν • (fourierInner im h μ).apply ((fourierInner im h ν).apply A)) i j =
      im ^ 2 * Matrix.toBilin' g (edgeMomentum h i j) (edgeMomentum h i j) * A i j := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, fourierInner_entry, smul_eq_mul,
    Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  ring

end
end YMEYM.QTDSFourierMatrix
