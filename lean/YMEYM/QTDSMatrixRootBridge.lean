import YMEYM.QTDSFourierMatrix

/-!
Every finite matrix size, both Euler root entries, and the actual frozen 238
ordered coefficients. No coefficient equality is a hypothesis. Matrix products
are summed over their actual internal positions; the triple-list dictionary is
a separate layer rather than an assumed Euler identity.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace YMEYM.QTDSMatrixRootBridge
open YMEYM.QTDSLocalAlgebra119 YMEYM.QTDSMatrixVariation YMEYM.QTDSFourierMatrix
  YMEYM.QTDSQuarticAction238 YMEYM.CayleyTrees
noncomputable section
variable {K : Type*} [Field K] {n q : Type*} [Fintype n] [DecidableEq n]
  [Fintype q] [DecidableEq q]
local notation "M" => Matrix n n K

theorem sum_four_reorder (f : q → q → n → n → K) :
    (∑ μ, ∑ ν, ∑ a, ∑ b, f μ ν a b) = ∑ a, ∑ b, ∑ μ, ∑ ν, f μ ν a b := by
  calc
    _ = ∑ μ, ∑ a, ∑ ν, ∑ b, f μ ν a b := by
      apply Finset.sum_congr rfl
      intro μ _
      exact Finset.sum_comm
    _ = ∑ a, ∑ μ, ∑ ν, ∑ b, f μ ν a b := Finset.sum_comm
    _ = ∑ a, ∑ μ, ∑ b, ∑ ν, f μ ν a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro μ _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

def plusPath (g : Matrix q q K) (h : n → q → K) (X B : M) (i j : n) : K :=
  ∑ a, ∑ b, Matrix.toBilin' g (edgeMomentum h i a) (edgeMomentum h b j) * X i a * B a b * X b j

def minusPath (g : Matrix q q K) (h : n → q → K) (X B : M) (i j : n) : K :=
  ∑ a, ∑ b, Matrix.toBilin' g (edgeMomentum h a b) (edgeMomentum h i j) * B i a * X a b * B b j

theorem contracted_plus_entry (g : Matrix q q K) (im : K) (h : n → q → K)
    (X B : M) (i j : n) :
    (∑ μ, ∑ ν, g μ ν • ((fourierInner im h μ).apply X * B * (fourierInner im h ν).apply X)) i j =
      im ^ 2 * plusPath g h X B i j := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, fourierInner_entry,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext μ
    arg 2
    ext ν
    rw [Finset.sum_comm]
  rw [sum_four_reorder]
  simp only [plusPath, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  ring

theorem contracted_minus_entry (g : Matrix q q K) (hg : g.IsSymm) (im : K) (h : n → q → K)
    (X B : M) (i j : n) :
    (∑ μ, ∑ ν, g μ ν • (fourierInner im h μ).apply (B * (fourierInner im h ν).apply X * B)) i j =
      im ^ 2 * minusPath g h X B i j := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, fourierInner_entry, Matrix.mul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext μ
    arg 2
    ext ν
    rw [Finset.sum_comm]
  rw [sum_four_reorder]
  unfold minusPath
  simp_rw [metric_bilin_symm hg (edgeMomentum h _ _) (edgeMomentum h i j)]
  simp only [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  ring

/-- General finite-matrix positive-current recursion defect. -/
theorem eulerB_entry (g : Matrix q q K) (im : K) (h : n → q → K)
    (X B : M) (i j : n) :
    eulerB g (fourierInner im h) X B i j = im ^ 2 *
      (-Matrix.toBilin' g (edgeMomentum h i j) (edgeMomentum h i j) * X i j +
        2 * plusPath g h X B i j) := by
  unfold eulerB eulerBPair
  simp only [smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Matrix.add_apply, Matrix.neg_apply]
  rw [contracted_second_entry, contracted_plus_entry]
  ring

/-- The outer derivative weights the entire root edge, not only the outer branches. -/
theorem eulerX_entry (g : Matrix q q K) (hg : g.IsSymm) (im : K) (h : n → q → K)
    (X B : M) (i j : n) :
    eulerX g (fourierInner im h) X B i j = im ^ 2 *
      (-Matrix.toBilin' g (edgeMomentum h i j) (edgeMomentum h i j) * B i j -
        2 * minusPath g h X B i j) := by
  unfold eulerX eulerXPair
  simp only [smul_sub, smul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Matrix.sub_apply, Matrix.neg_apply]
  rw [contracted_second_entry, contracted_minus_entry g hg]
  ring

theorem edge_path_total (h : n → q → K) (i a b j : n) :
    total ([edgeMomentum h i a] ++ [edgeMomentum h a b] ++ [edgeMomentum h b j]) =
      edgeMomentum h i j := by
  ext μ
  simp [total, edgeMomentum]

/-- A positive current is read by varying B: the last (root) leg is negative. -/
theorem path_vertex_plus (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (h : n → q → K) (i a b j : n) :
    quarticActionVertex g im [[edgeMomentum h i a], [edgeMomentum h a b], [edgeMomentum h b j]] false =
      im ^ 2 * (2 * Matrix.toBilin' g (edgeMomentum h i a) (edgeMomentum h b j)) := by
  rw [quarticActionVertex_plus]
  simp only [total, List.sum_cons, List.sum_nil, add_zero]
  rw [metric_bilin_symm hg (edgeMomentum h b j) (edgeMomentum h i a)]
  ring

/-- A negative current is read by varying X; the root is positive with -K_w. -/
theorem path_vertex_minus (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (h : n → q → K) (i a b j : n) :
    quarticActionVertex g im [[edgeMomentum h i a], [edgeMomentum h a b], [edgeMomentum h b j]] true =
      im ^ 2 * (-2 * Matrix.toBilin' g (edgeMomentum h a b) (edgeMomentum h i j)) := by
  rw [quarticActionVertex_minus, edge_path_total]
  simp only [total, List.sum_cons, List.sum_nil, add_zero]
  rw [metric_bilin_symm hg (-edgeMomentum h i j) (edgeMomentum h a b), map_neg]
  ring

/-- Ordered coefficients are the existing literal coefficient extraction in 238. -/
def orderedPlus (g : Matrix q q K) (im : K) (h : n → q → K) (X B : M) (i j : n) : K :=
  quarticActionVertex g im [[edgeMomentum h i j]] false * X i j +
    ∑ a, ∑ b, quarticActionVertex g im
      [[edgeMomentum h i a], [edgeMomentum h a b], [edgeMomentum h b j]] false * X i a * B a b * X b j

def orderedMinus (g : Matrix q q K) (im : K) (h : n → q → K) (X B : M) (i j : n) : K :=
  quarticActionVertex g im [[edgeMomentum h i j]] true * B i j +
    ∑ a, ∑ b, quarticActionVertex g im
      [[edgeMomentum h i a], [edgeMomentum h a b], [edgeMomentum h b j]] true * B i a * X a b * B b j

theorem eulerB_eq_orderedPlus (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (h : n → q → K) (X B : M) (i j : n) :
    eulerB g (fourierInner im h) X B i j = orderedPlus g im h X B i j := by
  have hs : (∑ a, ∑ b, quarticActionVertex g im
      [[edgeMomentum h i a], [edgeMomentum h a b], [edgeMomentum h b j]] false * X i a * B a b * X b j) =
      im ^ 2 * 2 * plusPath g h X B i j := by
    simp only [path_vertex_plus g hg, plusPath, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [eulerB_entry, orderedPlus, hs, quarticActionVertex_two]
  simp only [total, List.sum_cons, List.sum_nil, add_zero]
  ring

theorem eulerX_eq_orderedMinus (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (h : n → q → K) (X B : M) (i j : n) :
    eulerX g (fourierInner im h) X B i j = orderedMinus g im h X B i j := by
  have hs : (∑ a, ∑ b, quarticActionVertex g im
      [[edgeMomentum h i a], [edgeMomentum h a b], [edgeMomentum h b j]] true * B i a * X a b * B b j) =
      -(im ^ 2 * 2 * minusPath g h X B i j) := by
    simp only [path_vertex_minus g hg, minusPath, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [eulerX_entry g hg, orderedMinus, hs, quarticActionVertex_two]
  simp only [total, List.sum_cons, List.sum_nil, add_zero]
  ring

/-- No triangular restriction precedes differentiation: this is an arbitrary-matrix theorem. -/
theorem rootProbe_eq_orderedCoupling_plus (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (h : n → q → K) (X B : M) (i j : n) :
    firstVariation g (fourierInner im h) X B 0 (Matrix.single j i (1 : K)) =
      orderedPlus g im h X B i j := by
  rw [rootProbe_plus g hg, eulerB_eq_orderedPlus g hg]

theorem rootProbe_eq_orderedCoupling_minus (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (h : n → q → K) (X B : M) (i j : n) :
    firstVariation g (fourierInner im h) X B (Matrix.single j i (1 : K)) 0 =
      orderedMinus g im h X B i j := by
  rw [rootProbe_minus g hg, eulerX_eq_orderedMinus g hg]

theorem eulerB_zero_iff_defect_zero (g : Matrix q q K) (im : K) (him : im ≠ 0)
    (h : n → q → K) (X B : M) (i j : n) :
    eulerB g (fourierInner im h) X B i j = 0 ↔
      -Matrix.toBilin' g (edgeMomentum h i j) (edgeMomentum h i j) * X i j +
        2 * plusPath g h X B i j = 0 := by
  rw [eulerB_entry]
  simp [him]

theorem eulerX_zero_iff_defect_zero (g : Matrix q q K) (hg : g.IsSymm) (im : K) (him : im ≠ 0)
    (h : n → q → K) (X B : M) (i j : n) :
    eulerX g (fourierInner im h) X B i j = 0 ↔
      -Matrix.toBilin' g (edgeMomentum h i j) (edgeMomentum h i j) * B i j -
        2 * minusPath g h X B i j = 0 := by
  rw [eulerX_entry g hg]
  simp [him]

end
end YMEYM.QTDSMatrixRootBridge
