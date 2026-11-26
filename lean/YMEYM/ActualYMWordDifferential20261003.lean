import YMEYM.ActualYMCovariant20261003
import YMEYM.RootVectorInsertion20261002
import YMEYM.CayleyRowIdentity
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.DiskWordConvolution
import YMEYM.TensorGenerators275
import YMEYM.TensorWardF4285Field
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMWordDifferential20261003.lean`.
Original SHA-256 `31e497f03cee49b6024a8e33de242fcee148548c77df37f935f8f4d986389305`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMWordDifferential20261003

open TensorGenerators275 TensorWardYM282 TensorWardF4285
open RootVectorInsertion20261002 CayleyRowIdentity DiskShufflePrimitive DiskWordConvolution

section Algebra

variable {K α : Type*} [CommRing K]

def wordWeight (wt : α → K) (w : List α) : K := (w.map wt).sum

theorem wordWeight_append (wt : α → K) (u v : List α) :
    wordWeight wt (u ++ v) = wordWeight wt u + wordWeight wt v := by
  simp [wordWeight]

def wordDeriv (wt : α → K) (f : List α → K) (w : List α) : K :=
  wordWeight wt w * f w

theorem partial_add (wt : α → K) (f g : List α → K) (w : List α) :
    wordDeriv wt (fun u => f u + g u) w = wordDeriv wt f w + wordDeriv wt g w := by
  unfold wordDeriv
  ring

theorem partial_sub (wt : α → K) (f g : List α → K) (w : List α) :
    wordDeriv wt (fun u => f u - g u) w = wordDeriv wt f w - wordDeriv wt g w := by
  unfold wordDeriv
  ring

theorem partial_partial (wt vt : α → K) (f : List α → K) (w : List α) :
    wordDeriv wt (wordDeriv vt f) w = wordDeriv vt (wordDeriv wt f) w := by
  unfold wordDeriv
  ring

theorem partial_convolution (wt : α → K) (f g : List α → K) (w : List α) :
    wordDeriv wt (convolution f g) w =
      convolution (wordDeriv wt f) g w + convolution f (wordDeriv wt g) w := by
  unfold wordDeriv convolution cutSum
  rw [← List.sum_map_mul_left, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro xy hxy
  have h := mem_cuts.mp hxy
  rw [← h, wordWeight_append]
  ring

theorem commutator_add_right (f g h : List α → K) (w : List α) :
    DiskWordConvolution.commutator f (fun u => g u + h u) w = DiskWordConvolution.commutator f g w + DiskWordConvolution.commutator f h w := by
  simp only [DiskWordConvolution.commutator, convolution_add_left, convolution_add_right]
  abel

theorem commutator_sub_left (f g h : List α → K) (w : List α) :
    DiskWordConvolution.commutator (fun u => f u - g u) h w = DiskWordConvolution.commutator f h w - DiskWordConvolution.commutator g h w := by
  simp only [DiskWordConvolution.commutator, convolution_sub_left, convolution_sub_right]
  abel

theorem commutator_sub_right (f g h : List α → K) (w : List α) :
    DiskWordConvolution.commutator f (fun u => g u - h u) w = DiskWordConvolution.commutator f g w - DiskWordConvolution.commutator f h w := by
  simp only [DiskWordConvolution.commutator, convolution_sub_left, convolution_sub_right]
  abel

theorem commutator_skew (f g : List α → K) (w : List α) :
    DiskWordConvolution.commutator f g w = -DiskWordConvolution.commutator g f w := by
  unfold DiskWordConvolution.commutator
  abel

theorem commutator_fun (f g : List α → K) :
    DiskWordConvolution.commutator f g =
      (fun u => convolution f g u - convolution g f u) := rfl

theorem commutator_convolution (A f g : List α → K) (w : List α) :
    DiskWordConvolution.commutator A (convolution f g) w =
      convolution (DiskWordConvolution.commutator A f) g w +
        convolution f (DiskWordConvolution.commutator A g) w := by
  rw [commutator_fun A f, commutator_fun A g]
  simp only [DiskWordConvolution.commutator, convolution_sub_left,
    convolution_sub_right, convolution_assoc]
  abel

theorem commutator_jacobi_rearranged (A B f : List α → K) (w : List α) :
    DiskWordConvolution.commutator A (DiskWordConvolution.commutator B f) w -
      DiskWordConvolution.commutator B (DiskWordConvolution.commutator A f) w =
        DiskWordConvolution.commutator (DiskWordConvolution.commutator A B) f w := by
  rw [commutator_fun B f, commutator_fun A f, commutator_fun A B]
  simp only [DiskWordConvolution.commutator, convolution_sub_left,
    convolution_sub_right, convolution_assoc]
  abel

theorem commutator_jacobi (f g h : List α → K) (w : List α) :
    DiskWordConvolution.commutator f (DiskWordConvolution.commutator g h) w + DiskWordConvolution.commutator g (DiskWordConvolution.commutator h f) w +
      DiskWordConvolution.commutator h (DiskWordConvolution.commutator f g) w = 0 := by
  change DiskWordConvolution.commutator f (fun u => convolution g h u - convolution h g u) w +
    DiskWordConvolution.commutator g (fun u => convolution h f u - convolution f h u) w +
    DiskWordConvolution.commutator h (fun u => convolution f g u - convolution g f u) w = 0
  simp only [DiskWordConvolution.commutator, convolution_sub_left, convolution_sub_right, convolution_assoc]
  abel

theorem partial_commutator (wt : α → K) (f g : List α → K) (w : List α) :
    wordDeriv wt (DiskWordConvolution.commutator f g) w =
      DiskWordConvolution.commutator (wordDeriv wt f) g w + DiskWordConvolution.commutator f (wordDeriv wt g) w := by
  change wordDeriv wt (fun u => convolution f g u - convolution g f u) w = _
  simp only [DiskWordConvolution.commutator, partial_sub, partial_convolution]
  abel

def covD (wt : α → K) (A f : List α → K) (w : List α) : K :=
  wordDeriv wt f w - DiskWordConvolution.commutator A f w

theorem covD_fun (wt : α → K) (A f : List α → K) :
    covD wt A f = (fun u => wordDeriv wt f u - DiskWordConvolution.commutator A f u) := rfl

theorem covD_convolution (wt : α → K) (A f g : List α → K) (w : List α) :
    covD wt A (convolution f g) w =
      convolution (covD wt A f) g w + convolution f (covD wt A g) w := by
  rw [covD_fun wt A f, covD_fun wt A g]
  simp only [covD, partial_convolution, commutator_convolution,
    convolution_sub_left, convolution_sub_right]
  abel

def curvature (wt vt : α → K) (A B : List α → K) (w : List α) : K :=
  wordDeriv wt B w - wordDeriv vt A w - DiskWordConvolution.commutator A B w

theorem curvature_fun (wt vt : α → K) (A B : List α → K) :
    curvature wt vt A B = (fun u => wordDeriv wt B u - wordDeriv vt A u -
      DiskWordConvolution.commutator A B u) := rfl

theorem curvature_skew (wt vt : α → K) (A B : List α → K) (w : List α) :
    curvature wt vt A B w = -curvature vt wt B A w := by
  unfold curvature
  rw [commutator_skew A B]
  abel

theorem covD_commutator (wt vt : α → K) (A B f : List α → K) (w : List α) :
    covD wt A (covD vt B f) w - covD vt B (covD wt A f) w =
      -DiskWordConvolution.commutator (curvature wt vt A B) f w := by
  rw [covD_fun vt B f, covD_fun wt A f, curvature_fun wt vt A B]
  simp only [covD, partial_sub, partial_commutator, commutator_sub_right,
    commutator_sub_left, partial_partial wt vt]
  have hj := commutator_jacobi_rearranged A B f w
  linear_combination hj

theorem bianchi (wt vt ut : α → K) (A B C : List α → K) (w : List α) :
    covD wt A (curvature vt ut B C) w +
      covD vt B (curvature ut wt C A) w +
      covD ut C (curvature wt vt A B) w = 0 := by
  rw [curvature_fun vt ut B C, curvature_fun ut wt C A, curvature_fun wt vt A B]
  simp only [covD, partial_sub, partial_commutator,
    commutator_sub_right, partial_partial wt vt, partial_partial wt ut,
    partial_partial vt ut]
  have hj := commutator_jacobi A B C w
  have h1 := commutator_skew (wordDeriv vt C) A w
  have h3 := commutator_skew (wordDeriv ut A) B w
  have h5 := commutator_skew (wordDeriv wt B) C w
  linear_combination hj - h1 - h3 - h5

end Algebra

section Actual

variable {K σ : Type*} [Field K] [Fintype σ]

omit [Fintype σ] in
/-- Coordinate derivative is exactly the component-275 word momentum operation. -/
theorem partial_coordinate (p : ℕ → σ → K) (μ : σ) (f : List ℕ → K) :
    wordDeriv (fun i => p i μ) f = momentumComponent p μ f := by
  funext w
  unfold wordDeriv wordWeight momentumComponent mom
  rw [list_sum_apply, List.map_map]
  rfl

omit [Fintype σ] in
/-- The concrete curvature is exactly the raw field built from any connection
whose empty-word current vanishes. -/
theorem curvature_fieldRawWith (p : ℕ → σ → K) (J : List ℕ → σ → K)
    (hJ : J [] = 0) (μ ν : σ) (w : List ℕ) :
    curvature (fun i => p i μ) (fun i => p i ν)
      (fun u => J u μ) (fun u => J u ν) w = fieldRawWith p J w μ ν := by
  rw [curvature, partial_coordinate, partial_coordinate,
    commutator_splits2 (fun u => J u μ) (fun u => J u ν)
      (congrFun hJ μ) (congrFun hJ ν)]
  simp only [momentumComponent, fieldRawWith, wedge, Matrix.sub_apply,
    Matrix.vecMulVec_apply, sum2, list_sum_matrix_apply, List.map_map, Function.comp_def]
  have hsum : ((splits2 w).map fun xy => J xy.1 μ * J xy.2 ν - J xy.1 ν * J xy.2 μ).sum =
      ((splits2 w).map fun xy => J xy.1 μ * J xy.2 ν - J xy.2 μ * J xy.1 ν).sum := by
    congr 1
    apply List.map_congr_left
    intro xy _
    ring
  rw [hsum]
  ring

end Actual

end YMEYM.ActualYMWordDifferential20261003

