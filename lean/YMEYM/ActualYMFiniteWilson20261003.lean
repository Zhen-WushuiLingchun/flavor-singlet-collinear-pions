import YMEYM.ActualYMTwistedDerivative20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.DiskWordConvolution

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMFiniteWilson20261003.lean`.
Original SHA-256 `b01c68e6b880c43184769c8dfc361dbd86ddb01ef7a6c1cbd67d948eca47ed95`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMFiniteWilson20261003

open TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMTwistedDerivative20261003
open DiskShufflePrimitive DiskWordConvolution

variable {K : Type*} [Field K]

theorem wordDeriv_smul (wt : ℕ → K) (s : K) (f : List ℕ → K) (w : List ℕ) :
    wordDeriv wt (fun u => s * f u) w = s * wordDeriv wt f w := by
  unfold wordDeriv
  ring

theorem wordWeight_smul (wt : ℕ → K) (s : K) (w : List ℕ) :
    wordWeight (fun i => s * wt i) w = s * wordWeight wt w := by
  unfold wordWeight
  rw [← List.sum_map_mul_left]

theorem convolution_smul_right_fun (f g : List ℕ → K) (s : K) :
    convolution f (fun w => s * g w) = (fun w => s * convolution f g w) := by
  funext w
  exact convolution_smul_right s f g w

theorem convolution_smul_left_fun (f g : List ℕ → K) (s : K) :
    convolution (fun w => s * f w) g = (fun w => s * convolution f g w) := by
  funext w
  exact convolution_smul_left s f g w

theorem convolution_add_left_fun (f g h : List ℕ → K) :
    convolution (fun w => f w + g w) h =
      (fun w => convolution f h w + convolution g h w) := by
  funext w
  exact convolution_add_left f g h w

theorem convolution_add_right_fun (f g h : List ℕ → K) :
    convolution f (fun w => g w + h w) =
      (fun w => convolution f g w + convolution f h w) := by
  funext w
  exact convolution_add_right f g h w

theorem convolution_sub_left_fun (f g h : List ℕ → K) :
    convolution (fun w => f w - g w) h =
      (fun w => convolution f h w - convolution g h w) := by
  funext w
  exact convolution_sub_left f g h w

theorem convolution_sub_right_fun (f g h : List ℕ → K) :
    convolution f (fun w => g w - h w) =
      (fun w => convolution f g w - convolution f h w) := by
  funext w
  exact convolution_sub_right f g h w

theorem convolution_assoc_fun (f g h : List ℕ → K) :
    convolution (convolution f g) h = convolution f (convolution g h) := by
  funext w
  exact convolution_assoc f g h w

theorem wordDeriv_add_fun (wt : ℕ → K) (f g : List ℕ → K) :
    wordDeriv wt (fun w => f w + g w) =
      (fun w => wordDeriv wt f w + wordDeriv wt g w) := by
  funext w
  exact partial_add wt f g w

theorem wordDeriv_sub_fun (wt : ℕ → K) (f g : List ℕ → K) :
    wordDeriv wt (fun w => f w - g w) =
      (fun w => wordDeriv wt f w - wordDeriv wt g w) := by
  funext w
  exact partial_sub wt f g w

theorem wordDeriv_smul_fun (wt : ℕ → K) (s : K) (f : List ℕ → K) :
    wordDeriv wt (fun w => s * f w) = (fun w => s * wordDeriv wt f w) := by
  funext w
  exact wordDeriv_smul wt s f w

theorem wordDeriv_convolution_fun (wt : ℕ → K) (f g : List ℕ → K) :
    wordDeriv wt (convolution f g) =
      (fun w => convolution (wordDeriv wt f) g w + convolution f (wordDeriv wt g) w) := by
  funext w
  exact partial_convolution wt f g w

theorem wordDeriv_commute_fun (wt vt : ℕ → K) (f : List ℕ → K) :
    wordDeriv wt (wordDeriv vt f) = wordDeriv vt (wordDeriv wt f) := by
  funext w
  exact partial_partial wt vt f w

def U1 (A : List ℕ → K) : List ℕ → K := fun w => 2 * A w

def U2 (wt : ℕ → K) (A : List ℕ → K) : List ℕ → K :=
  fun w => 2 * wordDeriv wt A w + 2 * convolution A A w

theorem U1_fun (A : List ℕ → K) : U1 A = (fun w => 2 * A w) := rfl

theorem U2_fun (wt : ℕ → K) (A : List ℕ → K) :
    U2 wt A = (fun w => 2 * wordDeriv wt A w + 2 * convolution A A w) := rfl

section Cubic

variable [CharZero K]

def U3 (wt : ℕ → K) (A : List ℕ → K) : List ℕ → K :=
  fun w => (4 / 3) * wordDeriv wt (wordDeriv wt A) w +
    (8 / 3) * convolution (wordDeriv wt A) A w +
    (4 / 3) * convolution A (wordDeriv wt A) w +
    (4 / 3) * convolution A (convolution A A) w

omit [CharZero K] in
theorem U3_fun (wt : ℕ → K) (A : List ℕ → K) :
    U3 wt A = (fun w => (4 / 3) * wordDeriv wt (wordDeriv wt A) w +
      (8 / 3) * convolution (wordDeriv wt A) A w +
      (4 / 3) * convolution A (wordDeriv wt A) w +
      (4 / 3) * convolution A (convolution A A) w) := rfl

end Cubic

end YMEYM.ActualYMFiniteWilson20261003

