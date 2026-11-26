import YMEYM.ActualYMBlockContractions20261003
import YMEYM.ActualYMFiniteWilson20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.DiskShufflePrimitive
import YMEYM.DiskWordConvolution
import YMEYM.F4RowCutProduct20261003

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMCyclicTriple20261003.lean`.
Original SHA-256 `19d47e7be0e22eed983c8066ed9d44521932cb42df73fd9e7b12dd868526c93f`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMCyclicTriple20261003

open ActualYMWordDifferential20261003 ActualYMFiniteWilson20261003
open ActualYMWilsonTrace20261003 ActualYMVariationalTrace20261003
open ActualYMTraceComponents20261003 ActualYMBlockContractions20261003
open DiskWordConvolution DiskShufflePrimitive F4RowCutProduct20261003

variable {K : Type*} [Field K]

theorem full3_separable_fun (f g h : List ℕ → K) :
    (fun w => full3 (fun x y z => f x * g y * h z) w) = convolution f (convolution g h) := by
  funext w
  exact full3_separable f g h w

theorem T1_full3_cycle (base : ℕ → K) (c : List ℕ) (ht : wordWeight base c = 0)
    (Ak f g h : List ℕ → K) (hA : Ak [] = 0) (hf : f [] = 0) (_hg : g [] = 0) (hh : h [] = 0) :
    T1 base c Ak (fun w => full3 (fun x y z => f x * g y * h z) w) =
      T1 base c Ak (fun w => full3 (fun x y z => h x * f y * g z) w) +
      2 * T0 base c (fun w => full3 (fun x y z => covD base Ak h x * f y * g z) w) := by
  rw [full3_separable_fun, full3_separable_fun, full3_separable_fun,
    ← convolution_assoc_fun f g h]
  exact T1_cyclic base c ht Ak (convolution f g) h hA
    (by rw [convolution_nil, hf, zero_mul]) hh

theorem T0_full3_cycle (base : ℕ → K) (c : List ℕ) (ht : wordWeight base c = 0)
    (f g h : List ℕ → K) (hf : f [] = 0) (hh : h [] = 0) :
    T0 base c (fun w => full3 (fun x y z => f x * g y * h z) w) =
      T0 base c (fun w => full3 (fun x y z => h x * f y * g z) w) := by
  rw [full3_separable_fun, full3_separable_fun, ← convolution_assoc_fun f g h]
  exact T0_cyclic base c ht (convolution f g) h
    (by rw [convolution_nil, hf, zero_mul]) hh

end YMEYM.ActualYMCyclicTriple20261003

