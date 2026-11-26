import YMEYM.ActualYMCyclicTriple20261003
import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.F4RowCutProduct20261003

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMWeightedThreeCycle20261003.lean`.
Original SHA-256 `0a3d78c312ce1dd04c6bd363f4b8170df07c8f590e87af332dfb202ccc470d45`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMWeightedThreeCycle20261003

open ActualYMWordDifferential20261003 ActualYMFiniteWilson20261003
open ActualYMWilsonTrace20261003 ActualYMVariationalTrace20261003
open ActualYMTraceComponents20261003 ActualYMCyclicTriple20261003
open ActualYMRawDifferential20261003 F4RowCutProduct20261003

variable {K : Type*} [Field K]

theorem T1_full3_cycle_sum (base : ℕ → K) (c : List ℕ) (ht : wordWeight base c = 0)
    (Ak f g h : List ℕ → K) (hA : Ak [] = 0) (hf : f [] = 0) (hg : g [] = 0) (hh : h [] = 0) :
    T1 base c Ak (fun w => full3 (fun x y z => f x * g y * h z) w) +
      T1 base c Ak (fun w => full3 (fun x y z => g x * h y * f z) w) +
      T1 base c Ak (fun w => full3 (fun x y z => h x * f y * g z) w) =
      3 * T1 base c Ak (fun w => full3 (fun x y z => f x * g y * h z) w) +
      4 * T0 base c (fun w => full3 (fun x y z => covD base Ak f x * g y * h z) w) +
      2 * T0 base c (fun w => full3 (fun x y z => f x * covD base Ak g y * h z) w) := by
  have h1 := T1_full3_cycle base c ht Ak g h f hA hg hh hf
  have h2 := T1_full3_cycle base c ht Ak h f g hA hh hf hg
  rw [T0_full3_cycle base c ht (covD base Ak g) h f (covD_nil _ _ _) hf] at h2
  linear_combination 2 * h1 + h2

end YMEYM.ActualYMWeightedThreeCycle20261003

