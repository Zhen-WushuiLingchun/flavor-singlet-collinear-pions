import YMEYM.ActualF4RowWilsonInterface20261003
import YMEYM.ActualYMThirdT8Dictionary20261003
import YMEYM.F4RowInterface20261003

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMThirdRow20261003.lean`.
Original SHA-256 `8114bce8f616d46a8aec2057a83b245b424a70628c57d6668b9c636d6785f87e`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMThirdRow20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open F4RowInterface20261003 ActualYMThirdT8Dictionary20261003
open ActualF4RowWilsonInterface20261003

variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ]

theorem actual_ym_third_row {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) : G2Third G p e a b W := by
  change 2 * ymRowMoment 3 G p e a b W = rowS1 G p e a b W
  exact (actual_T1_threeSum_eq_twice_YM h).symm.trans
    (actual_T1_threeSum_eq_rowS1 G p e a b W)

end YMEYM.ActualYMThirdRow20261003

