import YMEYM.TensorGenerators275
import YMEYM.SepwordGapDictionary283

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/strict-divider-independence-20261003/StrictDividerKinematics20261003.lean`.
Original SHA-256 `e40e7096d14d2ac4d9c4c02c652be73fff13e14de255e2b6fa8c3e31780e3e19`. -/

set_option autoImplicit false

namespace YMEYM.StrictDividerKinematics20261003

open YMEYM.TensorGenerators275 YMEYM.SepwordGapDictionary283

variable {K σ : Type*} [Field K] [Fintype σ]

def GapSeparatedRegular (G : Matrix σ σ K) (p : ℕ → σ → K) (h : ℕ) : Prop :=
  ∀ (left : Bool) (i j : ℕ), 1 ≤ i → i < j → j ≤ h →
    ∀ (r : ℕ) (v : List ℕ), v <:+: (gapWord h left i j).rotate r →
      2 ≤ v.length → v.length ≤ h → dot G (mom p v) (mom p v) ≠ 0

variable [CharZero K]

end YMEYM.StrictDividerKinematics20261003

