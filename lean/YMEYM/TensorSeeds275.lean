import YMEYM.TensorGenerators275

/-! Declaration-level pruned copy (声明级裁剪副本).
Original path `formal/continuations/tensor-generators-275/TensorSeeds275.lean`.
Original SHA-256 `0159e7b451691a1b3387f50a122e3fd8eb9461dc9da50fe8b6ea1448f32cff19`. -/

set_option autoImplicit false

namespace YMEYM.TensorSeeds275

open Matrix YMEYM.TensorGenerators275

variable {K σ : Type*} [Field K] [Fintype σ]

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/tensor-generators-275/TensorSeeds275.lean`.
Original SHA-256 `0159e7b451691a1b3387f50a122e3fd8eb9461dc9da50fe8b6ea1448f32cff19`. -/

theorem compositions_eq_nil_of_lt {n k : ℕ} (h : n < k) : compositions n k = [] := by
  match k, h with
  | 0, _ => rfl
  | 1, h =>
    have hn : n = 0 := by omega
    subst hn
    rfl
  | k + 2, h =>
    rw [compositions, show n + 1 - (k + 2) = 0 by omega]
    rfl

theorem fourBlockings_eq_nil {order : List ℕ} (h : order.length < 4) : fourBlockings order = [] := by
  simp [fourBlockings, compositions_eq_nil_of_lt h]

end YMEYM.TensorSeeds275
