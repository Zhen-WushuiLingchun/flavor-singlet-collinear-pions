import Mathlib

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/root-e1-sewing-20261002/RootE1Sewing20261002.lean`.
Original SHA-256 `ee9f744db03ecad5ddd138c2669cdb448cfcaa37ae351b3c7b93c8f16a72099d`. -/

set_option autoImplicit false

namespace YMEYM.RootE1Sewing20261002

noncomputable section

variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ]

def lowerOrder (right : Bool) (W : List ℕ) (parent node i : ℕ) : List ℕ :=
  (if right then [node] else []) ++ W.take i ++ [parent] ++ W.drop i
    ++ (if right then [] else [node])

section Sewing

variable {V : Type*} [AddCommGroup V] [Module K V]

end Sewing

end

end YMEYM.RootE1Sewing20261002

