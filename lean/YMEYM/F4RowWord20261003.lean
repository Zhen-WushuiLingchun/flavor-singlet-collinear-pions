import YMEYM.F4RowInterface20261003
import YMEYM.RootVectorInsertion20261002
import YMEYM.TensorWardF4285Blocks
import YMEYM.CayleyRowIdentity

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/f4-row-combinatorics-20261003/F4RowWord20261003.lean`.
Original SHA-256 `c8d92a84c39bc700227b48d61de78a0869313fd083e4b0a32012a1f4726078d4`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.F4RowWord20261003

open CayleyRowIdentity DiskWeightedInsertion TensorGenerators275
open RootVectorInsertion20261002 TensorWardF4285

section Generic

variable {α K : Type*} [CommRing K]

theorem cutSum_add (H H' : List α → List α → K) (W : List α) :
    cutSum (fun x y => H x y + H' x y) W = cutSum H W + cutSum H' W := by
  simp [cutSum, List.sum_map_add]

theorem cutSum_smul (r : K) (H : List α → List α → K) (W : List α) :
    cutSum (fun x y => r * H x y) W = r * cutSum H W := by
  simp [cutSum, List.sum_map_mul_left]

end Generic

section NaturalWords

end NaturalWords

end YMEYM.F4RowWord20261003

