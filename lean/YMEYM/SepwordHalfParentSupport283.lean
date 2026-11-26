import Mathlib

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/sepword-half-parent-cut-283-20261002/SepwordHalfParentSupport283.lean`.
Original SHA-256 `fce202fe354c5a687e516ea48c9885375889a99eed9757b2bcdcb4f56155dec3`. -/

set_option autoImplicit false

namespace YMEYM.SepwordHalfParentSupport283

theorem map_range'_constant (f : ℕ → Bool) (s n : ℕ) (b : Bool)
    (h : ∀ x ∈ List.range' s n, f x = b) :
    (List.range' s n).map f = List.replicate n b := by
  calc
    _ = (List.range' s n).map (fun _ => b) := by
      apply List.map_congr_left
      exact h
    _ = _ := by simp

end YMEYM.SepwordHalfParentSupport283

