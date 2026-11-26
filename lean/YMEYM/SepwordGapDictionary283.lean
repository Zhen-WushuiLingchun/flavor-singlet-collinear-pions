import Mathlib

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/sepword-half-parent-cut-283-20261002/SepwordGapDictionary283.lean`.
Original SHA-256 `0d416424f4aa2df6392576776b360960aedc1e2f386338d805e8080558dcc679`. -/

set_option autoImplicit false

namespace YMEYM.SepwordGapDictionary283

def gapWord (r : ℕ) (left : Bool) (p q : ℕ) : List ℕ :=
  List.range' 1 p ++ [if left then r + 2 else r + 1] ++
    List.range' (p + 1) (q - p) ++ [if left then r + 1 else r + 2] ++
    List.range' (q + 1) (r - q)

theorem mem_range'_iff (s n x : ℕ) : x ∈ List.range' s n ↔ s ≤ x ∧ x < s + n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [Nat.one_mul] at h
    omega
  · rintro ⟨hs, hn⟩
    exact ⟨x - s, by omega, by simp; omega⟩

end YMEYM.SepwordGapDictionary283

