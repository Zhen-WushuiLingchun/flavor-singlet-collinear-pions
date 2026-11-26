import YMEYM.DiskPeriodElimination
import YMEYM.DiskLeadingDuality

/-! A finite, actual leading-current contraction for every nonempty first-word
cut of the 051 boundary. This is only a reindexing of the literal BG/KLT sum;
its polynomiality is the remaining mathematical problem. -/
set_option autoImplicit false
namespace YMEYM.DiskTwoCurrentKLT

open DiskPeriodBG DiskPeriodElimination DiskCorrectionCollapse
open DiskLeadingDuality

variable {K : Type*} [Field K]

/-- The KLT contraction of two actual leading BG currents at a fixed first-word
cut `E ++ V`. Its second word is split at every nonempty deconcatenation. -/
def twoCurrentKLT (s : ℕ → ℕ → K) (E V δ : List ℕ) : K :=
  (δ.permutations'.map fun γ =>
    ((decomp2 (1 :: γ)).map fun q =>
      (phi s E q.1).1 * (phi s V q.2).1 * Srec s γ δ).sum).sum

/-- Exact boundary decomposition, before any rational-function cancellation.
The external momentum factor is `kdot`, with no additional `1/2` or sign. -/
theorem boundaryKLT_eq_sum_twoCurrentKLT (s : ℕ → ℕ → K)
    (x : ℕ) (β δ : List ℕ) :
    boundaryKLT s x β δ =
      ((decomp2 (1 :: β)).map fun p =>
        kdot s p.2 [x] * twoCurrentKLT s p.1 p.2 δ).sum := by
  unfold boundaryKLT cubicBoundary twoCurrentKLT
  calc
    _ = (δ.permutations'.map fun γ =>
        ((decomp2 (1 :: β)).map fun p =>
          ((decomp2 (1 :: γ)).map fun q =>
            kdot s p.2 [x] * (phi s p.1 q.1).1 *
              (phi s p.2 q.2).1).sum * Srec s γ δ).sum).sum := by
        congr 1
        apply List.map_congr_left
        intro γ _
        rw [← List.sum_map_mul_right]
    _ = _ := by
        rw [double_sum_swap]
        congr 1
        apply List.map_congr_left
        intro p _
        rw [← List.sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro γ _
        rw [← List.sum_map_mul_right, ← List.sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro q _
        ring

end YMEYM.DiskTwoCurrentKLT
