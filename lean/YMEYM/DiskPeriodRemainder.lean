import YMEYM.DiskPeriodElimination
import YMEYM.DiskContactBoundary

/-! The two remainders in the actual 073 last-column recurrence share one
leading-current boundary object on an anchored, distinct-letter row. -/
set_option autoImplicit false
namespace YMEYM.DiskPeriodRemainder

open DiskPeriodBG DiskKernelRows DiskLeadingInsertion
open DiskPeriodElimination DiskContactBoundary

variable {K : Type*} [Field K]

/-- This is an equality of the actual finite KLT contractions, rather than
an assumption about their rational or polynomial behavior. -/
theorem contactKLT_eq_boundaryKLT (s : ℕ → ℕ → K) (x : ℕ)
    (U D : List ℕ) (hU : 1 ∉ U) :
    contactKLT s x U D = boundaryKLT s x U D := by
  unfold contactKLT boundaryKLT
  congr 1
  apply List.map_congr_left
  intro C _
  rw [rightContact_eq_cubicBoundary s x U C hU]

/-- The corrected-current contraction subtracts the same explicit boundary
at each matching last-letter elimination. -/
theorem correctionKLT_snoc_boundary (s : ℕ → ℕ → K) (U D : List ℕ) (b x : ℕ)
    (hd : (D ++ [x]).Nodup) (h1 : 1 ∉ D ++ [x])
    (hU : 1 ∉ U) (hr : Regular s (1 :: (U ++ [b]))) :
    correctionKLT s (U ++ [b]) (D ++ [x]) =
      if b = x then correctionKLT s U D - boundaryKLT s x U D else 0 := by
  rw [correctionKLT_snoc s U D b x hd h1 hr,
    contactKLT_eq_boundaryKLT s x U D hU]

/-- Exact all-length period recurrence with a single boundary construction.
The two boundary terms have different external labels, x and n-1. Their
polynomial cancellation is a further mathematical obligation. -/
theorem P2BG_last_column_boundary (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (U D : List ℕ) (b x : ℕ)
    (hβ : U ++ [b] ∈ columns n) (hδ : D ++ [x] ∈ columns n)
    (hr : Regular s (1 :: (U ++ [b]))) :
    P2BG n s (U ++ [b]) (D ++ [x]) =
      (if b = x then correctionKLT s U D - boundaryKLT s x U D else 0) -
        boundaryKLT s (n - 1) (U ++ [b]) (D ++ [x]) := by
  have hU : 1 ∉ U := by
    intro h
    have hb : 1 ∈ U ++ [b] := List.mem_append_left _ h
    have hm := (List.mem_permutations'.mp hβ).mem_iff.mp hb
    have hrange := List.mem_range'_1.mp hm
    omega
  rw [P2BG_last_column s n hn U D b x hβ hδ hr,
    contactKLT_eq_boundaryKLT s x U D hU]

end YMEYM.DiskPeriodRemainder
