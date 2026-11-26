import YMEYM.F4RowWord20261003
import YMEYM.CayleyRowIdentity
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskLeadingShuffle
import YMEYM.RootVectorInsertion20261002
import YMEYM.TensorGenerators275
import YMEYM.TensorWardF4285Blocks
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/f4-row-combinatorics-20261003/F4RowCutProduct20261003.lean`.
Original SHA-256 `521dcf155698706f9c2a4b060924cf3303cbc64caca5f25e6a6bbb8faa54bb1b`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.F4RowCutProduct20261003

open CayleyRowIdentity DiskWeightedInsertion F4RowWord20261003
open TensorGenerators275 RootVectorInsertion20261002 TensorWardYM282 TensorWardF4285

section Generic

variable {α K : Type*} [CommRing K]

def full3 (H : List α → List α → List α → K) (w : List α) : K :=
  cutSum (fun x r => cutSum (H x) r) w

def full4 (H : List α → List α → List α → List α → K) (w : List α) : K :=
  cutSum (fun x r => full3 (H x) r) w

theorem cutSum_congr (H H' : List α → List α → K) (W : List α)
    (h : ∀ x y, H x y = H' x y) : cutSum H W = cutSum H' W := by
  congr 1
  funext x y
  exact h x y

theorem full3_add (H H' : List α → List α → List α → K) (W : List α) :
    full3 (fun x y z => H x y z + H' x y z) W = full3 H W + full3 H' W := by
  simp only [full3, cutSum_add]

end Generic

section Positive

variable {K : Type*} [CommRing K]

theorem cutSum_eq_sum2 (H : List ℕ → List ℕ → K) (W : List ℕ)
    (hL : ∀ v, H [] v = 0) (hR : ∀ u, H u [] = 0) :
    cutSum H W = sum2 W H := by
  by_cases hw : W = []
  · subst W
    simp [cutSum, cuts_nil, sum2_nil, hL]
  · unfold cutSum sum2
    rw [DiskLeadingShuffle.cuts_eq_decomp W hw, ← splits2_eq_decomp2]
    simp [hL, hR]

theorem full3_eq_sum3 (H : List ℕ → List ℕ → List ℕ → K) (W : List ℕ)
    (h1 : ∀ y z, H [] y z = 0) (h2 : ∀ x z, H x [] z = 0) (h3 : ∀ x y, H x y [] = 0) :
    full3 H W = sum3 W H := by
  unfold full3
  rw [cutSum_eq_sum2]
  · rw [sum3_eq]
    apply sum2_congr
    intro x r _ _ _
    exact cutSum_eq_sum2 (H x) r (h2 x) (h3 x)
  · intro r
    simp [cutSum, h1]
  · intro x
    simp [cutSum, cuts_nil, h2]

theorem full4_eq_can4 (H : List ℕ → List ℕ → List ℕ → List ℕ → K) (W : List ℕ)
    (h1 : ∀ y z v, H [] y z v = 0) (h2 : ∀ x z v, H x [] z v = 0)
    (h3 : ∀ x y v, H x y [] v = 0) (h4 : ∀ x y z, H x y z [] = 0) :
    full4 H W = can4 W H := by
  unfold full4 can4
  rw [cutSum_eq_sum2]
  · apply sum2_congr
    intro x r _ _ _
    rw [full3_eq_sum3 (H x) r (h2 x) (h3 x) (h4 x), sum3_eq]
  · intro r
    simp [full3, cutSum, h1]
  · intro x
    simp [full3, cutSum, cuts_nil, h2]

theorem rot_sum3_cycle (c : List ℕ) (H : List ℕ → List ℕ → List ℕ → K) :
    ((List.range c.length).map fun r => sum3 (rotateWord c r) H).sum =
      ((List.range c.length).map fun r => sum3 (rotateWord c r) fun x y z => H z x y).sum := by
  simp only [sum3_eq]
  rw [rot_sum2_swap c (fun x r => sum2 r (H x))]
  congr 1
  apply List.map_congr_left
  intro r _
  exact sum2_assoc (rotateWord c r) (fun x y z => H z x y)

theorem rot_sum3_cycle_twice (c : List ℕ) (H : List ℕ → List ℕ → List ℕ → K) :
    ((List.range c.length).map fun r => sum3 (rotateWord c r) H).sum =
      ((List.range c.length).map fun r => sum3 (rotateWord c r) fun x y z => H y z x).sum := by
  exact (rot_sum3_cycle c H).trans (rot_sum3_cycle c (fun x y z => H z x y))

end Positive

end YMEYM.F4RowCutProduct20261003

