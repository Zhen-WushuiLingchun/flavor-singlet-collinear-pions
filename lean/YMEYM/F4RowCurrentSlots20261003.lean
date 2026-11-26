import YMEYM.CayleyShuffleSplits
import YMEYM.TensorGenerators275
import YMEYM.TensorWardF4285Blocks
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/f4-row-combinatorics-20261003/F4RowCurrentSlots20261003.lean`.
Original SHA-256 `161a20eeba8120d653069229a028aea480b6812fb59fa9fe0fc1c334e31f84f3`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.F4RowCurrentSlots20261003

open TensorGenerators275 TensorWardYM282 TensorWardF4285

variable {K σ : Type*} [Field K] [Fintype σ]

def currentFirst (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ)
    (x y z v : List ℕ) : K :=
  (2 * dot G (p a) (current G p e x)) *
    t8 (field G p e [a]) (field G p e y) (field G p e z) (field G p e v)

theorem currentFirst_eq_comps (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) (u : List ℕ) :
    can4 u (currentFirst G p e a) =
      ((compositions u.length 4).map fun sizes =>
        let bs := blocksOf u sizes
        (2 * dot G (p a) (current G p e (blockAt bs 0))) *
          t8 (field G p e [a]) (field G p e (blockAt bs 1))
            (field G p e (blockAt bs 2)) (field G p e (blockAt bs 3))).sum := by
  let h : List (List ℕ) → K := fun bs =>
    (2 * dot G (p a) (current G p e (blockAt bs 0))) *
      t8 (field G p e [a]) (field G p e (blockAt bs 1))
        (field G p e (blockAt bs 2)) (field G p e (blockAt bs 3))
  change _ = ((compositions u.length 4).map fun sizes => h (blocksOf u sizes)).sum
  rw [comps_sum_succ 2 u h]
  apply sum2_congr
  intro x r _ _ _
  rw [comps_sum_succ 1 r (fun bs => h (x :: bs))]
  apply sum2_congr
  intro y s _ _ _
  rw [comps_sum_succ 0 s (fun bs => h (x :: y :: bs))]
  apply sum2_congr
  intro z v _ _ hv
  exact (comps_sum_one v hv (fun bs => h (x :: y :: z :: bs))).symm

theorem currentFirst_eq_fourBlockings (G : Matrix σ σ K) (p e : ℕ → σ → K)
    (a : ℕ) (c : List ℕ) :
    ((List.range c.length).map fun r => can4 (rotateWord c r) (currentFirst G p e a)).sum =
      ((fourBlockings c).map fun bs =>
        (2 * dot G (p a) (current G p e (blockAt bs 0))) *
          t8 (field G p e [a]) (field G p e (blockAt bs 1))
            (field G p e (blockAt bs 2)) (field G p e (blockAt bs 3))).sum := by
  rw [fourBlockings_sum_eq]
  simp only [currentFirst_eq_comps, length_rotateWord]

end YMEYM.F4RowCurrentSlots20261003

