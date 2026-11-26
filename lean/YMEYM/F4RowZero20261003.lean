import YMEYM.F4RowCutProduct20261003
import YMEYM.F4RowInterface20261003
import YMEYM.TensorGenerators275
import YMEYM.TensorWardF4285Blocks
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/f4-row-combinatorics-20261003/F4RowZero20261003.lean`.
Original SHA-256 `b55fa7a8862d1279fdb890f8551d83fb7b27328dd6a4755931227afbf0f6d0f0`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.F4RowZero20261003

open CayleyRowIdentity DiskWeightedInsertion F4RowWord20261003 F4RowCutProduct20261003
open TensorGenerators275 RootVectorInsertion20261002 TensorWardYM282 TensorWardF4285
open F4RowInterface20261003

variable {K σ : Type*} [Field K] [Fintype σ]

theorem field_nil (G : Matrix σ σ K) (p e : ℕ → σ → K) : field G p e [] = 0 := by
  simp [field, fieldRaw, mom, current_nil, splits2, wedge]

theorem threeSum_eq_full3 (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) (w : List ℕ) :
    threeSum G p e a w =
      full3 (fun x y z => t8 (field G p e [a]) (field G p e x) (field G p e y) (field G p e z)) w := by
  rw [full3_eq_sum3]
  · unfold threeSum
    let h : List (List ℕ) → K := fun bs =>
      t8 (field G p e [a]) (field G p e (bs.getD 0 []))
        (field G p e (bs.getD 1 [])) (field G p e (bs.getD 2 []))
    change ((compositions w.length 3).map fun c => h (blocksOf w c)).sum = _
    rw [comps_sum_succ 1 w h, sum3_eq]
    apply sum2_congr
    intro x r _ _ _
    rw [comps_sum_succ 0 r (fun bs => h (x :: bs))]
    apply sum2_congr
    intro y z _ _ hz
    exact comps_sum_one z hz (fun bs => h (x :: y :: bs))
  · intro y z
    rw [field_nil]
    exact t8_multilinear.zero2 _ _ _
  · intro x z
    rw [field_nil]
    exact t8_multilinear.zero3 _ _ _
  · intro x y
    rw [field_nil]
    exact t8_multilinear.zero4 _ _ _

theorem full3_slot1_eq_sum3 (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) (w : List ℕ) :
    full3 (fun x y z => t8 (field G p e [a]) (field G p e x) (field G p e y) (field G p e z)) w = sum3 w (fun x y z => t8 (field G p e [a]) (field G p e x) (field G p e y) (field G p e z)) := by
  apply full3_eq_sum3
  · intros
    rw [field_nil]
    exact t8_multilinear.zero2 _ _ _
  · intros
    rw [field_nil]
    exact t8_multilinear.zero3 _ _ _
  · intros
    rw [field_nil]
    exact t8_multilinear.zero4 _ _ _

end YMEYM.F4RowZero20261003

