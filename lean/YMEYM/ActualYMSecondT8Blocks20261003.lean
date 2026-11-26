import YMEYM.ActualYMT8Dictionary20261003
import YMEYM.F4RowZero20261003
import YMEYM.F4RowCutProduct20261003
import YMEYM.F4RowInterface20261003
import YMEYM.TensorGenerators275
import YMEYM.TensorSpecialization281Rel
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/actual-ym-second-row-20261003/ActualYMSecondT8Blocks20261003.lean`.
Original SHA-256 `be97ce4fa7ec4d7c62819c0afaf75dcd53fe78f1c29f23ea8aa73694ad58e308`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMSecondT8Blocks20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285 CayleyRowIdentity
open F4RowInterface20261003 F4RowZero20261003 F4RowCutProduct20261003
open ActualYMT8Dictionary20261003

section Generic

variable {K : Type*} [CommRing K]

def cyclic3 (c : List ℕ) (H : List ℕ → List ℕ → List ℕ → K) : K :=
  ((List.range c.length).map fun r => sum3 (rotateWord c r) H).sum

theorem cyclic3_congr (c : List ℕ) (H H' : List ℕ → List ℕ → List ℕ → K)
    (hh : ∀ x y z, H x y z = H' x y z) : cyclic3 c H = cyclic3 c H' := by
  have he : H = H' := by funext x y z; exact hh x y z
  rw [he]

theorem cyclic3_add (c : List ℕ) (H H' : List ℕ → List ℕ → List ℕ → K) :
    cyclic3 c (fun x y z => H x y z + H' x y z) = cyclic3 c H + cyclic3 c H' := by
  simp only [cyclic3, sum3_add, List.sum_map_add]

theorem cyclic3_smul (c : List ℕ) (s : K) (H : List ℕ → List ℕ → List ℕ → K) :
    cyclic3 c (fun x y z => s * H x y z) = s * cyclic3 c H := by
  simp only [cyclic3, sum3, List.sum_map_mul_left]

theorem cyclic3_rotate (c : List ℕ) (H : List ℕ → List ℕ → List ℕ → K) :
    cyclic3 c (fun x y z => H z x y) = cyclic3 c H := (rot_sum3_cycle c H).symm

theorem cyclic3_rotate_twice (c : List ℕ) (H : List ℕ → List ℕ → List ℕ → K) :
    cyclic3 c (fun x y z => H y z x) = cyclic3 c H := (rot_sum3_cycle_twice c H).symm

theorem cyclic3_six_orders (c : List ℕ) (H : List ℕ → List ℕ → List ℕ → K) :
    cyclic3 c (fun x y z => H x y z + H x z y + H y x z +
      H y z x + H z x y + H z y x) =
        3 * cyclic3 c H + 3 * cyclic3 c (fun x y z => H x z y) := by
  simp only [cyclic3_add]
  rw [cyclic3_rotate_twice c H, cyclic3_rotate c H,
    cyclic3_rotate c (fun x y z => H x z y), cyclic3_rotate_twice c (fun x y z => H x z y)]
  ring

theorem cyclic3_three_orders (c : List ℕ) (H : List ℕ → List ℕ → List ℕ → K) :
    cyclic3 c (fun x y z => H x y z + H y z x + H z x y) = 3 * cyclic3 c H := by
  simp only [cyclic3_add, cyclic3_rotate]
  ring

end Generic

section Actual

variable {K σ : Type*} [Field K] [Fintype σ]

def triple (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ)
    (x y z : List ℕ) : K :=
  tripleBE G (field G p e x) (field G p e y) (field G p e z) (p a) (e a)

def doubleTrace (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ)
    (x y z : List ℕ) : K :=
  dot G (e a) (ActualYMT8Dictionary20261003.B (field G p e x) (p a)) *
    trace (field G p e y * field G p e z)

theorem rowS0_eq_cyclic3 (G : Matrix σ σ K) (p e : ℕ → σ → K)
    (a b : ℕ) (W : List ℕ) :
    rowS0 G p e a b W = cyclic3 (W ++ [b])
      (fun x y z => t8 (field G p e [a]) (field G p e x) (field G p e y) (field G p e z)) := by
  simp only [rowS0, threeSum_eq_full3, full3_slot1_eq_sum3, cyclic3]

theorem actual_rowS0_cubic_dictionary {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (a b : ℕ) (W : List ℕ) :
    rowS0 G p e a b W =
      24 * cyclic3 (W ++ [b]) (triple G p e a) +
      24 * cyclic3 (W ++ [b]) (fun x y z => triple G p e a x z y) +
      12 * cyclic3 (W ++ [b]) (doubleTrace G p e a) := by
  rw [rowS0_eq_cyclic3]
  have hd : ∀ x y z : List ℕ,
      t8 (field G p e [a]) (field G p e x) (field G p e y) (field G p e z) =
        8 * (triple G p e a x y z + triple G p e a x z y + triple G p e a y x z +
          triple G p e a y z x + triple G p e a z x y + triple G p e a z y x) +
        4 * (doubleTrace G p e a x y z + doubleTrace G p e a y z x + doubleTrace G p e a z x y) := by
    intro x y z
    rw [actual_t8_dictionary hG]
    simp only [triple, doubleTrace]
    rw [Matrix.trace_mul_comm (field G p e z) (field G p e x)]
  rw [cyclic3_congr _ _ _ hd, cyclic3_add, cyclic3_smul, cyclic3_smul,
    cyclic3_six_orders, cyclic3_three_orders]
  ring

end Actual

end YMEYM.ActualYMSecondT8Blocks20261003

