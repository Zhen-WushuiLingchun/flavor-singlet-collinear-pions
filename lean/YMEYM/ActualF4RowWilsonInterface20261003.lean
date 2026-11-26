import YMEYM.ActualYMBlockContractions20261003
import YMEYM.F4RowCurrentSlots20261003
import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMFiniteWilson20261003
import YMEYM.ActualYMQuadraticCoefficients20261003
import YMEYM.ActualYMTwistedDerivative20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.CayleyRowIdentity
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.F4RowCutProduct20261003
import YMEYM.F4RowInterface20261003
import YMEYM.F4RowZero20261003
import YMEYM.RootOffshellCompletion20261002
import YMEYM.TensorGenerators275
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/actual-row-wilson-interface-20261003/ActualF4RowWilsonInterface20261003.lean`.
Original SHA-256 `846a87f41954253ebf21005b8fd0b70ecb9a76c05997789d072aea7f698aa26d`. -/

set_option autoImplicit false

namespace YMEYM.ActualF4RowWilsonInterface20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open RootOffshellCompletion20261002
open CayleyRowIdentity DiskShufflePrimitive DiskWordConvolution
open F4RowInterface20261003 F4RowCutProduct20261003 F4RowZero20261003
open F4RowCurrentSlots20261003
open ActualYMContractions20261003 ActualYMFiniteWilson20261003
open ActualYMTwistedDerivative20261003 ActualYMWilsonTrace20261003
open ActualYMQuadraticCoefficients20261003 ActualYMBlockContractions20261003

section Generic

variable {K : Type*} [Field K]

theorem convolution_full3_eq_full4 (A : List ℕ → K)
    (H : List ℕ → List ℕ → List ℕ → K) (w : List ℕ) :
    convolution A (full3 H) w = full4 (fun x y z v => A x * H y z v) w := by
  change cutSum (fun x r => A x * full3 H r) w = _
  unfold full4
  apply cutSum_congr
  intro x r
  exact (full3_smul (A x) H r).symm

end Generic

section Actual

variable {K σ : Type*} [Field K] [Fintype σ]

theorem actual_U1_threeSum_eq_full4 (G : Matrix σ σ K) (p e : ℕ → σ → K)
    (a : ℕ) (w : List ℕ) :
    convolution (U1 (A G p e a)) (threeSum G p e a) w =
      full4 (currentFirst G p e a) w := by
  have ht : threeSum G p e a =
      full3 (fun x y z => t8 (field G p e [a]) (field G p e x)
        (field G p e y) (field G p e z)) := by
    funext u
    exact threeSum_eq_full3 G p e a u
  rw [ht, convolution_full3_eq_full4]
  rfl

theorem actual_U1_threeSum_eq_can4 (G : Matrix σ σ K) (p e : ℕ → σ → K)
    (a : ℕ) (w : List ℕ) :
    convolution (U1 (A G p e a)) (threeSum G p e a) w =
      can4 w (currentFirst G p e a) := by
  rw [actual_U1_threeSum_eq_full4]
  apply full4_eq_can4
  · intros
    simp [currentFirst, current_nil, dot_zero_right]
  · intros
    simp only [currentFirst, field_nil, t8_multilinear.zero2, mul_zero]
  · intros
    simp only [currentFirst, field_nil, t8_multilinear.zero3, mul_zero]
  · intros
    simp only [currentFirst, field_nil, t8_multilinear.zero4, mul_zero]

theorem actual_T0_U1_threeSum_eq_fourBlockings (G : Matrix σ σ K)
    (p e : ℕ → σ → K) (a : ℕ) (c : List ℕ) :
    T0 (wt G p a) c (convolution (U1 (A G p e a)) (threeSum G p e a)) =
      ((fourBlockings c).map fun bs =>
        (2 * dot G (p a) (current G p e (blockAt bs 0))) *
          t8 (field G p e [a]) (field G p e (blockAt bs 1))
            (field G p e (blockAt bs 2)) (field G p e (blockAt bs 3))).sum := by
  simp only [T0, traceMoment, pow_zero, one_mul]
  simp_rw [actual_U1_threeSum_eq_can4]
  exact currentFirst_eq_fourBlockings G p e a c

theorem actual_traceMoment_one_threeSum (G : Matrix σ σ K)
    (p e : ℕ → σ → K) (a : ℕ) (c : List ℕ) :
    traceMoment 1 (fun i => 2 * wt G p a i) c (threeSum G p e a) =
      ((List.range c.length).map fun r =>
        phase G p a (c.take r) * threeSum G p e a (rotateWord c r)).sum := by
  simp only [traceMoment, pow_one, wt, ← phase_eq_wordWeight]

theorem actual_T1_threeSum_eq_rowS1 (G : Matrix σ σ K) (p e : ℕ → σ → K)
    (a b : ℕ) (W : List ℕ) :
    T1 (wt G p a) (W ++ [b]) (A G p e a) (threeSum G p e a) =
      rowS1 G p e a b W := by
  rw [T1, actual_traceMoment_one_threeSum, actual_T0_U1_threeSum_eq_fourBlockings]
  rfl

end Actual

end YMEYM.ActualF4RowWilsonInterface20261003

