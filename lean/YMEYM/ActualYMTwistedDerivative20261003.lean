import YMEYM.ActualYMTwistedCyclic20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.RootVectorInsertion20261002
import YMEYM.TensorGenerators275
import YMEYM.TensorWardF4285Blocks
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMTwistedDerivative20261003.lean`.
Original SHA-256 `5536713d5db4e4c6b076ecdb3e1a5f2e2daab1f12890657950f01ad08260fa5e`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMTwistedDerivative20261003

open TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMTwistedCyclic20261003
open RootVectorInsertion20261002 DiskShufflePrimitive DiskWordConvolution

variable {K : Type*} [Field K]

def traceMoment (degree : ℕ) (wt : ℕ → K) (c : List ℕ) (f : List ℕ → K) : K :=
  ((List.range c.length).map fun r =>
    wordWeight wt (c.take r) ^ degree * f (rotateWord c r)).sum

theorem traceMoment_add (degree : ℕ) (wt : ℕ → K) (c : List ℕ) (f g : List ℕ → K) :
    traceMoment degree wt c (fun u => f u + g u) =
      traceMoment degree wt c f + traceMoment degree wt c g := by
  simp only [traceMoment, mul_add, List.sum_map_add]

theorem traceMoment_sub (degree : ℕ) (wt : ℕ → K) (c : List ℕ) (f g : List ℕ → K) :
    traceMoment degree wt c (fun u => f u - g u) =
      traceMoment degree wt c f - traceMoment degree wt c g := by
  simp only [traceMoment, mul_sub, list_sum_map_sub]

theorem traceMoment_smul (degree : ℕ) (wt : ℕ → K) (c : List ℕ)
    (s : K) (f : List ℕ → K) :
    traceMoment degree wt c (fun u => s * f u) = s * traceMoment degree wt c f := by
  unfold traceMoment
  simp_rw [show ∀ x y : K, x * (s * y) = s * (x * y) by intros; ring]
  rw [List.sum_map_mul_left]

theorem traceMoment_partial (degree : ℕ) (wt vt : ℕ → K)
    (c : List ℕ) (f : List ℕ → K) :
    traceMoment degree wt c (wordDeriv vt f) =
      wordWeight vt c * traceMoment degree wt c f := by
  unfold traceMoment
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro r _
  have hrot : wordWeight vt (rotateWord c r) = wordWeight vt c :=
    ((rotateWord_perm c r).map vt).sum_eq
  simp only [wordDeriv, hrot]
  ring

theorem traceMoment_convolution (degree : ℕ) (wt : ℕ → K) (c : List ℕ)
    (f g : List ℕ → K) (hf : f [] = 0) (hg : g [] = 0) :
    traceMoment degree wt c (convolution f g) =
      ((List.range c.length).map fun r => sum2 (rotateWord c r) fun x y =>
        wordWeight wt (c.take r) ^ degree * f x * g y).sum := by
  unfold traceMoment
  congr 1
  apply List.map_congr_left
  intro r _
  rw [convolution_splits2 f g hf hg]
  unfold sum2
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro xy _
  ring

theorem traceMoment_covD (degree : ℕ) (wt vt : ℕ → K) (c : List ℕ)
    (htotal : wordWeight wt c = 0) (A f : List ℕ → K)
    (hA : A [] = 0) (hf : f [] = 0) :
    traceMoment degree wt c (covD vt A f) =
      wordWeight vt c * traceMoment degree wt c f +
        ((List.range c.length).map fun r => sum2 (rotateWord c r) fun x y =>
          ((wordWeight wt (c.take r) + wordWeight wt x) ^ degree -
            wordWeight wt (c.take r) ^ degree) * A x * f y).sum := by
  rw [covD_fun, traceMoment_sub, traceMoment_partial,
    commutator_fun, traceMoment_sub, traceMoment_convolution degree wt c A f hA hf,
    traceMoment_convolution degree wt c f A hf hA]
  have hex := cyclic_moment2_exchange degree wt c htotal (fun x y => f x * A y)
  have hfirst : ((List.range c.length).map fun r =>
      wordWeight wt (c.take r) ^ degree * sum2 (rotateWord c r) (fun x y => f x * A y)).sum =
      ((List.range c.length).map fun r => sum2 (rotateWord c r) fun x y =>
        wordWeight wt (c.take r) ^ degree * f x * A y).sum := by
    congr 1
    apply List.map_congr_left
    intro r _
    unfold sum2
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro xy _
    ring
  rw [hfirst] at hex
  rw [hex]
  have hdiff :
      ((List.range c.length).map fun r => sum2 (rotateWord c r) fun x y =>
        ((wordWeight wt (c.take r) + wordWeight wt x) ^ degree -
          wordWeight wt (c.take r) ^ degree) * A x * f y).sum =
      ((List.range c.length).map fun r => sum2 (rotateWord c r) fun x y =>
        (wordWeight wt (c.take r) + wordWeight wt x) ^ degree * f y * A x).sum -
      ((List.range c.length).map fun r => sum2 (rotateWord c r) fun x y =>
        wordWeight wt (c.take r) ^ degree * A x * f y).sum := by
    rw [← list_sum_map_sub]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [← sum2_sub]
    apply sum2_congr
    intro x y _ _ _
    ring
  rw [hdiff]
  ring

end YMEYM.ActualYMTwistedDerivative20261003

