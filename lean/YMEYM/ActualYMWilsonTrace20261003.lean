import YMEYM.ActualYMT8Dictionary20261003
import YMEYM.ActualYMFiniteWilson20261003
import YMEYM.ActualYMTwistedCyclic20261003
import YMEYM.ActualYMTwistedDerivative20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.DiskWordConvolution
import YMEYM.TensorGenerators275
import YMEYM.TensorWardF4285Field
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMWilsonTrace20261003.lean`.
Original SHA-256 `c5f3d5e2c9262adc26f25405c6ea4ca35c1bc8a0abded538aa46114e07496c23`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMWilsonTrace20261003

open TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMTwistedCyclic20261003
open ActualYMTwistedDerivative20261003 ActualYMFiniteWilson20261003
open RootVectorInsertion20261002 DiskShufflePrimitive DiskWordConvolution

variable {K : Type*} [Field K]

def T0 (wt : ℕ → K) (c : List ℕ) (f : List ℕ → K) : K :=
  traceMoment 0 (fun i => 2 * wt i) c f

def T1 (wt : ℕ → K) (c : List ℕ) (A f : List ℕ → K) : K :=
  traceMoment 1 (fun i => 2 * wt i) c f + T0 wt c (convolution (U1 A) f)

def T2 (wt : ℕ → K) (c : List ℕ) (A f : List ℕ → K) : K :=
  (1 / 2) * traceMoment 2 (fun i => 2 * wt i) c f +
    traceMoment 1 (fun i => 2 * wt i) c (convolution (U1 A) f) +
    T0 wt c (convolution (U2 wt A) f)

def T3 (wt : ℕ → K) (c : List ℕ) (A f : List ℕ → K) : K :=
  (1 / 6) * traceMoment 3 (fun i => 2 * wt i) c f +
    (1 / 2) * traceMoment 2 (fun i => 2 * wt i) c (convolution (U1 A) f) +
    traceMoment 1 (fun i => 2 * wt i) c (convolution (U2 wt A) f) +
    T0 wt c (convolution (U3 wt A) f)

theorem T0_add (wt : ℕ → K) (c : List ℕ) (f g : List ℕ → K) :
    T0 wt c (fun w => f w + g w) = T0 wt c f + T0 wt c g :=
  traceMoment_add _ _ _ _ _

theorem T0_sub (wt : ℕ → K) (c : List ℕ) (f g : List ℕ → K) :
    T0 wt c (fun w => f w - g w) = T0 wt c f - T0 wt c g :=
  traceMoment_sub _ _ _ _ _

theorem T0_smul (wt : ℕ → K) (c : List ℕ) (s : K) (f : List ℕ → K) :
    T0 wt c (fun w => s * f w) = s * T0 wt c f :=
  traceMoment_smul _ _ _ _ _

theorem T0_cyclic (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (f g : List ℕ → K) (hf : f [] = 0) (hg : g [] = 0) :
    T0 wt c (convolution f g) = T0 wt c (convolution g f) := by
  rw [T0, T0, traceMoment_convolution 0 _ c f g hf hg,
    traceMoment_convolution 0 _ c g f hg hf]
  have h := cyclic_moment2_exchange 0 (fun i => 2 * wt i) c
    (by rw [wordWeight_smul, ht, mul_zero]) (fun x y => f x * g y)
  simp only [pow_zero, one_mul] at h ⊢
  rw [h]
  congr 1
  apply List.map_congr_left
  intro r _
  apply sum2_congr
  intro x y _ _ _
  ring

theorem T0_covD (wt vt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (N f : List ℕ → K) (hN : N [] = 0) (hf : f [] = 0) :
    T0 wt c (covD vt N f) = wordWeight vt c * T0 wt c f := by
  have h := traceMoment_covD 0 (fun i => 2 * wt i) vt c
    (by rw [wordWeight_smul, ht, mul_zero]) N f hN hf
  simpa [T0, sum2] using h

theorem moment_one_cyclic (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (f g : List ℕ → K) (hf : f [] = 0) (hg : g [] = 0) :
    traceMoment 1 (fun i => 2 * wt i) c (convolution f g) =
      traceMoment 1 (fun i => 2 * wt i) c (convolution g f) +
      2 * T0 wt c (convolution (wordDeriv wt g) f) := by
  rw [traceMoment_convolution 1 _ c f g hf hg,
    traceMoment_convolution 1 _ c g f hg hf,
    T0, traceMoment_convolution 0 _ c (wordDeriv wt g) f
      (by simp [wordDeriv, wordWeight]) hf]
  have h := cyclic_moment2_exchange 1 (fun i => 2 * wt i) c
    (by rw [wordWeight_smul, ht, mul_zero]) (fun x y => f x * g y)
  have hpull : ∀ r : ℕ,
      wordWeight (fun i => 2 * wt i) (c.take r) * sum2 (rotateWord c r) (fun x y => f x * g y) =
      sum2 (rotateWord c r) (fun x y => wordWeight (fun i => 2 * wt i) (c.take r) * f x * g y) := by
    intro r
    unfold sum2
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro xy _
    ring
  simp only [pow_one, hpull] at h
  simp only [pow_one, pow_zero, one_mul]
  rw [h, ← List.sum_map_mul_left, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [show (2 : K) * sum2 (rotateWord c r) (fun x y => wordDeriv wt g x * f y) =
      sum2 (rotateWord c r) (fun x y => 2 * (wordDeriv wt g x * f y)) by
        simpa only [smul_eq_mul] using
          smul_sum2_gen (2 : K) (rotateWord c r) (fun x y => wordDeriv wt g x * f y),
    ← sum2_add]
  apply sum2_congr
  intro x y _ _ _
  simp only [wordDeriv, wordWeight_smul]
  ring

theorem moment_one_covD (wt vt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (N f : List ℕ → K) (hN : N [] = 0) (hf : f [] = 0) :
    traceMoment 1 (fun i => 2 * wt i) c (covD vt N f) =
      wordWeight vt c * traceMoment 1 (fun i => 2 * wt i) c f +
        2 * T0 wt c (convolution (wordDeriv wt N) f) := by
  rw [covD_fun, traceMoment_sub, traceMoment_partial, commutator_fun, traceMoment_sub]
  rw [moment_one_cyclic wt c ht f N hf hN, T0_cyclic wt c ht
    (wordDeriv wt N) f (by simp [wordDeriv, wordWeight]) hf]
  have hp : T0 wt c (convolution f (wordDeriv wt N)) =
      T0 wt c (convolution (wordDeriv wt N) f) :=
    T0_cyclic wt c ht f (wordDeriv wt N) hf (by simp [wordDeriv, wordWeight])
  rw [hp]
  ring

theorem derivative_U1_defect (wt vt : ℕ → K) (A N : List ℕ → K) :
    (fun w => 2 * wordDeriv wt N w - covD vt N (U1 A) w) =
      (fun w => 2 * curvature wt vt A N w) := by
  funext w
  simp only [U1_fun, covD, wordDeriv_smul, DiskWordConvolution.commutator,
    convolution_smul_left, convolution_smul_right, curvature]
  ring

theorem T1_covD (wt vt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A N f : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0) (hf : f [] = 0) :
    T1 wt c A (covD vt N f) = wordWeight vt c * T1 wt c A f +
      2 * T0 wt c (convolution (curvature wt vt A N) f) := by
  have hp := T0_covD wt vt c ht N (convolution (U1 A) f) hN
    (by simp [convolution_nil, U1, hA])
  have hprod : covD vt N (convolution (U1 A) f) =
      (fun w => convolution (covD vt N (U1 A)) f w + convolution (U1 A) (covD vt N f) w) := by
    funext w
    exact covD_convolution vt N (U1 A) f w
  rw [hprod, T0_add] at hp
  have hd : 2 * T0 wt c (convolution (wordDeriv wt N) f) -
      T0 wt c (convolution (covD vt N (U1 A)) f) =
      2 * T0 wt c (convolution (curvature wt vt A N) f) := by
    rw [← T0_smul, ← convolution_smul_left_fun, ← T0_sub,
      ← convolution_sub_left_fun, derivative_U1_defect,
      convolution_smul_left_fun, T0_smul]
  unfold T1
  rw [moment_one_covD wt vt c ht N f hN hf]
  linear_combination hp + hd

theorem T1_cyclic (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A f g : List ℕ → K) (hA : A [] = 0) (hf : f [] = 0) (hg : g [] = 0) :
    T1 wt c A (convolution f g) = T1 wt c A (convolution g f) +
      2 * T0 wt c (convolution (covD wt A g) f) := by
  have hm := moment_one_cyclic wt c ht f g hf hg
  have hr : T0 wt c (convolution (U1 A) (convolution f g)) =
      T0 wt c (convolution (convolution g (U1 A)) f) := by
    rw [← convolution_assoc_fun (U1 A) f g,
      T0_cyclic wt c ht (convolution (U1 A) f) g
        (by simp [convolution_nil, U1, hA]) hg,
      convolution_assoc_fun g (U1 A) f]
  simp only [U1_fun, convolution_smul_left_fun, convolution_smul_right_fun,
    T0_smul] at hr
  simp only [T1, U1_fun, convolution_smul_left_fun, T0_smul,
    covD_fun, commutator_fun, convolution_sub_left_fun, T0_sub, convolution_assoc_fun]
  rw [convolution_assoc_fun g A f] at hr
  linear_combination hm + hr

theorem moment_two_covD (wt vt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (N f : List ℕ → K) (hN : N [] = 0) (hf : f [] = 0) :
    traceMoment 2 (fun i => 2 * wt i) c (covD vt N f) =
      wordWeight vt c * traceMoment 2 (fun i => 2 * wt i) c f +
        4 * traceMoment 1 (fun i => 2 * wt i) c (convolution (wordDeriv wt N) f) +
        4 * T0 wt c (convolution (wordDeriv wt (wordDeriv wt N)) f) := by
  have h := traceMoment_covD 2 (fun i => 2 * wt i) vt c
    (by rw [wordWeight_smul, ht, mul_zero]) N f hN hf
  rw [traceMoment_convolution 1 _ c (wordDeriv wt N) f
    (by simp [wordDeriv, wordWeight]) hf,
    T0, traceMoment_convolution 0 _ c (wordDeriv wt (wordDeriv wt N)) f
      (by simp [wordDeriv, wordWeight]) hf]
  rw [h, add_assoc]
  congr 1
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [show (4 : K) * sum2 (rotateWord c r)
        (fun x y => wordWeight (fun i => 2 * wt i) (c.take r) ^ 1 * wordDeriv wt N x * f y) =
      sum2 (rotateWord c r) (fun x y => 4 *
        (wordWeight (fun i => 2 * wt i) (c.take r) ^ 1 * wordDeriv wt N x * f y)) by
      simpa only [smul_eq_mul] using smul_sum2_gen (4 : K) (rotateWord c r)
        (fun x y => wordWeight (fun i => 2 * wt i) (c.take r) ^ 1 * wordDeriv wt N x * f y),
    show (4 : K) * sum2 (rotateWord c r)
        (fun x y => wordWeight (fun i => 2 * wt i) (c.take r) ^ 0 *
          wordDeriv wt (wordDeriv wt N) x * f y) =
      sum2 (rotateWord c r) (fun x y => 4 *
        (wordWeight (fun i => 2 * wt i) (c.take r) ^ 0 *
          wordDeriv wt (wordDeriv wt N) x * f y)) by
      simpa only [smul_eq_mul] using smul_sum2_gen (4 : K) (rotateWord c r)
        (fun x y => wordWeight (fun i => 2 * wt i) (c.take r) ^ 0 *
          wordDeriv wt (wordDeriv wt N) x * f y),
    ← sum2_add]
  apply sum2_congr
  intro x y _ _ _
  simp only [wordDeriv, wordWeight_smul, pow_one, pow_zero, one_mul]
  ring

theorem derivative_U2_defect (wt vt : ℕ → K) (A N : List ℕ → K) :
    (fun w => 2 * wordDeriv wt (wordDeriv wt N) w +
        2 * convolution (wordDeriv wt N) (U1 A) w - covD vt N (U2 wt A) w) =
      (fun w => 2 * convolution (U1 A) (curvature wt vt A N) w +
        2 * covD wt A (curvature wt vt A N) w) := by
  funext w
  simp only [U1_fun, U2_fun, covD_fun, curvature_fun, commutator_fun,
    wordDeriv_add_fun, wordDeriv_sub_fun, wordDeriv_smul_fun,
    wordDeriv_convolution_fun, wordDeriv_commute_fun wt vt,
    convolution_add_left_fun, convolution_add_right_fun,
    convolution_sub_left_fun, convolution_sub_right_fun,
    convolution_smul_left_fun, convolution_smul_right_fun, convolution_assoc_fun]
  ring

theorem mul_sum2 (s : K) (w : List ℕ) (f : List ℕ → List ℕ → K) :
    s * sum2 w f = sum2 w (fun x y => s * f x y) := by
  simpa only [smul_eq_mul] using smul_sum2_gen s w f

theorem moment_two_cyclic (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (f g : List ℕ → K) (hf : f [] = 0) (hg : g [] = 0) :
    traceMoment 2 (fun i => 2 * wt i) c (convolution f g) =
      traceMoment 2 (fun i => 2 * wt i) c (convolution g f) +
        4 * traceMoment 1 (fun i => 2 * wt i) c (convolution (wordDeriv wt g) f) +
        4 * T0 wt c (convolution (wordDeriv wt (wordDeriv wt g)) f) := by
  rw [traceMoment_convolution 2 _ c f g hf hg,
    traceMoment_convolution 2 _ c g f hg hf,
    traceMoment_convolution 1 _ c (wordDeriv wt g) f
      (by simp [wordDeriv, wordWeight]) hf,
    T0, traceMoment_convolution 0 _ c (wordDeriv wt (wordDeriv wt g)) f
      (by simp [wordDeriv, wordWeight]) hf]
  have h := cyclic_moment2_exchange 2 (fun i => 2 * wt i) c
    (by rw [wordWeight_smul, ht, mul_zero]) (fun x y => f x * g y)
  simp only [mul_sum2] at h
  have hleft : ((List.range c.length).map fun r => sum2 (rotateWord c r)
      (fun x y => wordWeight (fun i => 2 * wt i) (c.take r) ^ 2 * (f x * g y))).sum =
      ((List.range c.length).map fun r => sum2 (rotateWord c r)
        (fun x y => wordWeight (fun i => 2 * wt i) (c.take r) ^ 2 * f x * g y)).sum := by
    congr 1
    apply List.map_congr_left
    intro r _
    apply sum2_congr
    intro x y _ _ _
    ring
  rw [hleft] at h
  rw [h, add_assoc]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add,
    ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [mul_sum2, mul_sum2, ← sum2_add, ← sum2_add]
  apply sum2_congr
  intro x y _ _ _
  simp only [wordDeriv, wordWeight_smul, pow_one, pow_zero, one_mul]
  ring

theorem moment_three_covD (wt vt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (N f : List ℕ → K) (hN : N [] = 0) (hf : f [] = 0) :
    traceMoment 3 (fun i => 2 * wt i) c (covD vt N f) =
      wordWeight vt c * traceMoment 3 (fun i => 2 * wt i) c f +
        6 * traceMoment 2 (fun i => 2 * wt i) c (convolution (wordDeriv wt N) f) +
        12 * traceMoment 1 (fun i => 2 * wt i) c
          (convolution (wordDeriv wt (wordDeriv wt N)) f) +
        8 * T0 wt c (convolution (wordDeriv wt (wordDeriv wt (wordDeriv wt N))) f) := by
  have h := traceMoment_covD 3 (fun i => 2 * wt i) vt c
    (by rw [wordWeight_smul, ht, mul_zero]) N f hN hf
  have hex : ((List.range c.length).map fun r => sum2 (rotateWord c r) fun x y =>
      ((wordWeight (fun i => 2 * wt i) (c.take r) + wordWeight (fun i => 2 * wt i) x) ^ 3 -
        wordWeight (fun i => 2 * wt i) (c.take r) ^ 3) * N x * f y).sum =
      6 * traceMoment 2 (fun i => 2 * wt i) c (convolution (wordDeriv wt N) f) +
        12 * traceMoment 1 (fun i => 2 * wt i) c
          (convolution (wordDeriv wt (wordDeriv wt N)) f) +
        8 * T0 wt c (convolution (wordDeriv wt (wordDeriv wt (wordDeriv wt N))) f) := by
    rw [traceMoment_convolution 2 _ c (wordDeriv wt N) f
      (by simp [wordDeriv, wordWeight]) hf,
      traceMoment_convolution 1 _ c (wordDeriv wt (wordDeriv wt N)) f
        (by simp [wordDeriv, wordWeight]) hf,
      T0, traceMoment_convolution 0 _ c (wordDeriv wt (wordDeriv wt (wordDeriv wt N))) f
        (by simp [wordDeriv, wordWeight]) hf]
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
      ← List.sum_map_add, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [mul_sum2, mul_sum2, mul_sum2, ← sum2_add, ← sum2_add]
    apply sum2_congr
    intro x y _ _ _
    simp only [wordDeriv, wordWeight_smul, pow_one, pow_zero, one_mul]
    ring
  rw [h, hex]
  ring

section Quadratic

variable [CharZero K]

theorem derivative_U3_defect (wt vt : ℕ → K) (A N : List ℕ → K) :
    (fun w => (4 / 3) * wordDeriv wt (wordDeriv wt (wordDeriv wt N)) w +
        2 * convolution (wordDeriv wt (wordDeriv wt N)) (U1 A) w +
        2 * convolution (wordDeriv wt N) (U2 wt A) w - covD vt N (U3 wt A) w) =
      (fun w => 2 * convolution (U2 wt A) (curvature wt vt A N) w +
        2 * convolution (U1 A) (covD wt A (curvature wt vt A N)) w +
        (4 / 3) * covD wt A (covD wt A (curvature wt vt A N)) w) := by
  funext w
  simp only [U1_fun, U2_fun, U3_fun, covD_fun, curvature_fun, commutator_fun,
    wordDeriv_add_fun, wordDeriv_sub_fun, wordDeriv_smul_fun,
    wordDeriv_convolution_fun, wordDeriv_commute_fun wt vt,
    convolution_add_left_fun, convolution_add_right_fun,
    convolution_sub_left_fun, convolution_sub_right_fun,
    convolution_smul_left_fun, convolution_smul_right_fun, convolution_assoc_fun]
  ring

theorem T2_covD (wt vt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A N f : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0) (hf : f [] = 0) :
    T2 wt c A (covD vt N f) = wordWeight vt c * T2 wt c A f +
      2 * T1 wt c A (convolution (curvature wt vt A N) f) +
      2 * T0 wt c (convolution (covD wt A (curvature wt vt A N)) f) := by
  have hp1 := moment_one_covD wt vt c ht N (convolution (U1 A) f) hN
    (by simp [convolution_nil, U1, hA])
  have hp0 := T0_covD wt vt c ht N (convolution (U2 wt A) f) hN
    (by simp [convolution_nil, U2, hA, wordDeriv, wordWeight])
  have hp2 := moment_two_covD wt vt c ht N f hN hf
  have hprod1 : covD vt N (convolution (U1 A) f) =
      (fun w => convolution (covD vt N (U1 A)) f w + convolution (U1 A) (covD vt N f) w) := by
    funext w
    exact covD_convolution vt N (U1 A) f w
  have hprod2 : covD vt N (convolution (U2 wt A) f) =
      (fun w => convolution (covD vt N (U2 wt A)) f w + convolution (U2 wt A) (covD vt N f) w) := by
    funext w
    exact covD_convolution vt N (U2 wt A) f w
  rw [hprod1, traceMoment_add] at hp1
  rw [hprod2, T0_add] at hp0
  have hd1 : 2 * traceMoment 1 (fun i => 2 * wt i) c (convolution (wordDeriv wt N) f) -
      traceMoment 1 (fun i => 2 * wt i) c (convolution (covD vt N (U1 A)) f) =
      2 * traceMoment 1 (fun i => 2 * wt i) c (convolution (curvature wt vt A N) f) := by
    rw [← traceMoment_smul, ← convolution_smul_left_fun, ← traceMoment_sub,
      ← convolution_sub_left_fun, derivative_U1_defect,
      convolution_smul_left_fun, traceMoment_smul]
  have hd2 : 2 * T0 wt c (convolution (wordDeriv wt (wordDeriv wt N)) f) +
      2 * T0 wt c (convolution (wordDeriv wt N) (convolution (U1 A) f)) -
      T0 wt c (convolution (covD vt N (U2 wt A)) f) =
      2 * T0 wt c (convolution (U1 A) (convolution (curvature wt vt A N) f)) +
      2 * T0 wt c (convolution (covD wt A (curvature wt vt A N)) f) := by
    rw [← convolution_assoc_fun (wordDeriv wt N) (U1 A) f,
      ← T0_smul, ← convolution_smul_left_fun, ← T0_smul, ← convolution_smul_left_fun,
      ← T0_add, ← convolution_add_left_fun, ← T0_sub, ← convolution_sub_left_fun,
      derivative_U2_defect, convolution_add_left_fun, T0_add,
      convolution_smul_left_fun, convolution_smul_left_fun, T0_smul, T0_smul,
      convolution_assoc_fun (U1 A) (curvature wt vt A N) f]
  simp only [T2, T1]
  linear_combination (1 / 2) * hp2 + hp1 + hp0 + hd1 + hd2

theorem T2_cyclic (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A f g : List ℕ → K) (hA : A [] = 0) (hf : f [] = 0) (hg : g [] = 0) :
    T2 wt c A (convolution f g) = T2 wt c A (convolution g f) +
      2 * T1 wt c A (convolution (covD wt A g) f) +
      2 * T0 wt c (convolution (covD wt A (covD wt A g)) f) := by
  have hm := moment_two_cyclic wt c ht f g hf hg
  have hr1 := moment_one_cyclic wt c ht (convolution (U1 A) f) g
    (by simp [convolution_nil, U1, hA]) hg
  have hr0 := T0_cyclic wt c ht (convolution (U2 wt A) f) g
    (by simp [convolution_nil, U2, hA, wordDeriv, wordWeight]) hg
  simp only [U1_fun, U2_fun, convolution_smul_left_fun, convolution_smul_right_fun,
    convolution_add_left_fun, convolution_add_right_fun, convolution_assoc_fun,
    traceMoment_smul, T0_smul, T0_add] at hr1 hr0
  simp only [T2, T1, U1_fun, U2_fun, covD_fun, commutator_fun,
    wordDeriv_sub_fun, wordDeriv_convolution_fun,
    convolution_add_left_fun,
    convolution_sub_left_fun, convolution_sub_right_fun,
    convolution_smul_left_fun, convolution_assoc_fun,
    traceMoment_sub, traceMoment_smul, T0_add, T0_sub, T0_smul]
  linear_combination (1 / 2) * hm + hr1 + hr0

theorem T3_covD (wt vt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A N f : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0) (hf : f [] = 0) :
    T3 wt c A (covD vt N f) = wordWeight vt c * T3 wt c A f +
      2 * T2 wt c A (convolution (curvature wt vt A N) f) +
      2 * T1 wt c A (convolution (covD wt A (curvature wt vt A N)) f) +
      (4 / 3) * T0 wt c (convolution (covD wt A (covD wt A (curvature wt vt A N))) f) := by
  have hp3 := moment_three_covD wt vt c ht N f hN hf
  have hp2 := moment_two_covD wt vt c ht N (convolution (U1 A) f) hN
    (by simp [convolution_nil, U1, hA])
  have hp1 := moment_one_covD wt vt c ht N (convolution (U2 wt A) f) hN
    (by simp [convolution_nil, U2, hA, wordDeriv, wordWeight])
  have hp0 := T0_covD wt vt c ht N (convolution (U3 wt A) f) hN
    (by simp [convolution_nil, U3, hA, wordDeriv, wordWeight])
  have hprod1 : covD vt N (convolution (U1 A) f) =
      (fun w => convolution (covD vt N (U1 A)) f w + convolution (U1 A) (covD vt N f) w) := by
    funext w
    exact covD_convolution vt N (U1 A) f w
  have hprod2 : covD vt N (convolution (U2 wt A) f) =
      (fun w => convolution (covD vt N (U2 wt A)) f w + convolution (U2 wt A) (covD vt N f) w) := by
    funext w
    exact covD_convolution vt N (U2 wt A) f w
  have hprod3 : covD vt N (convolution (U3 wt A) f) =
      (fun w => convolution (covD vt N (U3 wt A)) f w + convolution (U3 wt A) (covD vt N f) w) := by
    funext w
    exact covD_convolution vt N (U3 wt A) f w
  rw [hprod1, traceMoment_add] at hp2
  rw [hprod2, traceMoment_add] at hp1
  rw [hprod3, T0_add] at hp0
  have hd1 : 2 * traceMoment 2 (fun i => 2 * wt i) c (convolution (wordDeriv wt N) f) -
      traceMoment 2 (fun i => 2 * wt i) c (convolution (covD vt N (U1 A)) f) =
      2 * traceMoment 2 (fun i => 2 * wt i) c (convolution (curvature wt vt A N) f) := by
    rw [← traceMoment_smul, ← convolution_smul_left_fun, ← traceMoment_sub,
      ← convolution_sub_left_fun, derivative_U1_defect,
      convolution_smul_left_fun, traceMoment_smul]
  have hd2 : 2 * traceMoment 1 (fun i => 2 * wt i) c
        (convolution (wordDeriv wt (wordDeriv wt N)) f) +
      2 * traceMoment 1 (fun i => 2 * wt i) c
        (convolution (wordDeriv wt N) (convolution (U1 A) f)) -
      traceMoment 1 (fun i => 2 * wt i) c (convolution (covD vt N (U2 wt A)) f) =
      2 * traceMoment 1 (fun i => 2 * wt i) c
        (convolution (U1 A) (convolution (curvature wt vt A N) f)) +
      2 * traceMoment 1 (fun i => 2 * wt i) c
        (convolution (covD wt A (curvature wt vt A N)) f) := by
    rw [← convolution_assoc_fun (wordDeriv wt N) (U1 A) f,
      ← traceMoment_smul, ← convolution_smul_left_fun,
      ← traceMoment_smul, ← convolution_smul_left_fun,
      ← traceMoment_add, ← convolution_add_left_fun,
      ← traceMoment_sub, ← convolution_sub_left_fun,
      derivative_U2_defect, convolution_add_left_fun, traceMoment_add,
      convolution_smul_left_fun, convolution_smul_left_fun,
      traceMoment_smul, traceMoment_smul,
      convolution_assoc_fun (U1 A) (curvature wt vt A N) f]
  have hd3 : (4 / 3) * T0 wt c
        (convolution (wordDeriv wt (wordDeriv wt (wordDeriv wt N))) f) +
      2 * T0 wt c (convolution (wordDeriv wt (wordDeriv wt N)) (convolution (U1 A) f)) +
      2 * T0 wt c (convolution (wordDeriv wt N) (convolution (U2 wt A) f)) -
      T0 wt c (convolution (covD vt N (U3 wt A)) f) =
      2 * T0 wt c (convolution (U2 wt A) (convolution (curvature wt vt A N) f)) +
      2 * T0 wt c (convolution (U1 A) (convolution (covD wt A (curvature wt vt A N)) f)) +
      (4 / 3) * T0 wt c
        (convolution (covD wt A (covD wt A (curvature wt vt A N))) f) := by
    have hd := congrArg (fun D => T0 wt c (convolution D f))
      (derivative_U3_defect wt vt A N)
    simpa only [convolution_add_left_fun, convolution_sub_left_fun,
      convolution_smul_left_fun, convolution_assoc_fun, T0_add, T0_sub, T0_smul] using hd

  simp only [T3, T2, T1]
  linear_combination (1 / 6) * hp3 + (1 / 2) * hp2 + hp1 + hp0 + (1 / 2) * hd1 + hd2 + hd3

end Quadratic

end YMEYM.ActualYMWilsonTrace20261003

