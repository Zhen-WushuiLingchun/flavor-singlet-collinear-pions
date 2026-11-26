import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMFiniteWilson20261003
import YMEYM.ActualYMTwistedDerivative20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyRowIdentity
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.DiskWordConvolution

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMVariationalTrace20261003.lean`.
Original SHA-256 `5ce257676e17266b131507e9226bf1d7592a99715f12e488dbd1de505fe61146`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMVariationalTrace20261003

open TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMTwistedDerivative20261003
open ActualYMFiniteWilson20261003 ActualYMWilsonTrace20261003
open DiskShufflePrimitive DiskWordConvolution CayleyRowIdentity

variable {K : Type*} [Field K]

theorem partial_trace_zero (degree : ℕ) (wt vt : ℕ → K) (c : List ℕ)
    (hv : wordWeight vt c = 0) (f : List ℕ → K) :
    traceMoment degree (fun i => 2 * wt i) c (wordDeriv vt f) = 0 := by
  rw [traceMoment_partial, hv, zero_mul]

theorem T0_partial_zero (wt vt : ℕ → K) (c : List ℕ)
    (hv : wordWeight vt c = 0) (f : List ℕ → K) : T0 wt c (wordDeriv vt f) = 0 :=
  partial_trace_zero 0 wt vt c hv f

theorem convolution_zero_left_fun (f : List ℕ → K) :
    convolution (fun _ => (0 : K)) f = (fun _ => 0) := by
  funext w
  simp [convolution, cutSum]

theorem convolution_zero_right_fun (f : List ℕ → K) :
    convolution f (fun _ => (0 : K)) = (fun _ => 0) := by
  funext w
  simp [convolution, cutSum]

theorem covD_zero_fun (wt : ℕ → K) (A : List ℕ → K) :
    covD wt A (fun _ => (0 : K)) = (fun _ => 0) := by
  funext w
  simp only [covD, wordDeriv, DiskWordConvolution.commutator,
    convolution_zero_left_fun, convolution_zero_right_fun, mul_zero, sub_self]

theorem curvature_same_fun (wt : ℕ → K) (A : List ℕ → K) :
    curvature wt wt A A = (fun _ => (0 : K)) := by
  funext w
  simp [curvature, DiskWordConvolution.commutator]

theorem traceMoment_zero (degree : ℕ) (wt : ℕ → K) (c : List ℕ) :
    traceMoment degree wt c (fun _ => (0 : K)) = 0 := by
  simp [traceMoment]

theorem T0_zero (wt : ℕ → K) (c : List ℕ) : T0 wt c (fun _ => (0 : K)) = 0 :=
  traceMoment_zero _ _ _

theorem T1_zero (wt : ℕ → K) (c : List ℕ) (A : List ℕ → K) :
    T1 wt c A (fun _ => (0 : K)) = 0 := by
  rw [T1, convolution_zero_right_fun, traceMoment_zero, T0_zero, add_zero]

theorem T2_zero (wt : ℕ → K) (c : List ℕ) (A : List ℕ → K) :
    T2 wt c A (fun _ => (0 : K)) = 0 := by
  simp only [T2, convolution_zero_right_fun, traceMoment_zero, T0_zero, mul_zero, add_zero]

theorem T3_zero (wt : ℕ → K) (c : List ℕ) (A : List ℕ → K) :
    T3 wt c A (fun _ => (0 : K)) = 0 := by
  simp only [T3, convolution_zero_right_fun, traceMoment_zero, T0_zero, mul_zero, add_zero]

theorem T1_sub (wt : ℕ → K) (c : List ℕ) (A f g : List ℕ → K) :
    T1 wt c A (fun w => f w - g w) = T1 wt c A f - T1 wt c A g := by
  simp only [T1, convolution_sub_right_fun, traceMoment_sub, T0_sub]
  ring

theorem T2_sub (wt : ℕ → K) (c : List ℕ) (A f g : List ℕ → K) :
    T2 wt c A (fun w => f w - g w) = T2 wt c A f - T2 wt c A g := by
  simp only [T2, convolution_sub_right_fun, traceMoment_sub, T0_sub]
  ring

theorem T3_sub (wt : ℕ → K) (c : List ℕ) (A f g : List ℕ → K) :
    T3 wt c A (fun w => f w - g w) = T3 wt c A f - T3 wt c A g := by
  simp only [T3, convolution_sub_right_fun, traceMoment_sub, T0_sub]
  ring

theorem curvature_covD_fun (wt vt : ℕ → K) (A N : List ℕ → K) :
    curvature wt vt A N = (fun w => covD wt A N w - wordDeriv vt A w) := by
  funext w
  unfold curvature covD
  ring

section CharacteristicZero

variable [CharZero K]

theorem ordinary_gradient_two (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0)
    (A : List ℕ → K) (hA : A [] = 0) :
    T0 wt c (convolution A (convolution A (wordDeriv vt A))) = 0 := by
  have hH : wordDeriv vt A [] = 0 := by simp [wordDeriv, wordWeight]
  have hAA : convolution A A [] = 0 := by simp [convolution_nil, hA]
  have hAH : convolution A (wordDeriv vt A) [] = 0 := by simp [convolution_nil, hA]
  have hp := T0_partial_zero wt vt c hv (convolution A (convolution A A))
  simp only [wordDeriv_convolution_fun, convolution_add_right_fun, T0_add] at hp
  have hc1 := T0_cyclic wt c ht (wordDeriv vt A) (convolution A A) hH hAA
  have hc2 := T0_cyclic wt c ht (convolution A (wordDeriv vt A)) A hAH hA
  simp only [convolution_assoc_fun] at hc1 hc2
  linear_combination (1 / 3) * hp - (1 / 3) * hc1 - (1 / 3) * hc2

theorem ordinary_gradient_three (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0)
    (A : List ℕ → K) (hA : A [] = 0) :
    T0 wt c (convolution A (convolution A (convolution A (wordDeriv vt A)))) = 0 := by
  have hH : wordDeriv vt A [] = 0 := by simp [wordDeriv, wordWeight]
  have hAA : convolution A A [] = 0 := by simp [convolution_nil, hA]
  have hAAA : convolution A (convolution A A) [] = 0 := by simp [convolution_nil, hA]
  have hAH : convolution A (wordDeriv vt A) [] = 0 := by simp [convolution_nil, hA]
  have hAAH : convolution A (convolution A (wordDeriv vt A)) [] = 0 := by
    simp [convolution_nil, hA]
  have hp := T0_partial_zero wt vt c hv (convolution A (convolution A (convolution A A)))
  simp only [wordDeriv_convolution_fun, convolution_add_right_fun, T0_add] at hp
  have hc1 := T0_cyclic wt c ht (wordDeriv vt A) (convolution A (convolution A A)) hH hAAA
  have hc2 := T0_cyclic wt c ht (convolution A (wordDeriv vt A)) (convolution A A) hAH hAA
  have hc3 := T0_cyclic wt c ht (convolution A (convolution A (wordDeriv vt A))) A hAAH hA
  simp only [convolution_assoc_fun] at hc1 hc2 hc3
  linear_combination (1 / 4) * hp - (1 / 4) * hc1 - (1 / 4) * hc2 - (1 / 4) * hc3

theorem weighted_gradient_one (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0)
    (A : List ℕ → K) (hA : A [] = 0) :
    traceMoment 1 (fun i => 2 * wt i) c (convolution A (wordDeriv vt A)) +
      T0 wt c (convolution (wordDeriv wt A) (wordDeriv vt A)) = 0 := by
  have hH : wordDeriv vt A [] = 0 := by simp [wordDeriv, wordWeight]
  have hp := partial_trace_zero 1 wt vt c hv (convolution A A)
  rw [wordDeriv_convolution_fun, traceMoment_add] at hp
  have hc := moment_one_cyclic wt c ht (wordDeriv vt A) A hH hA
  linear_combination (1 / 2) * hp - (1 / 2) * hc

theorem weighted_gradient_two (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0)
    (A : List ℕ → K) (hA : A [] = 0) :
    traceMoment 2 (fun i => 2 * wt i) c (convolution A (wordDeriv vt A)) +
      2 * traceMoment 1 (fun i => 2 * wt i) c (convolution (wordDeriv wt A) (wordDeriv vt A)) +
      2 * T0 wt c (convolution (wordDeriv wt (wordDeriv wt A)) (wordDeriv vt A)) = 0 := by
  have hH : wordDeriv vt A [] = 0 := by simp [wordDeriv, wordWeight]
  have hp := partial_trace_zero 2 wt vt c hv (convolution A A)
  rw [wordDeriv_convolution_fun, traceMoment_add] at hp
  have hc := moment_two_cyclic wt c ht (wordDeriv vt A) A hH hA
  linear_combination (1 / 2) * hp - (1 / 2) * hc

omit [CharZero K] in
theorem weighted_cubic_gradient (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0)
    (A : List ℕ → K) (hA : A [] = 0) :
    3 * traceMoment 1 (fun i => 2 * wt i) c (convolution A (convolution A (wordDeriv vt A))) +
      4 * T0 wt c (convolution (wordDeriv wt A) (convolution A (wordDeriv vt A))) +
      2 * T0 wt c (convolution A (convolution (wordDeriv wt A) (wordDeriv vt A))) = 0 := by
  have hH : wordDeriv vt A [] = 0 := by simp [wordDeriv, wordWeight]
  have hAA : convolution A A [] = 0 := by simp [convolution_nil, hA]
  have hAH : convolution A (wordDeriv vt A) [] = 0 := by simp [convolution_nil, hA]
  have hp := partial_trace_zero 1 wt vt c hv (convolution A (convolution A A))
  simp only [wordDeriv_convolution_fun, convolution_add_right_fun, traceMoment_add] at hp
  have hc1 := moment_one_cyclic wt c ht (wordDeriv vt A) (convolution A A) hH hAA
  have hc2 := moment_one_cyclic wt c ht (convolution A (wordDeriv vt A)) A hAH hA
  simp only [wordDeriv_convolution_fun, convolution_add_left_fun, convolution_assoc_fun, T0_add] at hc1
  simp only [convolution_assoc_fun] at hc2
  linear_combination hp - hc1 - hc2

theorem derivative_gradient_zero (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0) (A : List ℕ → K) :
    T0 wt c (convolution (wordDeriv wt (wordDeriv wt A)) (wordDeriv vt A)) = 0 := by
  have hdA : wordDeriv wt A [] = 0 := by simp [wordDeriv, wordWeight]
  have hdH : wordDeriv wt (wordDeriv vt A) [] = 0 := by simp [wordDeriv, wordWeight]
  have hpv := T0_partial_zero wt vt c hv (convolution (wordDeriv wt A) (wordDeriv wt A))
  rw [wordDeriv_convolution_fun, wordDeriv_commute_fun vt wt, T0_add] at hpv
  have hpw := T0_partial_zero wt wt c ht (convolution (wordDeriv wt A) (wordDeriv vt A))
  rw [wordDeriv_convolution_fun, T0_add] at hpw
  have hc := T0_cyclic wt c ht (wordDeriv wt (wordDeriv vt A)) (wordDeriv wt A) hdH hdA
  linear_combination hpw - (1 / 2) * hpv + (1 / 2) * hc

theorem T2_partial_zero (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0)
    (A : List ℕ → K) (hA : A [] = 0) : T2 wt c A (wordDeriv vt A) = 0 := by
  rw [T2, partial_trace_zero 2 wt vt c hv A]
  simp only [U1_fun, U2_fun, convolution_smul_left_fun, convolution_add_left_fun,
    convolution_assoc_fun, traceMoment_smul, T0_smul, T0_add]
  have h1 := weighted_gradient_one wt vt c ht hv A hA
  have h2 := ordinary_gradient_two wt vt c ht hv A hA
  linear_combination 2 * h1 + 2 * h2

theorem T3_partial_zero (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0)
    (A : List ℕ → K) (hA : A [] = 0) : T3 wt c A (wordDeriv vt A) = 0 := by
  rw [T3, partial_trace_zero 3 wt vt c hv A]
  simp only [U1_fun, U2_fun, U3_fun, convolution_smul_left_fun, convolution_add_left_fun,
    convolution_assoc_fun, traceMoment_smul, traceMoment_add, T0_smul, T0_add]
  have hq := weighted_gradient_two wt vt c ht hv A hA
  have hc := weighted_cubic_gradient wt vt c ht hv A hA
  have hd := derivative_gradient_zero wt vt c ht hv A
  have h4 := ordinary_gradient_three wt vt c ht hv A hA
  linear_combination hq + (2 / 3) * hc - (2 / 3) * hd + (4 / 3) * h4

omit [CharZero K] in
theorem T0_kappa_zero (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A N : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0) : T0 wt c (covD wt A N) = 0 := by
  rw [T0_covD wt wt c ht A N hA hN, ht, zero_mul]

theorem T2_kappa_zero (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A N : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0) : T2 wt c A (covD wt A N) = 0 := by
  have h := T2_covD wt wt c ht A A N hA hA hN
  simpa only [ht, curvature_same_fun, covD_zero_fun, convolution_zero_left_fun,
    T1_zero, T0_zero, mul_zero, zero_mul, add_zero] using h

theorem T3_kappa_zero (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A N : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0) : T3 wt c A (covD wt A N) = 0 := by
  have h := T3_covD wt wt c ht A A N hA hA hN
  simpa only [ht, curvature_same_fun, covD_zero_fun, convolution_zero_left_fun,
    T2_zero, T1_zero, T0_zero, mul_zero, zero_mul, add_zero] using h

theorem T2_curvature_zero (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0)
    (A N : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0) :
    T2 wt c A (curvature wt vt A N) = 0 := by
  rw [curvature_covD_fun, T2_sub, T2_kappa_zero wt c ht A N hA hN,
    T2_partial_zero wt vt c ht hv A hA, sub_self]

theorem T3_curvature_zero (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0)
    (A N : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0) :
    T3 wt c A (curvature wt vt A N) = 0 := by
  rw [curvature_covD_fun, T3_sub, T3_kappa_zero wt c ht A N hA hN,
    T3_partial_zero wt vt c ht hv A hA, sub_self]

end CharacteristicZero

end YMEYM.ActualYMVariationalTrace20261003

