import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMDifferentialContractions20261003
import YMEYM.ActualYMFiniteWilson20261003
import YMEYM.ActualYMN1Coefficients20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMVariationalTrace20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.DiskWeightedInsertion
import YMEYM.DiskWordConvolution

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMTracePairing20261003.lean`.
Original SHA-256 `d9a853e89de364392ce3a3881c13442381fb8dad01ef4c458b9d32b600556e15`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMTracePairing20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMFiniteWilson20261003
open ActualYMWilsonTrace20261003 ActualYMVariationalTrace20261003
open ActualYMContractions20261003 ActualYMDifferentialContractions20261003
open ActualYMTraceComponents20261003 ActualYMN1Coefficients20261003
open ActualYMRawDifferential20261003 DiskWordConvolution DiskShufflePrimitive

variable {K : Type*} [Field K]

theorem covD_finset_sum_fun {ι : Type*} (wt : ℕ → K) (A : List ℕ → K)
    (s : Finset ι) (f : ι → List ℕ → K) :
    covD wt A (fun w => ∑ i ∈ s, f i w) = (fun w => ∑ i ∈ s, covD wt A (f i) w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, covD_zero_fun]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, covD_add_fun, ih]

variable {σ : Type*} [Fintype σ]

theorem vPair_nil (G : Matrix σ σ K) (Y Z : List ℕ → σ → K) (hY : Y [] = 0) :
    vPair G Y Z [] = 0 := by
  simp [vPair, convolution_nil, hY]

theorem covD_pair_fun (wt : ℕ → K) (A : List ℕ → K) (G : Matrix σ σ K)
    (Y Z : List ℕ → σ → K) :
    covD wt A (vPair G Y Z) = (fun w =>
      vPair G (covVector wt A Y) Z w + vPair G Y (covVector wt A Z) w) := by
  simp only [vPair_fun, covD_finset_sum_fun, covD_smul_fun, covVector_component]
  funext w
  simp only [covD_convolution, mul_add, Finset.sum_add_distrib]

theorem vPair_add_left_fun (G : Matrix σ σ K) (X Y Z : List ℕ → σ → K) :
    vPair G (fun w => X w + Y w) Z = (fun w => vPair G X Z w + vPair G Y Z w) := by
  simp only [vPair_fun, Pi.add_apply, convolution_add_left_fun]
  funext w
  simp only [mul_add, Finset.sum_add_distrib]

theorem vPair_sub_left_fun (G : Matrix σ σ K) (X Y Z : List ℕ → σ → K) :
    vPair G (fun w => X w - Y w) Z = (fun w => vPair G X Z w - vPair G Y Z w) := by
  simp only [vPair_fun, Pi.sub_apply, convolution_sub_left_fun]
  funext w
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem T0_pair_cyclic (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    {G : Matrix σ σ K} (hG : G.IsSymm) (Y Z : List ℕ → σ → K)
    (hY : Y [] = 0) (hZ : Z [] = 0) : T0 wt c (vPair G Y Z) = T0 wt c (vPair G Z Y) := by
  simp only [T0_pair]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  rw [T0_cyclic wt c ht _ _ (congrFun hY ν) (congrFun hZ μ), hG.apply]

theorem T1_pair_cyclic (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A : List ℕ → K) (hA : A [] = 0) {G : Matrix σ σ K} (hG : G.IsSymm)
    (Y Z : List ℕ → σ → K) (hY : Y [] = 0) (hZ : Z [] = 0) :
    T1 wt c A (vPair G Y Z) = T1 wt c A (vPair G Z Y) +
      2 * T0 wt c (vPair G (covVector wt A Z) Y) := by
  simp only [T1_pair, T0_pair]
  rw [Finset.sum_comm]
  have hc : ∀ μ ν : σ, G ν μ * T1 wt c A (convolution (fun u => Y u ν) (fun u => Z u μ)) =
      G μ ν * T1 wt c A (convolution (fun u => Z u μ) (fun u => Y u ν)) +
      2 * (G μ ν * T0 wt c (convolution (fun u => covVector wt A Z u μ) (fun u => Y u ν))) := by
    intro μ ν
    rw [T1_cyclic wt c ht A _ _ hA (congrFun hY ν) (congrFun hZ μ), hG.apply]
    simp only [covVector_component]
    ring
  simp only [hc, Finset.sum_add_distrib, Finset.mul_sum]

section CharacteristicZero

variable [CharZero K]

theorem T2_pair_cyclic (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A : List ℕ → K) (hA : A [] = 0) {G : Matrix σ σ K} (hG : G.IsSymm)
    (Y Z : List ℕ → σ → K) (hY : Y [] = 0) (hZ : Z [] = 0) :
    T2 wt c A (vPair G Y Z) = T2 wt c A (vPair G Z Y) +
      2 * T1 wt c A (vPair G (covVector wt A Z) Y) +
      2 * T0 wt c (vPair G (covVector wt A (covVector wt A Z)) Y) := by
  simp only [T2_pair, T1_pair, T0_pair]
  rw [Finset.sum_comm]
  have hc : ∀ μ ν : σ, G ν μ * T2 wt c A (convolution (fun u => Y u ν) (fun u => Z u μ)) =
      G μ ν * T2 wt c A (convolution (fun u => Z u μ) (fun u => Y u ν)) +
      2 * (G μ ν * T1 wt c A (convolution (fun u => covVector wt A Z u μ) (fun u => Y u ν))) +
      2 * (G μ ν * T0 wt c (convolution (fun u => covVector wt A (covVector wt A Z) u μ) (fun u => Y u ν))) := by
    intro μ ν
    rw [T2_cyclic wt c ht A _ _ hA (congrFun hY ν) (congrFun hZ μ), hG.apply]
    simp only [covVector_component]
    ring
  simp only [hc, Finset.sum_add_distrib, Finset.mul_sum]

theorem T2_pair_covD (wt vt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A N : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0)
    (G : Matrix σ σ K) (Y Z : List ℕ → σ → K) (hY : Y [] = 0) :
    T2 wt c A (vPair G (covVector vt N Y) Z) + T2 wt c A (vPair G Y (covVector vt N Z)) =
      wordWeight vt c * T2 wt c A (vPair G Y Z) +
      2 * T1 wt c A (convolution (curvature wt vt A N) (vPair G Y Z)) +
      2 * T0 wt c (convolution (covD wt A (curvature wt vt A N)) (vPair G Y Z)) := by
  have h := T2_covD wt vt c ht A N (vPair G Y Z) hA hN (vPair_nil G Y Z hY)
  rw [covD_pair_fun, T2_add] at h
  exact h

end CharacteristicZero

theorem T0_pair_covD (wt vt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A N : List ℕ → K) (_hA : A [] = 0) (hN : N [] = 0)
    (G : Matrix σ σ K) (Y Z : List ℕ → σ → K) (hY : Y [] = 0) :
    T0 wt c (vPair G (covVector vt N Y) Z) + T0 wt c (vPair G Y (covVector vt N Z)) =
      wordWeight vt c * T0 wt c (vPair G Y Z) := by
  have h := T0_covD wt vt c ht N (vPair G Y Z) hN (vPair_nil G Y Z hY)
  rw [covD_pair_fun, T0_add] at h
  exact h

theorem T1_pair_covD (wt vt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A N : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0)
    (G : Matrix σ σ K) (Y Z : List ℕ → σ → K) (hY : Y [] = 0) :
    T1 wt c A (vPair G (covVector vt N Y) Z) + T1 wt c A (vPair G Y (covVector vt N Z)) =
      wordWeight vt c * T1 wt c A (vPair G Y Z) +
      2 * T0 wt c (convolution (curvature wt vt A N) (vPair G Y Z)) := by
  have h := T1_covD wt vt c ht A N (vPair G Y Z) hA hN (vPair_nil G Y Z hY)
  rw [covD_pair_fun, T1_add] at h
  exact h

end YMEYM.ActualYMTracePairing20261003

