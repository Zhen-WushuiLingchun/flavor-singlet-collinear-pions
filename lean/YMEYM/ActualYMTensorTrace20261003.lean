import YMEYM.ActualYMTracePairing20261003
import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMTensorTrace20261003.lean`.
Original SHA-256 `0239affc6a22b980fb97c50208abde6d260edb4d39577ac311166d95e343cd4f`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMTensorTrace20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMFiniteWilson20261003
open ActualYMWilsonTrace20261003 ActualYMVariationalTrace20261003
open ActualYMContractions20261003 ActualYMDifferentialContractions20261003
open ActualYMTraceComponents20261003 ActualYMN1Coefficients20261003
open ActualYMRawDifferential20261003 ActualYMTracePairing20261003
open DiskWordConvolution DiskShufflePrimitive

variable {K σ : Type*} [Field K] [Fintype σ]

def tensorMetric (G : Matrix σ σ K) : Matrix (σ × σ) (σ × σ) K :=
  fun uv xy => G uv.1 xy.1 * G uv.2 xy.2

omit [Fintype σ] in
def packTensor (H : List ℕ → Matrix σ σ K) : List ℕ → (σ × σ) → K :=
  fun w uv => H w uv.1 uv.2

def tPair (G : Matrix σ σ K) (H L : List ℕ → Matrix σ σ K) : List ℕ → K :=
  vPair (tensorMetric G) (packTensor H) (packTensor L)

omit [Fintype σ] in
theorem tensorMetric_symm {G : Matrix σ σ K} (hG : G.IsSymm) : (tensorMetric G).IsSymm := by
  ext uv xy
  simp only [tensorMetric, transpose_apply, hG.apply]

omit [Fintype σ] in
theorem packTensor_nil (H : List ℕ → Matrix σ σ K) (hH : H [] = 0) : packTensor H [] = 0 := by
  ext uv
  simp only [packTensor, hH, Matrix.zero_apply, Pi.zero_apply]

omit [Fintype σ] in
theorem packTensor_cov (wt : ℕ → K) (A : List ℕ → K) (H : List ℕ → Matrix σ σ K) :
    covVector wt A (packTensor H) = packTensor (covTensor wt A H) := rfl

theorem tPair_fun (G : Matrix σ σ K) (H L : List ℕ → Matrix σ σ K) :
    tPair G H L = (fun w => ∑ μ, ∑ ν, ∑ ρ, ∑ τ, G μ ρ * G ν τ *
      convolution (fun u => H u μ ν) (fun u => L u ρ τ) w) := by
  funext w
  simp only [tPair, vPair, Fintype.sum_prod_type, tensorMetric, packTensor]

theorem T0_tensor_cycle (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    {G : Matrix σ σ K} (hG : G.IsSymm) (H L : List ℕ → Matrix σ σ K)
    (hH : H [] = 0) (hL : L [] = 0) : T0 wt c (tPair G H L) = T0 wt c (tPair G L H) :=
  T0_pair_cyclic wt c ht (tensorMetric_symm hG) _ _ (packTensor_nil H hH) (packTensor_nil L hL)

theorem T1_tensor_cycle (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A : List ℕ → K) (hA : A [] = 0) {G : Matrix σ σ K} (hG : G.IsSymm)
    (H L : List ℕ → Matrix σ σ K) (hH : H [] = 0) (hL : L [] = 0) :
    T1 wt c A (tPair G H L) = T1 wt c A (tPair G L H) +
      2 * T0 wt c (tPair G (covTensor wt A L) H) := by
  simpa only [tPair, packTensor_cov] using
    T1_pair_cyclic wt c ht A hA (tensorMetric_symm hG) _ _ (packTensor_nil H hH) (packTensor_nil L hL)

section CharacteristicZero

variable [CharZero K]

theorem T2_tensor_cycle (wt : ℕ → K) (c : List ℕ) (ht : wordWeight wt c = 0)
    (A : List ℕ → K) (hA : A [] = 0) {G : Matrix σ σ K} (hG : G.IsSymm)
    (H L : List ℕ → Matrix σ σ K) (hH : H [] = 0) (hL : L [] = 0) :
    T2 wt c A (tPair G H L) = T2 wt c A (tPair G L H) +
      2 * T1 wt c A (tPair G (covTensor wt A L) H) +
      2 * T0 wt c (tPair G (covTensor wt A (covTensor wt A L)) H) := by
  simpa only [tPair, packTensor_cov] using
    T2_pair_cyclic wt c ht A hA (tensorMetric_symm hG) _ _ (packTensor_nil H hH) (packTensor_nil L hL)

theorem tensor_variation_zero (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0)
    (A N : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0)
    {G : Matrix σ σ K} (hG : G.IsSymm) (H : List ℕ → Matrix σ σ K) (hH : H [] = 0) :
    T0 wt c (tPair G H (covTensor vt N H)) = 0 := by
  have hp := T0_pair_covD wt vt c ht A N hA hN (tensorMetric G) (packTensor H) (packTensor H)
    (packTensor_nil H hH)
  have hc := T0_tensor_cycle wt c ht hG (covTensor vt N H) H (covTensor_nil _ _ _) hH
  simp only [packTensor_cov, hv, zero_mul] at hp
  change T0 wt c (tPair G (covTensor vt N H) H) + T0 wt c (tPair G H (covTensor vt N H)) = 0 at hp
  linear_combination (1 / 2) * hp - (1 / 2) * hc

theorem tensor_variation_one (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0)
    (A N : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0)
    {G : Matrix σ σ K} (hG : G.IsSymm) (H : List ℕ → Matrix σ σ K) (hH : H [] = 0) :
    T1 wt c A (tPair G H (covTensor vt N H)) +
      T0 wt c (tPair G (covTensor wt A H) (covTensor vt N H)) =
      T0 wt c (convolution (curvature wt vt A N) (tPair G H H)) := by
  have hp := T1_pair_covD wt vt c ht A N hA hN (tensorMetric G) (packTensor H) (packTensor H)
    (packTensor_nil H hH)
  have hc := T1_tensor_cycle wt c ht A hA hG (covTensor vt N H) H (covTensor_nil _ _ _) hH
  simp only [packTensor_cov, hv, zero_mul, zero_add] at hp
  change T1 wt c A (tPair G (covTensor vt N H) H) + T1 wt c A (tPair G H (covTensor vt N H)) =
    2 * T0 wt c (convolution (curvature wt vt A N) (tPair G H H)) at hp
  linear_combination (1 / 2) * hp - (1 / 2) * hc

theorem tensor_variation_two (wt vt : ℕ → K) (c : List ℕ)
    (ht : wordWeight wt c = 0) (hv : wordWeight vt c = 0)
    (A N : List ℕ → K) (hA : A [] = 0) (hN : N [] = 0)
    {G : Matrix σ σ K} (hG : G.IsSymm) (H : List ℕ → Matrix σ σ K) (hH : H [] = 0) :
    T2 wt c A (tPair G H (covTensor vt N H)) +
      T1 wt c A (tPair G (covTensor wt A H) (covTensor vt N H)) +
      T0 wt c (tPair G (covTensor wt A (covTensor wt A H)) (covTensor vt N H)) =
      T1 wt c A (convolution (curvature wt vt A N) (tPair G H H)) +
      T0 wt c (convolution (covD wt A (curvature wt vt A N)) (tPair G H H)) := by
  have hp := T2_pair_covD wt vt c ht A N hA hN (tensorMetric G) (packTensor H) (packTensor H)
    (packTensor_nil H hH)
  have hc := T2_tensor_cycle wt c ht A hA hG (covTensor vt N H) H (covTensor_nil _ _ _) hH
  simp only [packTensor_cov, hv, zero_mul, zero_add] at hp
  change T2 wt c A (tPair G (covTensor vt N H) H) + T2 wt c A (tPair G H (covTensor vt N H)) =
    2 * T1 wt c A (convolution (curvature wt vt A N) (tPair G H H)) +
      2 * T0 wt c (convolution (covD wt A (curvature wt vt A N)) (tPair G H H)) at hp
  linear_combination (1 / 2) * hp - (1 / 2) * hc

end CharacteristicZero

end YMEYM.ActualYMTensorTrace20261003

