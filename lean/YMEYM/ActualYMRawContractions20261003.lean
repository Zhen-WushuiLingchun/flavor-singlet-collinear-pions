import YMEYM.ActualYMProperSupport20261003
import YMEYM.ActualYMTracePairing20261003
import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMCovariant20261003
import YMEYM.ActualYMDifferentialContractions20261003
import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMT8Dictionary20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskWordConvolution
import YMEYM.TensorGenerators275
import YMEYM.TensorSpecialization281Rel
import YMEYM.TensorWardF4285Field

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMRawContractions20261003.lean`.
Original SHA-256 `b5365d1f617bc88b9722590c4c8eeb057c840ab691f73496e53d3452e6744dd7`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMRawContractions20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMCovariant20261003 ActualYMWordDifferential20261003
open ActualYMFiniteWilson20261003 ActualYMContractions20261003
open ActualYMDifferentialContractions20261003 ActualYMTraceComponents20261003
open ActualYMRawDifferential20261003 ActualYMTracePairing20261003
open ActualYMProperSupport20261003 DiskWordConvolution DiskShufflePrimitive

variable {K σ : Type*} [Field K] [Fintype σ]

def rawContract (G : Matrix σ σ K) (k : σ → K) (H : List ℕ → Matrix σ σ K) :
    List ℕ → σ → K := fun w ν => ∑ μ, ∑ α, G μ α * k α * H w μ ν

theorem rawContract_component_fun (G : Matrix σ σ K) (k : σ → K)
    (H : List ℕ → Matrix σ σ K) (ν : σ) : (fun w => rawContract G k H w ν) =
    (fun w => ∑ μ, ∑ α, G μ α * k α * H w μ ν) := rfl

theorem rawContract_field (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (k : σ → K) :
    rawContract G k (fieldRawWith p J) = response G p J k := by
  funext w ν
  simp only [rawContract, response, fieldWith, ← Matrix.mulVec_mulVec,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Pi.neg_apply,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro α _
  rw [raw_skew p J w μ ν]
  ring

theorem rawContract_covTensor (wt : ℕ → K) (A : List ℕ → K)
    (G : Matrix σ σ K) (k : σ → K) (H : List ℕ → Matrix σ σ K) :
    rawContract G k (covTensor wt A H) = covVector wt A (rawContract G k H) := by
  funext w ν
  rw [show covVector wt A (rawContract G k H) w ν =
      covD wt A (fun u => rawContract G k H u ν) w by rfl,
    rawContract_component_fun, covD_finset_sum_fun]
  simp only [covD_finset_sum_fun, covD_smul_fun, rawContract, covTensor]

def tensorComm (G : Matrix σ σ K) (B : List ℕ → σ → K) (H : List ℕ → Matrix σ σ K) :
    List ℕ → σ → K := fun w ν => ∑ μ, ∑ α, G μ α *
      DiskWordConvolution.commutator (fun u => B u α) (fun u => H u μ ν) w

theorem rawDiv_component_fun (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (H : List ℕ → Matrix σ σ K) (ν : σ) :
    (fun w => rawDiv G p J H w ν) = (fun w => ∑ μ, ∑ α, G μ α *
      covD (fun i => p i α) (fun u => J u α) (fun u => H u μ ν) w) := rfl

theorem rawDiv_kappa {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0)
    (k : σ → K) (H : List ℕ → Matrix σ σ K) :
    rawDiv G p J (covTensor (fun i => dot G k (p i)) (connection G J k) H) = (fun w =>
      covVector (fun i => dot G k (p i)) (connection G J k) (rawDiv G p J H) w +
      tensorComm G (response G p J k) H w) := by
  funext w ν
  simp only [Pi.add_apply]
  rw [show covVector (fun i => dot G k (p i)) (connection G J k) (rawDiv G p J H) w ν =
      covD (fun i => dot G k (p i)) (connection G J k) (fun u => rawDiv G p J H u ν) w by rfl,
    rawDiv_component_fun, covD_finset_sum_fun]
  simp only [rawDiv, covTensor_component, coordinate_kappa_commute hG p J hJ k,
    covD_finset_sum_fun, covD_smul_fun, tensorComm,
    mul_add, Finset.sum_add_distrib]

theorem rawDiv_kappa_twice {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0)
    (k : σ → K) (H : List ℕ → Matrix σ σ K) :
    rawDiv G p J (covTensor (fun i => dot G k (p i)) (connection G J k)
      (covTensor (fun i => dot G k (p i)) (connection G J k) H)) = (fun w =>
        covVector (fun i => dot G k (p i)) (connection G J k)
          (covVector (fun i => dot G k (p i)) (connection G J k) (rawDiv G p J H)) w +
        (2 : K) • tensorComm G (response G p J k)
          (covTensor (fun i => dot G k (p i)) (connection G J k) H) w +
        tensorComm G (covVector (fun i => dot G k (p i)) (connection G J k) (response G p J k)) H w) := by
  funext w ν
  change rawDiv G p J (covTensor (fun i => dot G k (p i)) (connection G J k)
      (covTensor (fun i => dot G k (p i)) (connection G J k) H)) w ν =
    covD (fun i => dot G k (p i)) (connection G J k)
      (covD (fun i => dot G k (p i)) (connection G J k) (fun u => rawDiv G p J H u ν)) w +
    2 * tensorComm G (response G p J k) (covTensor (fun i => dot G k (p i)) (connection G J k) H) w ν +
    tensorComm G (covVector (fun i => dot G k (p i)) (connection G J k) (response G p J k)) H w ν
  rw [rawDiv_component_fun]
  simp only [covD_finset_sum_fun, covD_smul_fun]
  simp only [rawDiv, covTensor_component, coordinate_kappa_twice hG p J hJ k,
    covVector_component, tensorComm, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_left_comm]

end YMEYM.ActualYMRawContractions20261003

