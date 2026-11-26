import YMEYM.ActualYMRawContractions20261003
import YMEYM.ActualYMTensorTrace20261003
import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMDifferentialContractions20261003
import YMEYM.ActualYMFiniteWilson20261003
import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMT8Dictionary20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMTracePairing20261003
import YMEYM.ActualYMVariationalTrace20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskKernelRows
import YMEYM.DiskShufflePrimitive
import YMEYM.DiskWeightedInsertion
import YMEYM.DiskWordConvolution
import YMEYM.TensorGenerators275
import YMEYM.TensorWardF4285Field

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMTensorIntegration20261003.lean`.
Original SHA-256 `8818a4a88c9729855fe15b886ce520292c8cd533ffe145da5abf18dffd72a0a9`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMTensorIntegration20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMFiniteWilson20261003
open ActualYMWilsonTrace20261003 ActualYMVariationalTrace20261003
open ActualYMContractions20261003 ActualYMDifferentialContractions20261003
open ActualYMTraceComponents20261003 ActualYMN1Coefficients20261003
open ActualYMRawDifferential20261003 ActualYMTracePairing20261003
open ActualYMTensorTrace20261003 ActualYMRawContractions20261003
open DiskWordConvolution DiskShufflePrimitive

variable {K σ : Type*} [Field K] [Fintype σ]

omit [Fintype σ] in
def RawSkew (H : List ℕ → Matrix σ σ K) : Prop :=
  ∀ w μ ν, H w μ ν = -H w ν μ

omit [Fintype σ] in
theorem rawSkew_field (p : ℕ → σ → K) (J : List ℕ → σ → K) : RawSkew (fieldRawWith p J) :=
  raw_skew p J

omit [Fintype σ] in
theorem rawSkew_covTensor (wt : ℕ → K) (A : List ℕ → K)
    {H : List ℕ → Matrix σ σ K} (hH : RawSkew H) : RawSkew (covTensor wt A H) := by
  intro w μ ν
  have hh : (fun u => H u μ ν) = (fun u => (-1 : K) * H u ν μ) := by
    funext u
    rw [hH u μ ν]
    ring
  change covD wt A (fun u => H u μ ν) w = -covD wt A (fun u => H u ν μ) w
  rw [hh, covD_smul_fun]
  ring

omit [Fintype σ] in
def wedgeD (p : ℕ → σ → K) (J E : List ℕ → σ → K) : List ℕ → Matrix σ σ K :=
  fun w μ ν => covD (fun i => p i μ) (fun u => J u μ) (fun u => E u ν) w -
    covD (fun i => p i ν) (fun u => J u ν) (fun u => E u μ) w

theorem raw_bianchi_tensor {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0) (k : σ → K) :
    covTensor (fun i => dot G k (p i)) (connection G J k) (fieldRawWith p J) =
      wedgeD p J (response G p J k) := by
  funext w μ ν
  exact raw_bianchi hG p J hJ k μ ν w

def dPair (G : Matrix σ σ K) (p : ℕ → σ → K) (J : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) (E : List ℕ → σ → K) : List ℕ → K :=
  fun w => ∑ ν, ∑ τ, ∑ μ, ∑ ρ, G ν τ * G μ ρ * convolution
    (fun u => H u μ ν) (covD (fun i => p i ρ) (fun u => J u ρ) (fun u => E u τ)) w

theorem sum4_interleave (f : σ → σ → σ → σ → K) :
    (∑ μ, ∑ ν, ∑ ρ, ∑ τ, f μ ν ρ τ) = ∑ ν, ∑ τ, ∑ μ, ∑ ρ, f μ ν ρ τ := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ν _
  calc
    (∑ μ, ∑ ρ, ∑ τ, f μ ν ρ τ) = ∑ μ, ∑ τ, ∑ ρ, f μ ν ρ τ := by
      apply Finset.sum_congr rfl
      intro μ _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sum4_swap_pairs (f : σ → σ → σ → σ → K) :
    (∑ μ, ∑ ν, ∑ ρ, ∑ τ, f μ ν ρ τ) = ∑ μ, ∑ ν, ∑ ρ, ∑ τ, f ν μ τ ρ := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  exact Finset.sum_comm

theorem tPair_wedgeD (G : Matrix σ σ K) (p : ℕ → σ → K) (J : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) (hH : RawSkew H) (E : List ℕ → σ → K) :
    tPair G H (wedgeD p J E) = (fun w => 2 * dPair G p J H E w) := by
  funext w
  have hd : ∀ ρ τ : σ, (fun u => wedgeD p J E u ρ τ) =
      (fun u => covD (fun i => p i ρ) (fun v => J v ρ) (fun v => E v τ) u -
        covD (fun i => p i τ) (fun v => J v τ) (fun v => E v ρ) u) := by intros; rfl
  simp only [tPair_fun, hd, convolution_sub_right_fun, mul_sub, Finset.sum_sub_distrib]
  have hs : (∑ μ, ∑ ν, ∑ ρ, ∑ τ, G μ ρ * G ν τ * convolution
      (fun u => H u μ ν) (covD (fun i => p i τ) (fun v => J v τ) (fun v => E v ρ)) w) =
      -(∑ μ, ∑ ν, ∑ ρ, ∑ τ, G μ ρ * G ν τ * convolution
        (fun u => H u μ ν) (covD (fun i => p i ρ) (fun v => J v ρ) (fun v => E v τ)) w) := by
    rw [sum4_swap_pairs]
    have hh : ∀ μ ν : σ, (fun u => H u ν μ) = (fun u => (-1 : K) * H u μ ν) := by
      intro μ ν
      funext u
      rw [hH u ν μ]
      ring
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro μ _
    apply Finset.sum_congr rfl
    intro ν _
    apply Finset.sum_congr rfl
    intro ρ _
    apply Finset.sum_congr rfl
    intro τ _
    rw [hh μ ν, convolution_smul_left_fun]
    ring
  rw [hs]
  have hi := sum4_interleave (fun μ ν ρ τ => G μ ρ * G ν τ * convolution
    (fun u => H u μ ν) (covD (fun i => p i ρ) (fun v => J v ρ) (fun v => E v τ)) w)
  have he : (∑ ν, ∑ τ, ∑ μ, ∑ ρ, G μ ρ * G ν τ * convolution
      (fun u => H u μ ν) (covD (fun i => p i ρ) (fun v => J v ρ) (fun v => E v τ)) w) =
      dPair G p J H E w := by
    unfold dPair
    apply Finset.sum_congr rfl
    intro ν _
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro μ _
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  rw [hi, he]
  ring

def leftTensorProduct (G : Matrix σ σ K) (B : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) : List ℕ → σ → K :=
  fun w ν => ∑ μ, ∑ ρ, G μ ρ * convolution (fun u => B u ρ) (fun u => H u μ ν) w

def rightTensorProduct (G : Matrix σ σ K) (H : List ℕ → Matrix σ σ K)
    (B : List ℕ → σ → K) : List ℕ → σ → K :=
  fun w ν => ∑ μ, ∑ ρ, G μ ρ * convolution (fun u => H u μ ν) (fun u => B u ρ) w

def X (G : Matrix σ σ K) (B : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) (E : List ℕ → σ → K) : List ℕ → K :=
  vPair G (leftTensorProduct G B H) E

def Y (G : Matrix σ σ K) (B : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) (E : List ℕ → σ → K) : List ℕ → K :=
  vPair G (rightTensorProduct G H B) E

theorem tensorComm_fun (G : Matrix σ σ K) (B : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) : tensorComm G B H = (fun w =>
      leftTensorProduct G B H w - rightTensorProduct G H B w) := by
  funext w ν
  simp only [tensorComm, DiskWordConvolution.commutator, mul_sub,
    Finset.sum_sub_distrib, leftTensorProduct, rightTensorProduct, Pi.sub_apply]

theorem pair_tensorComm_fun (G : Matrix σ σ K) (B : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) (E : List ℕ → σ → K) :
    vPair G (tensorComm G B H) E = (fun w => X G B H E w - Y G B H E w) := by
  rw [tensorComm_fun, vPair_sub_left_fun]
  rfl

theorem vPair_smul_left_fun (G : Matrix σ σ K) (B E : List ℕ → σ → K) (s : K) :
    vPair G (fun w => s • B w) E = (fun w => s * vPair G B E w) := by
  simp only [vPair_fun, Pi.smul_apply, smul_eq_mul, convolution_smul_left_fun]
  funext w
  simp only [Finset.mul_sum, mul_left_comm]

theorem rawContract_neg_fun (G : Matrix σ σ K) (k : σ → K)
    (H : List ℕ → Matrix σ σ K) : rawContract G (-k) H = (fun w => (-1 : K) • rawContract G k H w) := by
  funext w ν
  simp only [rawContract, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ρ _
  ring

omit [Fintype σ] in
theorem convolution_finset_sum_left_fun {ι : Type*} (s : Finset ι)
    (f : ι → List ℕ → K) (g : List ℕ → K) :
    convolution (fun w => ∑ i ∈ s, f i w) g = (fun w => ∑ i ∈ s, convolution (f i) g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, convolution_zero_left_fun]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, convolution_add_left_fun, ih]

omit [Fintype σ] in
theorem covD_convolution_fun (wt : ℕ → K) (A f g : List ℕ → K) :
    covD wt A (convolution f g) = (fun w =>
      convolution (covD wt A f) g w + convolution f (covD wt A g) w) := by
  funext w
  exact covD_convolution wt A f g w

theorem dPair_fun (G : Matrix σ σ K) (p : ℕ → σ → K) (J : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) (E : List ℕ → σ → K) :
    dPair G p J H E = (fun w => ∑ ν, ∑ τ, ∑ μ, ∑ ρ, G ν τ * G μ ρ * convolution
      (fun u => H u μ ν) (covD (fun i => p i ρ) (fun u => J u ρ) (fun u => E u τ)) w) := rfl

theorem X_fun (G : Matrix σ σ K) (B : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) (E : List ℕ → σ → K) :
    X G B H E = (fun w => ∑ ν, ∑ τ, ∑ μ, ∑ ρ, G ν τ * G μ ρ * convolution
      (fun u => B u ρ) (convolution (fun u => H u μ ν) (fun u => E u τ)) w) := by
  simp only [X, vPair_fun, leftTensorProduct, convolution_finset_sum_left_fun,
    convolution_smul_left_fun, convolution_assoc_fun]
  funext w
  simp only [Finset.mul_sum, mul_assoc]

theorem pair_rawDiv_fun (G : Matrix σ σ K) (p : ℕ → σ → K) (J : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) (E : List ℕ → σ → K) :
    vPair G (rawDiv G p J H) E = (fun w => ∑ ν, ∑ τ, ∑ μ, ∑ ρ, G ν τ * G μ ρ * convolution
      (covD (fun i => p i ρ) (fun u => J u ρ) (fun u => H u μ ν)) (fun u => E u τ) w) := by
  simp only [vPair_fun, rawDiv_component_fun, convolution_finset_sum_left_fun, convolution_smul_left_fun]
  funext w
  simp only [Finset.mul_sum, mul_assoc]

theorem pair_rawContract_fun (G : Matrix σ σ K) (k : σ → K)
    (H : List ℕ → Matrix σ σ K) (E : List ℕ → σ → K) :
    vPair G (rawContract G k H) E = (fun w => ∑ ν, ∑ τ, ∑ μ, ∑ ρ, (G ν τ * G μ ρ * k ρ) * convolution
      (fun u => H u μ ν) (fun u => E u τ) w) := by
  simp only [vPair_fun, rawContract_component_fun, convolution_finset_sum_left_fun, convolution_smul_left_fun]
  funext w
  simp only [Finset.mul_sum, mul_assoc]

theorem T0_dPair {G : Matrix σ σ K} (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (hJ : J [] = 0) (k : σ → K) (c : List ℕ)
    (ht : wordWeight (fun i => dot G k (p i)) c = 0)
    (H : List ℕ → Matrix σ σ K) (hH : H [] = 0) (E : List ℕ → σ → K) :
    T0 (fun i => dot G k (p i)) c (dPair G p J H E) =
      T0 (fun i => dot G k (p i)) c (vPair G (rawContract G (mom p c) H) E) -
      T0 (fun i => dot G k (p i)) c (vPair G (rawDiv G p J H) E) := by
  have hc : ∀ ν τ μ ρ : σ, G ν τ * G μ ρ * T0 (fun i => dot G k (p i)) c (convolution
      (fun u => H u μ ν) (covD (fun i => p i ρ) (fun u => J u ρ) (fun u => E u τ))) =
      (G ν τ * G μ ρ * mom p c ρ) * T0 (fun i => dot G k (p i)) c
        (convolution (fun u => H u μ ν) (fun u => E u τ)) -
      G ν τ * G μ ρ * T0 (fun i => dot G k (p i)) c (convolution
        (covD (fun i => p i ρ) (fun u => J u ρ) (fun u => H u μ ν)) (fun u => E u τ)) := by
    intro ν τ μ ρ
    have hp := T0_covD (fun i => dot G k (p i)) (fun i => p i ρ) c ht (fun u => J u ρ)
      (convolution (fun u => H u μ ν) (fun u => E u τ)) (congrFun hJ ρ)
        (by simp only [convolution_nil, hH, Matrix.zero_apply, zero_mul])
    rw [covD_convolution_fun, T0_add, wordWeight_coordinate] at hp
    linear_combination (G ν τ * G μ ρ) * hp
  simp only [dPair_fun, pair_rawContract_fun, pair_rawDiv_fun, T0_finset_sum, T0_smul, hc,
    Finset.sum_sub_distrib]

theorem T1_dPair {G : Matrix σ σ K} (hG : G.IsSymm) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (hJ : J [] = 0) (k : σ → K) (c : List ℕ)
    (ht : wordWeight (fun i => dot G k (p i)) c = 0)
    (H : List ℕ → Matrix σ σ K) (hH : H [] = 0) (E : List ℕ → σ → K) :
    T1 (fun i => dot G k (p i)) c (connection G J k) (dPair G p J H E) =
      T1 (fun i => dot G k (p i)) c (connection G J k) (vPair G (rawContract G (mom p c) H) E) -
      T1 (fun i => dot G k (p i)) c (connection G J k) (vPair G (rawDiv G p J H) E) +
      2 * T0 (fun i => dot G k (p i)) c (X G (response G p J k) H E) := by
  have hc : ∀ ν τ μ ρ : σ, G ν τ * G μ ρ * T1 (fun i => dot G k (p i)) c (connection G J k) (convolution
      (fun u => H u μ ν) (covD (fun i => p i ρ) (fun u => J u ρ) (fun u => E u τ))) =
      (G ν τ * G μ ρ * mom p c ρ) * T1 (fun i => dot G k (p i)) c (connection G J k)
        (convolution (fun u => H u μ ν) (fun u => E u τ)) -
      G ν τ * G μ ρ * T1 (fun i => dot G k (p i)) c (connection G J k) (convolution
        (covD (fun i => p i ρ) (fun u => J u ρ) (fun u => H u μ ν)) (fun u => E u τ)) +
      2 * (G ν τ * G μ ρ * T0 (fun i => dot G k (p i)) c
        (convolution (fun u => response G p J k u ρ) (convolution (fun u => H u μ ν) (fun u => E u τ)))) := by
    intro ν τ μ ρ
    have hp := T1_covD (fun i => dot G k (p i)) (fun i => p i ρ) c ht
      (connection G J k) (fun u => J u ρ)
      (convolution (fun u => H u μ ν) (fun u => E u τ))
        (by rw [connection, hJ, dot_zero_right]) (congrFun hJ ρ)
          (by simp only [convolution_nil, hH, Matrix.zero_apply, zero_mul])
    rw [covD_convolution_fun, T1_add, wordWeight_coordinate,
      curvature_response_component_fun hG p J hJ k ρ] at hp
    linear_combination (G ν τ * G μ ρ) * hp
  simp only [dPair_fun, pair_rawContract_fun, pair_rawDiv_fun, X_fun,
    T1_finset_sum, T1_smul, T0_finset_sum, T0_smul, hc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

section CharacteristicZero

variable [CharZero K]

theorem T2_dPair {G : Matrix σ σ K} (hG : G.IsSymm) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (hJ : J [] = 0) (k : σ → K) (c : List ℕ)
    (ht : wordWeight (fun i => dot G k (p i)) c = 0)
    (H : List ℕ → Matrix σ σ K) (hH : H [] = 0) (E : List ℕ → σ → K) :
    T2 (fun i => dot G k (p i)) c (connection G J k) (dPair G p J H E) =
      T2 (fun i => dot G k (p i)) c (connection G J k) (vPair G (rawContract G (mom p c) H) E) -
      T2 (fun i => dot G k (p i)) c (connection G J k) (vPair G (rawDiv G p J H) E) +
      2 * T1 (fun i => dot G k (p i)) c (connection G J k) (X G (response G p J k) H E) +
      2 * T0 (fun i => dot G k (p i)) c
        (X G (covVector (fun i => dot G k (p i)) (connection G J k) (response G p J k)) H E) := by
  have hc : ∀ ν τ μ ρ : σ, G ν τ * G μ ρ * T2 (fun i => dot G k (p i)) c (connection G J k) (convolution
      (fun u => H u μ ν) (covD (fun i => p i ρ) (fun u => J u ρ) (fun u => E u τ))) =
      (G ν τ * G μ ρ * mom p c ρ) * T2 (fun i => dot G k (p i)) c (connection G J k)
        (convolution (fun u => H u μ ν) (fun u => E u τ)) -
      G ν τ * G μ ρ * T2 (fun i => dot G k (p i)) c (connection G J k) (convolution
        (covD (fun i => p i ρ) (fun u => J u ρ) (fun u => H u μ ν)) (fun u => E u τ)) +
      2 * (G ν τ * G μ ρ * T1 (fun i => dot G k (p i)) c (connection G J k)
        (convolution (fun u => response G p J k u ρ) (convolution (fun u => H u μ ν) (fun u => E u τ)))) +
      2 * (G ν τ * G μ ρ * T0 (fun i => dot G k (p i)) c
        (convolution (covD (fun i => dot G k (p i)) (connection G J k) (fun u => response G p J k u ρ))
          (convolution (fun u => H u μ ν) (fun u => E u τ)))) := by
    intro ν τ μ ρ
    have hp := T2_covD (fun i => dot G k (p i)) (fun i => p i ρ) c ht
      (connection G J k) (fun u => J u ρ)
      (convolution (fun u => H u μ ν) (fun u => E u τ))
        (by rw [connection, hJ, dot_zero_right]) (congrFun hJ ρ)
          (by simp only [convolution_nil, hH, Matrix.zero_apply, zero_mul])
    rw [covD_convolution_fun, T2_add, wordWeight_coordinate,
      curvature_response_component_fun hG p J hJ k ρ] at hp
    linear_combination (G ν τ * G μ ρ) * hp
  simp only [dPair_fun, pair_rawContract_fun, pair_rawDiv_fun, X_fun, covVector_component,
    T2_finset_sum, T2_smul, T1_finset_sum, T1_smul, T0_finset_sum, T0_smul, hc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

end CharacteristicZero

end YMEYM.ActualYMTensorIntegration20261003

