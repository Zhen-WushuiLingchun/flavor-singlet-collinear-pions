import YMEYM.ActualYMBlockContractions20261003
import YMEYM.ActualYMQuadraticCoefficients20261003
import YMEYM.ActualYMDifferentialContractions20261003
import YMEYM.ActualYMFiniteWilson20261003
import YMEYM.ActualYMN1Coefficients20261003
import YMEYM.ActualYMProperSupport20261003
import YMEYM.ActualYMRawContractions20261003
import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMTensorIntegration20261003
import YMEYM.ActualYMTensorTrace20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMTracePairing20261003
import YMEYM.ActualYMVariationalTrace20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.DiskWeightedInsertion
import YMEYM.DiskWordConvolution
import YMEYM.F4RowInterface20261003
import YMEYM.TensorGenerators275

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMCubicAuxiliaries20261003.lean`.
Original SHA-256 `51e7affaf7545529a979505b771571a9f803f8dbf75dc04bc5d4595b1e16c4de`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.ActualYMCubicAuxiliaries20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMFiniteWilson20261003
open ActualYMWilsonTrace20261003 ActualYMVariationalTrace20261003
open ActualYMContractions20261003 ActualYMDifferentialContractions20261003
open ActualYMTraceComponents20261003 ActualYMN1Coefficients20261003
open ActualYMRawDifferential20261003 ActualYMTracePairing20261003 ActualYMProperSupport20261003
open ActualYMTensorTrace20261003 ActualYMRawContractions20261003 ActualYMTensorIntegration20261003
open ActualYMQuadraticCoefficients20261003 ActualYMRowReroot20261003
open ActualYMBlockContractions20261003
open DiskWordConvolution DiskShufflePrimitive F4RowInterface20261003 CayleyRowIdentity

variable {K σ : Type*} [Field K] [Fintype σ]

omit [Fintype σ] in
def scalarCommTensor (n : List ℕ → K) (H : List ℕ → Matrix σ σ K) : List ℕ → Matrix σ σ K :=
  fun w μ ν => DiskWordConvolution.commutator n (fun u => H u μ ν) w

omit [Fintype σ] in
theorem convolution_finset_sum_right_fun {ι : Type*} (s : Finset ι)
    (f : List ℕ → K) (g : ι → List ℕ → K) :
    convolution f (fun w => ∑ i ∈ s, g i w) = (fun w => ∑ i ∈ s, convolution f (g i) w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, convolution_zero_right_fun]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, convolution_add_right_fun, ih]

theorem T0_tensor_commutator (base : ℕ → K) (c : List ℕ) (ht : wordWeight base c = 0)
    {G : Matrix σ σ K} (hG : G.IsSymm) (n : List ℕ → K) (hn : n [] = 0)
    (H L : List ℕ → Matrix σ σ K) (hH : H [] = 0) (_hL : L [] = 0) :
    T0 base c (tPair G H (scalarCommTensor n L)) =
      T0 base c (convolution n (tPair G L H)) - T0 base c (convolution n (tPair G H L)) := by
  have hc : ∀ μ ν ρ τ : σ, T0 base c (convolution (fun u => H u μ ν)
      (DiskWordConvolution.commutator n (fun u => L u ρ τ))) =
      T0 base c (convolution n (convolution (fun u => L u ρ τ) (fun u => H u μ ν))) -
      T0 base c (convolution n (convolution (fun u => H u μ ν) (fun u => L u ρ τ))) := by
    intro μ ν ρ τ
    have hHL : convolution (fun u => H u μ ν) (fun u => L u ρ τ) [] = 0 := by
      simp only [convolution_nil, hH, Matrix.zero_apply, zero_mul]
    have hnL : convolution n (fun u => L u ρ τ) [] = 0 := by
      rw [convolution_nil, hn, zero_mul]
    rw [commutator_fun, convolution_sub_right_fun, T0_sub,
      T0_cyclic base c ht (fun u => H u μ ν) (convolution n (fun u => L u ρ τ))
        (by rw [hH]; rfl) hnL, convolution_assoc_fun]
    rw [← convolution_assoc_fun (fun u => H u μ ν) (fun u => L u ρ τ) n,
      T0_cyclic base c ht _ n hHL hn]
  have hr : tPair G H (scalarCommTensor n L) = (fun w => ∑ μ, ∑ ν, ∑ ρ, ∑ τ,
      G μ ρ * G ν τ * convolution (fun u => H u μ ν)
        (DiskWordConvolution.commutator n (fun u => L u ρ τ)) w) := by
    simp only [tPair_fun, scalarCommTensor]
  have hp : ∀ Y Z : List ℕ → Matrix σ σ K, convolution n (tPair G Y Z) =
      (fun w => ∑ μ, ∑ ν, ∑ ρ, ∑ τ, G μ ρ * G ν τ *
        convolution n (convolution (fun u => Y u μ ν) (fun u => Z u ρ τ)) w) := by
    intro Y Z
    simp only [tPair_fun, convolution_finset_sum_right_fun, convolution_smul_right_fun]
  rw [hr, hp L H, hp H L]
  simp only [T0_finset_sum, T0_smul, hc, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [sum4_outer_swap]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro τ _
  rw [hG.apply ρ μ, hG.apply τ ν]

theorem tPair_sub_right_fun (G : Matrix σ σ K) (H L M : List ℕ → Matrix σ σ K) :
    tPair G H (fun w => L w - M w) = (fun w => tPair G H L w - tPair G H M w) := by
  simp only [tPair_fun, Matrix.sub_apply, convolution_sub_right_fun]
  funext w
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem T0_tensor_kappa (base : ℕ → K) (c : List ℕ) (ht : wordWeight base c = 0)
    (Ak : List ℕ → K) (hA : Ak [] = 0) (G : Matrix σ σ K)
    (H L : List ℕ → Matrix σ σ K) (hH : H [] = 0) :
    T0 base c (tPair G (covTensor base Ak H) L) +
      T0 base c (tPair G H (covTensor base Ak L)) = 0 := by
  have hp := T0_pair_covD base base c ht Ak Ak hA hA (tensorMetric G)
    (packTensor H) (packTensor L) (packTensor_nil H hH)
  simpa only [packTensor_cov, ht, zero_mul, tPair] using hp

theorem actual_kappa_epsilon_commute {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    covTensor (wt G p a) (A G p e a) (covTensor (vt G p e a) (N G p e a) (F G p e)) =
      (fun w => covTensor (vt G p e a) (N G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)) w -
        scalarCommTensor (fun u => dot G (e a) (B G p e a u)) (F G p e) w) := by
  funext w μ ν
  have hp := covD_commutator (wt G p a) (vt G p e a) (A G p e a) (N G p e a)
    (fun u => F G p e u μ ν) w
  rw [curvature_response_fun h.1 p _ (current_nil G p e)] at hp
  change covD (wt G p a) (A G p e a) (covD (vt G p e a) (N G p e a) (fun u => F G p e u μ ν)) w =
    covD (vt G p e a) (N G p e a) (covD (wt G p a) (A G p e a) (fun u => F G p e u μ ν)) w -
      DiskWordConvolution.commutator (fun u => dot G (e a) (B G p e a u)) (fun u => F G p e u μ ν) w
  linear_combination hp

theorem covD_tPair_fun (base : ℕ → K) (Ak : List ℕ → K) (G : Matrix σ σ K)
    (H L : List ℕ → Matrix σ σ K) :
    covD base Ak (tPair G H L) = (fun w =>
      tPair G (covTensor base Ak H) L w + tPair G H (covTensor base Ak L) w) := by
  simpa only [tPair, packTensor_cov] using covD_pair_fun base Ak (tensorMetric G) (packTensor H) (packTensor L)

theorem T0_three_slot_gradient (base : ℕ → K) (c : List ℕ) (ht : wordWeight base c = 0)
    (Ak : List ℕ → K) (hA : Ak [] = 0) (G : Matrix σ σ K)
    (n : List ℕ → K) (hn : n [] = 0) (H L : List ℕ → Matrix σ σ K) :
    T0 base c (convolution (covD base Ak n) (tPair G H L)) +
      T0 base c (convolution n (tPair G (covTensor base Ak H) L)) +
      T0 base c (convolution n (tPair G H (covTensor base Ak L))) = 0 := by
  have hp := T0_kappa_zero base c ht Ak (convolution n (tPair G H L)) hA
    (by rw [convolution_nil, hn, zero_mul])
  rw [covD_convolution_fun, covD_tPair_fun, convolution_add_right_fun, T0_add, T0_add] at hp
  simpa only [add_assoc] using hp

theorem actual_three_slot_gradient {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    T0 (wt G p a) (W ++ [b])
        (convolution (covD (wt G p a) (A G p e a) (fun u => dot G (e a) (B G p e a u))) (tPair G (F G p e) (F G p e))) +
      T0 (wt G p a) (W ++ [b]) (convolution (fun u => dot G (e a) (B G p e a u))
        (tPair G (covTensor (wt G p a) (A G p e a) (F G p e)) (F G p e))) +
      T0 (wt G p a) (W ++ [b]) (convolution (fun u => dot G (e a) (B G p e a u))
        (tPair G (F G p e) (covTensor (wt G p a) (A G p e a) (F G p e)))) = 0 :=
  T0_three_slot_gradient _ _ (actual_base_weight_zero h) _ (A_nil _ _ _ _) _ _
    (by rw [B, response_nil, dot_zero_right]) _ _

section CharacteristicZero

variable [CharZero K]

theorem actual_cubic_D {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    T0 (wt G p a) (W ++ [b])
      (tPair G (covTensor (wt G p a) (A G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)))
        (covTensor (vt G p e a) (N G p e a) (F G p e))) =
      T0 (wt G p a) (W ++ [b]) (convolution (fun u => dot G (e a) (B G p e a u))
        (tPair G (F G p e) (covTensor (wt G p a) (A G p e a) (F G p e)))) -
      T0 (wt G p a) (W ++ [b]) (convolution (fun u => dot G (e a) (B G p e a u))
        (tPair G (covTensor (wt G p a) (A G p e a) (F G p e)) (F G p e))) := by
  have hi := T0_tensor_kappa (wt G p a) (W ++ [b]) (actual_base_weight_zero h)
    (A G p e a) (A_nil _ _ _ _) G (covTensor (wt G p a) (A G p e a) (F G p e))
      (covTensor (vt G p e a) (N G p e a) (F G p e)) (covTensor_nil _ _ _)
  rw [actual_kappa_epsilon_commute h, tPair_sub_right_fun, T0_sub] at hi
  have hv := tensor_variation_zero (wt G p a) (vt G p e a) (W ++ [b])
    (actual_base_weight_zero h) (actual_eps_weight_zero h) (A G p e a) (N G p e a)
      (A_nil _ _ _ _) (N_nil _ _ _ _) h.1 (covTensor (wt G p a) (A G p e a) (F G p e))
        (covTensor_nil _ _ _)
  have hc := T0_tensor_commutator (wt G p a) (W ++ [b]) (actual_base_weight_zero h) h.1
    (fun u => dot G (e a) (B G p e a u)) (by rw [B, response_nil, dot_zero_right])
      (covTensor (wt G p a) (A G p e a) (F G p e)) (F G p e) (covTensor_nil _ _ _) (raw_nil _ _)
  linear_combination hi - hv + hc

theorem actual_cubic_T2 {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    T0 (wt G p a) (W ++ [b])
      (vPair G (covVector (wt G p a) (A G p e a) (covVector (wt G p a) (A G p e a) (B G p e a))) (E G p e a)) =
      -(1 / 2) * T0 (wt G p a) (W ++ [b])
        (tPair G (covTensor (wt G p a) (A G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)))
          (covTensor (vt G p e a) (N G p e a) (F G p e))) -
      2 * (T0 (wt G p a) (W ++ [b])
          (X G (B G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)) (E G p e a)) -
        T0 (wt G p a) (W ++ [b])
          (Y G (B G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)) (E G p e a))) -
      (T0 (wt G p a) (W ++ [b])
          (X G (covVector (wt G p a) (A G p e a) (B G p e a)) (F G p e) (E G p e a)) -
        T0 (wt G p a) (W ++ [b])
          (Y G (covVector (wt G p a) (A G p e a) (B G p e a)) (F G p e) (E G p e a))) := by
  have hp := T0_dPair p (current G p e) (current_nil G p e) (p a) (W ++ [b])
    (actual_base_weight_zero h)
      (covTensor (wt G p a) (A G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)))
        (covTensor_nil _ _ _) (E G p e a)
  rw [mom_c h, rawContract_neg_fun, rawContract_covTensor, rawContract_covTensor, rawContract_field,
    vPair_smul_left_fun, T0_smul, rawDiv_kappa_twice h.1 p _ (current_nil G p e) (p a),
    vPair_add_left_fun, vPair_add_left_fun, T0_add, T0_add,
    rowZero_T0 _ _ _ (actual_kappa_twice_rawDiv_pair_rowZero h _ _ _ (response_nil _ _ _ _)),
    vPair_smul_left_fun, T0_smul, pair_tensorComm_fun, pair_tensorComm_fun, T0_sub, T0_sub] at hp
  have hb : tPair G (covTensor (wt G p a) (A G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)))
      (covTensor (vt G p e a) (N G p e a) (F G p e)) = (fun w => 2 *
        dPair G p (current G p e)
          (covTensor (wt G p a) (A G p e a) (covTensor (wt G p a) (A G p e a) (F G p e))) (E G p e a) w) := by
    rw [raw_bianchi_tensor h.1 p _ (current_nil G p e) (e a)]
    exact tPair_wedgeD _ _ _ _ (rawSkew_covTensor _ _ (rawSkew_covTensor _ _ (rawSkew_field _ _))) _
  rw [hb, T0_smul]
  linear_combination hp

end CharacteristicZero

end YMEYM.ActualYMCubicAuxiliaries20261003

