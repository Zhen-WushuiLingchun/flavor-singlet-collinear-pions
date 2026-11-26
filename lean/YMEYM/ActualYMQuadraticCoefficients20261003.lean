import YMEYM.ActualYMTensorIntegration20261003
import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMDifferentialContractions20261003
import YMEYM.ActualYMN1Coefficients20261003
import YMEYM.ActualYMProperSupport20261003
import YMEYM.ActualYMRawContractions20261003
import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMRowReroot20261003
import YMEYM.ActualYMT8Dictionary20261003
import YMEYM.ActualYMTensorTrace20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMTracePairing20261003
import YMEYM.ActualYMVariationalTrace20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskKernelRows
import YMEYM.DiskShufflePrimitive
import YMEYM.F4RowInterface20261003
import YMEYM.TensorGenerators275
import YMEYM.TensorWardF4285Field

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMQuadraticCoefficients20261003.lean`.
Original SHA-256 `cdd0b52e53b3b3d3d201fa3344e5e604829a20495a0cfb304348ea518493a832`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMQuadraticCoefficients20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMCovariant20261003 ActualYMWordDifferential20261003
open ActualYMFiniteWilson20261003 ActualYMWilsonTrace20261003 ActualYMVariationalTrace20261003
open ActualYMContractions20261003 ActualYMDifferentialContractions20261003
open ActualYMTraceComponents20261003 ActualYMN1Coefficients20261003
open ActualYMRawDifferential20261003 ActualYMTracePairing20261003 ActualYMProperSupport20261003
open ActualYMTensorTrace20261003 ActualYMRawContractions20261003 ActualYMTensorIntegration20261003
open ActualYMRowReroot20261003 DiskWordConvolution DiskShufflePrimitive F4RowInterface20261003 CayleyRowIdentity

variable {K σ : Type*} [Field K] [Fintype σ]

abbrev wt (G : Matrix σ σ K) (p : ℕ → σ → K) (a : ℕ) := fun i => dot G (p a) (p i)

abbrev vt (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) := fun i => dot G (e a) (p i)

abbrev A (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) := connection G (current G p e) (p a)

abbrev N (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) := connection G (current G p e) (e a)

abbrev F (G : Matrix σ σ K) (p e : ℕ → σ → K) := fieldRawWith p (current G p e)

abbrev B (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) := response G p (current G p e) (p a)

abbrev E (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) := response G p (current G p e) (e a)

theorem A_nil (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) : A G p e a [] = 0 := by
  simp [A, connection, current_nil, dot_zero_right]

theorem N_nil (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) : N G p e a [] = 0 := by
  simp [N, connection, current_nil, dot_zero_right]

theorem mom_c {G : Matrix σ σ K} {p e : ℕ → σ → K} {a b : ℕ} {W : List ℕ}
    (h : RowHypotheses G p e a b W) : mom p (W ++ [b]) = -p a := by
  simpa only [rotateWord, List.drop_zero, List.take_zero, List.append_nil] using
    hardRow_mom p a b W h.2.2.2.2.1 0

theorem Aprime_one {G : Matrix σ σ K} {p e : ℕ → σ → K} {a b : ℕ} {W : List ℕ}
    (h : RowHypotheses G p e a b W) :
    T1 (wt G p a) (W ++ [b]) (A G p e a)
      (tPair G (F G p e) (covTensor (vt G p e a) (N G p e a) (F G p e))) =
      -2 * T1 (wt G p a) (W ++ [b]) (A G p e a) (vPair G (B G p e a) (E G p e a)) +
      4 * T0 (wt G p a) (W ++ [b]) (X G (B G p e a) (F G p e) (E G p e a)) := by
  rw [raw_bianchi_tensor h.1 p _ (current_nil G p e) (e a),
    tPair_wedgeD _ _ _ _ (rawSkew_field _ _) _, T1_smul,
    T1_dPair h.1 p _ (current_nil G p e) (p a) _ (actual_base_weight_zero h) _ (raw_nil _ _) _,
    mom_c h, rawContract_neg_fun, rawContract_field, vPair_smul_left_fun, T1_smul,
    rowZero_T1 _ _ _ _ (actual_rawDiv_pair_rowZero h _ (response_nil _ _ _ _))]
  ring

section CharacteristicZero

variable [CharZero K]

theorem Aprime_two {G : Matrix σ σ K} {p e : ℕ → σ → K} {a b : ℕ} {W : List ℕ}
    (h : RowHypotheses G p e a b W) :
    T2 (wt G p a) (W ++ [b]) (A G p e a)
      (tPair G (F G p e) (covTensor (vt G p e a) (N G p e a) (F G p e))) =
      -2 * T2 (wt G p a) (W ++ [b]) (A G p e a) (vPair G (B G p e a) (E G p e a)) +
      4 * T1 (wt G p a) (W ++ [b]) (A G p e a) (X G (B G p e a) (F G p e) (E G p e a)) +
      4 * T0 (wt G p a) (W ++ [b])
        (X G (covVector (wt G p a) (A G p e a) (B G p e a)) (F G p e) (E G p e a)) := by
  rw [raw_bianchi_tensor h.1 p _ (current_nil G p e) (e a),
    tPair_wedgeD _ _ _ _ (rawSkew_field _ _) _, T2_smul,
    T2_dPair h.1 p _ (current_nil G p e) (p a) _ (actual_base_weight_zero h) _ (raw_nil _ _) _,
    mom_c h, rawContract_neg_fun, rawContract_field, vPair_smul_left_fun, T2_smul,
    rowZero_T2 _ _ _ _ (actual_rawDiv_pair_rowZero h _ (response_nil _ _ _ _))]
  ring

theorem Aprime_variation_one {G : Matrix σ σ K} {p e : ℕ → σ → K} {a b : ℕ} {W : List ℕ}
    (h : RowHypotheses G p e a b W) :
    T1 (wt G p a) (W ++ [b]) (A G p e a)
      (tPair G (F G p e) (covTensor (vt G p e a) (N G p e a) (F G p e))) +
      T0 (wt G p a) (W ++ [b])
        (tPair G (covTensor (wt G p a) (A G p e a) (F G p e))
          (covTensor (vt G p e a) (N G p e a) (F G p e))) =
      T0 (wt G p a) (W ++ [b])
        (convolution (fun u => dot G (e a) (B G p e a u)) (tPair G (F G p e) (F G p e))) := by
  have hp := tensor_variation_one (wt G p a) (vt G p e a) (W ++ [b])
    (actual_base_weight_zero h) (actual_eps_weight_zero h) (A G p e a) (N G p e a)
      (A_nil _ _ _ _) (N_nil _ _ _ _) h.1 (F G p e) (raw_nil _ _)
  rw [curvature_response_fun h.1 p _ (current_nil G p e)] at hp
  exact hp

theorem Aprime_variation_two {G : Matrix σ σ K} {p e : ℕ → σ → K} {a b : ℕ} {W : List ℕ}
    (h : RowHypotheses G p e a b W) :
    T2 (wt G p a) (W ++ [b]) (A G p e a)
      (tPair G (F G p e) (covTensor (vt G p e a) (N G p e a) (F G p e))) +
      T1 (wt G p a) (W ++ [b]) (A G p e a)
        (tPair G (covTensor (wt G p a) (A G p e a) (F G p e))
          (covTensor (vt G p e a) (N G p e a) (F G p e))) +
      T0 (wt G p a) (W ++ [b])
        (tPair G (covTensor (wt G p a) (A G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)))
          (covTensor (vt G p e a) (N G p e a) (F G p e))) =
      T1 (wt G p a) (W ++ [b]) (A G p e a)
        (convolution (fun u => dot G (e a) (B G p e a u)) (tPair G (F G p e) (F G p e))) +
      T0 (wt G p a) (W ++ [b]) (convolution
        (covD (wt G p a) (A G p e a) (fun u => dot G (e a) (B G p e a u))) (tPair G (F G p e) (F G p e))) := by
  have hp := tensor_variation_two (wt G p a) (vt G p e a) (W ++ [b])
    (actual_base_weight_zero h) (actual_eps_weight_zero h) (A G p e a) (N G p e a)
      (A_nil _ _ _ _) (N_nil _ _ _ _) h.1 (F G p e) (raw_nil _ _)
  rw [curvature_response_fun h.1 p _ (current_nil G p e)] at hp
  exact hp

end CharacteristicZero

theorem Adouble_zero {G : Matrix σ σ K} {p e : ℕ → σ → K} {a b : ℕ} {W : List ℕ}
    (h : RowHypotheses G p e a b W) :
    T0 (wt G p a) (W ++ [b])
      (tPair G (covTensor (wt G p a) (A G p e a) (F G p e))
        (covTensor (vt G p e a) (N G p e a) (F G p e))) =
      -2 * T0 (wt G p a) (W ++ [b])
        (vPair G (covVector (wt G p a) (A G p e a) (B G p e a)) (E G p e a)) -
      2 * (T0 (wt G p a) (W ++ [b]) (X G (B G p e a) (F G p e) (E G p e a)) -
        T0 (wt G p a) (W ++ [b]) (Y G (B G p e a) (F G p e) (E G p e a))) := by
  rw [raw_bianchi_tensor h.1 p _ (current_nil G p e) (e a),
    tPair_wedgeD _ _ _ _ (rawSkew_covTensor _ _ (rawSkew_field _ _)) _, T0_smul,
    T0_dPair p _ (current_nil G p e) (p a) _ (actual_base_weight_zero h) _ (covTensor_nil _ _ _) _,
    mom_c h, rawContract_neg_fun, rawContract_covTensor, rawContract_field, vPair_smul_left_fun, T0_smul,
    rawDiv_kappa h.1 p _ (current_nil G p e) (p a), vPair_add_left_fun, T0_add,
    rowZero_T0 _ _ _ (actual_kappa_rawDiv_pair_rowZero h _ _ _ (response_nil _ _ _ _)),
    pair_tensorComm_fun, T0_sub]
  ring

theorem Adouble_one {G : Matrix σ σ K} {p e : ℕ → σ → K} {a b : ℕ} {W : List ℕ}
    (h : RowHypotheses G p e a b W) :
    T1 (wt G p a) (W ++ [b]) (A G p e a)
      (tPair G (covTensor (wt G p a) (A G p e a) (F G p e))
        (covTensor (vt G p e a) (N G p e a) (F G p e))) =
      -2 * T1 (wt G p a) (W ++ [b]) (A G p e a)
        (vPair G (covVector (wt G p a) (A G p e a) (B G p e a)) (E G p e a)) -
      2 * (T1 (wt G p a) (W ++ [b]) (A G p e a) (X G (B G p e a) (F G p e) (E G p e a)) -
        T1 (wt G p a) (W ++ [b]) (A G p e a) (Y G (B G p e a) (F G p e) (E G p e a))) +
      4 * T0 (wt G p a) (W ++ [b])
        (X G (B G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)) (E G p e a)) := by
  rw [raw_bianchi_tensor h.1 p _ (current_nil G p e) (e a),
    tPair_wedgeD _ _ _ _ (rawSkew_covTensor _ _ (rawSkew_field _ _)) _, T1_smul,
    T1_dPair h.1 p _ (current_nil G p e) (p a) _ (actual_base_weight_zero h) _ (covTensor_nil _ _ _) _,
    mom_c h, rawContract_neg_fun, rawContract_covTensor, rawContract_field, vPair_smul_left_fun, T1_smul,
    rawDiv_kappa h.1 p _ (current_nil G p e) (p a), vPair_add_left_fun, T1_add,
    rowZero_T1 _ _ _ _ (actual_kappa_rawDiv_pair_rowZero h _ _ _ (response_nil _ _ _ _)),
    pair_tensorComm_fun, T1_sub]
  ring

section ActualSecondCoefficient

variable [CharZero K]

theorem actual_YM_second_cubic {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    (1 / 2) * ymRowMoment 2 G p e a b W =
      2 * T0 (wt G p a) (W ++ [b]) (X G (B G p e a) (F G p e) (E G p e a)) +
      2 * T0 (wt G p a) (W ++ [b]) (Y G (B G p e a) (F G p e) (E G p e a)) -
      T0 (wt G p a) (W ++ [b])
        (convolution (fun u => dot G (e a) (B G p e a u)) (tPair G (F G p e) (F G p e))) := by
  have hn := actual_N1_second h
  have ha := Aprime_one h
  have hb := Adouble_zero h
  have hc := Aprime_variation_one h
  dsimp only [wt, vt, A, N, F, B, E] at hn ha hb hc ⊢
  linear_combination hn - hc + ha + hb

end ActualSecondCoefficient

end YMEYM.ActualYMQuadraticCoefficients20261003

