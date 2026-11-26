import YMEYM.ActualYMCubicAuxiliaries20261003
import YMEYM.ActualYMN1Coefficients20261003
import YMEYM.ActualYMQuadraticCoefficients20261003
import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMTensorIntegration20261003
import YMEYM.ActualYMTensorTrace20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMVariationalTrace20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.F4RowInterface20261003
import YMEYM.TensorGenerators275

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMThirdCubic20261003.lean`.
Original SHA-256 `27f3fe66e3eb3a5cdb4cc8be391e19203361a9bce8354dc03ae481052fddbfbd`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMThirdCubic20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMFiniteWilson20261003
open ActualYMWilsonTrace20261003 ActualYMVariationalTrace20261003
open ActualYMContractions20261003 ActualYMDifferentialContractions20261003
open ActualYMTraceComponents20261003 ActualYMN1Coefficients20261003
open ActualYMRawDifferential20261003 ActualYMTracePairing20261003 ActualYMProperSupport20261003
open ActualYMTensorTrace20261003 ActualYMRawContractions20261003 ActualYMTensorIntegration20261003
open ActualYMQuadraticCoefficients20261003 ActualYMCubicAuxiliaries20261003
open DiskWordConvolution DiskShufflePrimitive F4RowInterface20261003 CayleyRowIdentity

variable {K σ : Type*} [Field K] [Fintype σ]

def C3 (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) : List ℕ → K := fun w =>
  2 * X G (B G p e a) (F G p e) (E G p e a) w +
  2 * Y G (B G p e a) (F G p e) (E G p e a) w -
  convolution (fun u => dot G (e a) (B G p e a u)) (tPair G (F G p e) (F G p e)) w

theorem T1_C3 (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) (c : List ℕ) :
    T1 (wt G p a) c (A G p e a) (C3 G p e a) =
      2 * T1 (wt G p a) c (A G p e a) (X G (B G p e a) (F G p e) (E G p e a)) +
      2 * T1 (wt G p a) c (A G p e a) (Y G (B G p e a) (F G p e) (E G p e a)) -
      T1 (wt G p a) c (A G p e a)
        (convolution (fun u => dot G (e a) (B G p e a u)) (tPair G (F G p e) (F G p e))) := by
  unfold C3
  rw [T1_sub, T1_add, T1_smul, T1_smul]

variable [CharZero K]

theorem actual_YM_third_cubic {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    (1 / 6) * ymRowMoment 3 G p e a b W = T1 (wt G p a) (W ++ [b]) (A G p e a) (C3 G p e a) +
      (8 / 3) * T0 (wt G p a) (W ++ [b])
        (X G (covVector (wt G p a) (A G p e a) (B G p e a)) (F G p e) (E G p e a)) +
      (4 / 3) * T0 (wt G p a) (W ++ [b])
        (X G (B G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)) (E G p e a)) +
      (8 / 3) * T0 (wt G p a) (W ++ [b])
        (Y G (B G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)) (E G p e a)) +
      (4 / 3) * T0 (wt G p a) (W ++ [b])
        (Y G (covVector (wt G p a) (A G p e a) (B G p e a)) (F G p e) (E G p e a)) -
      (4 / 3) * T0 (wt G p a) (W ++ [b])
        (convolution (covD (wt G p a) (A G p e a) (fun u => dot G (e a) (B G p e a u))) (tPair G (F G p e) (F G p e))) -
      (2 / 3) * T0 (wt G p a) (W ++ [b]) (convolution (fun u => dot G (e a) (B G p e a u))
        (tPair G (covTensor (wt G p a) (A G p e a) (F G p e)) (F G p e))) := by
  have hn := actual_N1_third h
  have ha := Aprime_two h
  have hb := Adouble_one h
  have hc := Aprime_variation_two h
  have ht := actual_cubic_T2 h
  have hd := actual_cubic_D h
  have hg := actual_three_slot_gradient h
  rw [T1_C3]
  dsimp only [wt, vt, A, N, F, B, E] at hn ha hb hc ht hd hg ⊢
  linear_combination hn - hc + ha + hb + (4 / 3) * ht + (1 / 3) * hd + (1 / 3) * hg

end YMEYM.ActualYMThirdCubic20261003

