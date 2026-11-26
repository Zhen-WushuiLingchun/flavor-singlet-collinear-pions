import YMEYM.ActualYMThirdCubic20261003
import YMEYM.ActualYMWeightedDoubleTrace20261003
import YMEYM.ActualYMBlockContractions20261003
import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMCovariant20261003
import YMEYM.ActualYMDifferentialContractions20261003
import YMEYM.ActualYMN1Coefficients20261003
import YMEYM.ActualYMQuadraticCoefficients20261003
import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMSecondDoubleTrace20261003
import YMEYM.ActualYMT8Dictionary20261003
import YMEYM.ActualYMTensorIntegration20261003
import YMEYM.ActualYMTensorTrace20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMWeightedBlockContractions20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.F4RowCutProduct20261003
import YMEYM.F4RowInterface20261003
import YMEYM.F4RowZero20261003
import YMEYM.TensorGenerators275
import YMEYM.TensorSpecialization281Rel

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMThirdT8Dictionary20261003.lean`.
Original SHA-256 `a67f437b2fed076f88a1b998bc56b6da13aa021d7e5a2366a5aa24d1be3c9b85`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMThirdT8Dictionary20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMFiniteWilson20261003
open ActualYMWilsonTrace20261003 ActualYMVariationalTrace20261003
open ActualYMCovariant20261003 ActualYMContractions20261003 ActualYMTraceComponents20261003
open ActualYMDifferentialContractions20261003 ActualYMBlockContractions20261003
open ActualYMN1Coefficients20261003 ActualYMRawDifferential20261003
open ActualYMTensorTrace20261003 ActualYMTensorIntegration20261003
open ActualYMQuadraticCoefficients20261003 ActualYMThirdCubic20261003
open ActualYMWeightedBlockContractions20261003 ActualYMWeightedDoubleTrace20261003
open ActualYMSecondDoubleTrace20261003 F4RowInterface20261003
open F4RowZero20261003 F4RowCutProduct20261003 DiskWordConvolution DiskShufflePrimitive

variable {K σ : Type*} [Field K] [Fintype σ]

omit [Fintype σ] in
theorem full3_add_fun (H L : List ℕ → List ℕ → List ℕ → K) :
    full3 (fun x y z => H x y z + L x y z) = (fun w => full3 H w + full3 L w) := by
  funext w
  exact full3_add H L w

omit [Fintype σ] in
theorem full3_smul_fun (s : K) (H : List ℕ → List ℕ → List ℕ → K) :
    full3 (fun x y z => s * H x y z) = (fun w => s * full3 H w) := by
  funext w
  exact full3_smul s H w

theorem actual_t8_raw_orbits {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (a : ℕ) (x y z : List ℕ) :
    t8 (field G p e [a]) (field G p e x) (field G p e y) (field G p e z) =
      8 * ((dot G (B G p e a x) ((F G p e y * G) *ᵥ E G p e a z) +
        dot G (B G p e a z) ((F G p e x * G) *ᵥ E G p e a y) +
        dot G (B G p e a y) ((F G p e z * G) *ᵥ E G p e a x)) +
       (dot G (B G p e a y) ((F G p e x * G) *ᵥ E G p e a z) +
        dot G (B G p e a x) ((F G p e z * G) *ᵥ E G p e a y) +
        dot G (B G p e a z) ((F G p e y * G) *ᵥ E G p e a x))) +
      (-4) * (dot G (e a) (B G p e a x) * rawPairValue G (F G p e y) (F G p e z) +
        dot G (e a) (B G p e a z) * rawPairValue G (F G p e x) (F G p e y) +
        dot G (e a) (B G p e a y) * rawPairValue G (F G p e z) (F G p e x)) := by
  have hr : ∀ u v : List ℕ, rawPairValue G (F G p e u) (F G p e v) =
      -trace (field G p e u * field G p e v) := by
    intro u v
    rw [rawPairValue_eq_neg_trace hG _ _ (raw_skew p (current G p e) v)]
    simp only [F, fieldRawWith_mul_metric_actual]
  rw [ActualYMT8Dictionary20261003.actual_t8_dictionary hG]
  simp only [hr, B, E, F, response, fieldWith_actual, fieldRawWith_mul_metric_actual,
    ActualYMT8Dictionary20261003.tripleBE, ActualYMT8Dictionary20261003.B]
  rw [Matrix.trace_mul_comm (field G p e z) (field G p e x)]
  ring

theorem actual_T1_threeSum_dictionary {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (a : ℕ) (c : List ℕ) (ht : wordWeight (wt G p a) c = 0) :
    T1 (wt G p a) c (A G p e a) (threeSum G p e a) =
      12 * T1 (wt G p a) c (A G p e a) (C3 G p e a) +
      32 * T0 (wt G p a) c
        (X G (covVector (wt G p a) (A G p e a) (B G p e a)) (F G p e) (E G p e a)) +
      16 * T0 (wt G p a) c
        (X G (B G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)) (E G p e a)) +
      32 * T0 (wt G p a) c
        (Y G (B G p e a) (covTensor (wt G p a) (A G p e a) (F G p e)) (E G p e a)) +
      16 * T0 (wt G p a) c
        (Y G (covVector (wt G p a) (A G p e a) (B G p e a)) (F G p e) (E G p e a)) -
      16 * T0 (wt G p a) c
        (convolution (covD (wt G p a) (A G p e a) (fun u => dot G (e a) (B G p e a u)))
          (tPair G (F G p e) (F G p e))) -
      8 * T0 (wt G p a) c (convolution (fun u => dot G (e a) (B G p e a u))
        (tPair G (covTensor (wt G p a) (A G p e a) (F G p e)) (F G p e))) := by
  have hB : B G p e a [] = 0 := response_nil _ _ _ _
  have hE : E G p e a [] = 0 := response_nil _ _ _ _
  have hF : F G p e [] = 0 := raw_nil _ _
  have hx := T1_vector_field_orbit hG (wt G p a) c ht (A G p e a) (A_nil _ _ _ _)
    (B G p e a) (E G p e a) (F G p e) hB hE hF
  have hy := T1_vector_field_orbit_Y hG (wt G p a) c ht (A G p e a) (A_nil _ _ _ _)
    (B G p e a) (E G p e a) (F G p e) hB hE hF
  have hn := T1_rawPair_orbit G (wt G p a) c ht (A G p e a)
    (fun u => dot G (e a) (B G p e a u)) (A_nil _ _ _ _)
      (by rw [hB, dot_zero_right]) (F G p e) hF
  have hfull : threeSum G p e a = (fun w => full3
      (fun x y z => t8 (field G p e [a]) (field G p e x) (field G p e y) (field G p e z)) w) := by
    funext w
    exact threeSum_eq_full3 G p e a w
  rw [hfull, T1_C3]
  simp_rw [actual_t8_raw_orbits hG]
  simp only [full3_add_fun, full3_smul_fun, T1_add, T1_smul]
  linear_combination 8 * hx + 8 * hy - 4 * hn

theorem actual_T1_threeSum_eq_twice_YM [CharZero K] {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    T1 (wt G p a) (W ++ [b]) (A G p e a) (threeSum G p e a) =
      2 * ymRowMoment 3 G p e a b W := by
  have hd := actual_T1_threeSum_dictionary h.1 p e a (W ++ [b]) (actual_base_weight_zero h)
  have hc := actual_YM_third_cubic h
  linear_combination hd - 12 * hc

end YMEYM.ActualYMThirdT8Dictionary20261003

