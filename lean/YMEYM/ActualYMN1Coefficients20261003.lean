import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMDifferentialContractions20261003
import YMEYM.ActualYMRowReroot20261003
import YMEYM.ActualYMRowTrace20261003
import YMEYM.ActualYMVariationalTrace20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.F4RowInterface20261003
import YMEYM.TensorGenerators275

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMN1Coefficients20261003.lean`.
Original SHA-256 `b9bd886797138821a26603905f8b46fbaeb9b6c7273082f36c89c52291c17906`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMN1Coefficients20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMTwistedDerivative20261003
open ActualYMFiniteWilson20261003 ActualYMWilsonTrace20261003
open ActualYMVariationalTrace20261003 ActualYMContractions20261003
open ActualYMDifferentialContractions20261003 ActualYMTraceComponents20261003
open ActualYMRowReroot20261003 ActualYMRowTrace20261003
open RootVectorInsertion20261002 DiskShufflePrimitive DiskWordConvolution
open F4RowInterface20261003 CayleyRowIdentity

variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ]

omit [CharZero K] in
theorem T2_pair (wt : ℕ → K) (c : List ℕ) (A : List ℕ → K)
    (G : Matrix σ σ K) (Y Z : List ℕ → σ → K) :
    T2 wt c A (vPair G Y Z) = ∑ μ, ∑ ν, G μ ν *
      T2 wt c A (convolution (fun u => Y u μ) (fun u => Z u ν)) := by
  simp only [vPair_fun, T2_finset_sum, T2_smul]

omit [CharZero K] in
theorem T1_pair (wt : ℕ → K) (c : List ℕ) (A : List ℕ → K)
    (G : Matrix σ σ K) (Y Z : List ℕ → σ → K) :
    T1 wt c A (vPair G Y Z) = ∑ μ, ∑ ν, G μ ν *
      T1 wt c A (convolution (fun u => Y u μ) (fun u => Z u ν)) := by
  simp only [vPair_fun, T1_finset_sum, T1_smul]

omit [CharZero K] in
theorem T0_pair (wt : ℕ → K) (c : List ℕ)
    (G : Matrix σ σ K) (Y Z : List ℕ → σ → K) :
    T0 wt c (vPair G Y Z) = ∑ μ, ∑ ν, G μ ν *
      T0 wt c (convolution (fun u => Y u μ) (fun u => Z u ν)) := by
  simp only [vPair_fun, T0_finset_sum, T0_smul]

theorem T2_covDiv_response_form {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0)
    (k : σ → K) (c : List ℕ) (ht : wordWeight (fun i => dot G k (p i)) c = 0)
    (Y : List ℕ → σ → K) (hY : Y [] = 0) :
    T2 (fun i => dot G k (p i)) c (connection G J k) (covDiv G p J Y) =
      T2 (fun i => dot G k (p i)) c (connection G J k) (fun w => dot G (mom p c) (Y w)) +
      2 * T1 (fun i => dot G k (p i)) c (connection G J k) (vPair G (response G p J k) Y) +
      2 * T0 (fun i => dot G k (p i)) c
        (vPair G (covVector (fun i => dot G k (p i)) (connection G J k) (response G p J k)) Y) := by
  rw [T2_covDiv _ _ _ _ _ _ _ ht (by rw [connection, hJ, dot_zero_right]) hJ hY]
  simp only [curvature_response_component_fun hG p J hJ,
    T2_dot, T1_pair, T0_pair, covVector_component]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem T3_covDiv_response_form {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0)
    (k : σ → K) (c : List ℕ) (ht : wordWeight (fun i => dot G k (p i)) c = 0)
    (Y : List ℕ → σ → K) (hY : Y [] = 0) :
    T3 (fun i => dot G k (p i)) c (connection G J k) (covDiv G p J Y) =
      T3 (fun i => dot G k (p i)) c (connection G J k) (fun w => dot G (mom p c) (Y w)) +
      2 * T2 (fun i => dot G k (p i)) c (connection G J k) (vPair G (response G p J k) Y) +
      2 * T1 (fun i => dot G k (p i)) c (connection G J k)
        (vPair G (covVector (fun i => dot G k (p i)) (connection G J k) (response G p J k)) Y) +
      (4 / 3) * T0 (fun i => dot G k (p i)) c
        (vPair G (covVector (fun i => dot G k (p i)) (connection G J k)
          (covVector (fun i => dot G k (p i)) (connection G J k) (response G p J k))) Y) := by
  rw [T3_covDiv _ _ _ _ _ _ _ ht (by rw [connection, hJ, dot_zero_right]) hJ hY]
  simp only [curvature_response_component_fun hG p J hJ,
    T3_dot, T2_pair, T1_pair, T0_pair, covVector_component]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_left_comm]

omit [CharZero K] in
theorem actual_base_weight_zero {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    wordWeight (fun i => dot G (p a) (p i)) (W ++ [b]) = 0 := by
  have hm := hardRow_mom p a b W h.2.2.2.2.1 0
  simp only [rotateWord, List.drop_zero, List.take_zero, List.append_nil] at hm
  rw [wordWeight_dot, hm, dot_neg_right, h.2.2.1 a (by simp), neg_zero]

omit [CharZero K] in
theorem actual_eps_weight_zero {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    wordWeight (fun i => dot G (e a) (p i)) (W ++ [b]) = 0 := by
  have hm := hardRow_mom p a b W h.2.2.2.2.1 0
  simp only [rotateWord, List.drop_zero, List.take_zero, List.append_nil] at hm
  rw [wordWeight_dot, hm, dot_neg_right, dot_comm h.1 (e a) (p a),
    h.2.2.2.1 a (by simp), neg_zero]

theorem actual_T2_kE_zero {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    T2 (fun i => dot G (p a) (p i)) (W ++ [b])
      (connection G (current G p e) (p a))
      (fun w => dot G (p a) (response G p (current G p e) (e a) w)) = 0 := by
  have heq : (fun w => dot G (p a) (response G p (current G p e) (e a) w)) =
      (fun w => (-1 : K) * curvature (fun i => dot G (p a) (p i))
        (fun i => dot G (e a) (p i)) (connection G (current G p e) (p a))
          (connection G (current G p e) (e a)) w) := by
    funext w
    rw [curvature_response h.1 p _ (current_nil G p e), response_exchange h.1]
    ring
  rw [heq, T2_smul, T2_curvature_zero _ _ _ (actual_base_weight_zero h) (actual_eps_weight_zero h)
    _ _ (by rw [connection, current_nil, dot_zero_right])
      (by rw [connection, current_nil, dot_zero_right]), mul_zero]

theorem actual_T3_kE_zero {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    T3 (fun i => dot G (p a) (p i)) (W ++ [b])
      (connection G (current G p e) (p a))
      (fun w => dot G (p a) (response G p (current G p e) (e a) w)) = 0 := by
  have heq : (fun w => dot G (p a) (response G p (current G p e) (e a) w)) =
      (fun w => (-1 : K) * curvature (fun i => dot G (p a) (p i))
        (fun i => dot G (e a) (p i)) (connection G (current G p e) (p a))
          (connection G (current G p e) (e a)) w) := by
    funext w
    rw [curvature_response h.1 p _ (current_nil G p e), response_exchange h.1]
    ring
  rw [heq, T3_smul, T3_curvature_zero _ _ _ (actual_base_weight_zero h) (actual_eps_weight_zero h)
    _ _ (by rw [connection, current_nil, dot_zero_right])
      (by rw [connection, current_nil, dot_zero_right]), mul_zero]

theorem actual_N1_second {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    (1 / 2) * ymRowMoment 2 G p e a b W =
      2 * T1 (fun i => dot G (p a) (p i)) (W ++ [b]) (connection G (current G p e) (p a))
        (vPair G (response G p (current G p e) (p a)) (response G p (current G p e) (e a))) +
      2 * T0 (fun i => dot G (p a) (p i)) (W ++ [b])
        (vPair G (covVector (fun i => dot G (p a) (p i)) (connection G (current G p e) (p a))
          (response G p (current G p e) (p a))) (response G p (current G p e) (e a))) := by
  have hs := T2_covDiv_response_form h.1 p (current G p e) (current_nil G p e)
    (p a) (W ++ [b]) (actual_base_weight_zero h) (response G p (current G p e) (e a))
      (response_nil _ _ _ _)
  have hd : covDiv G p (current G p e) (response G p (current G p e) (e a)) =
      contractedDiv G p (current G p e) (e a) := by
    funext w
    exact covDiv_response G p _ (current_nil G p e) (e a) w
  have hm := hardRow_mom p a b W h.2.2.2.2.1 0
  simp only [rotateWord, List.drop_zero, List.take_zero, List.append_nil] at hm
  have hz : T2 (fun i => dot G (p a) (p i)) (W ++ [b]) (connection G (current G p e) (p a))
      (fun w => dot G (mom p (W ++ [b])) (response G p (current G p e) (e a) w)) = 0 := by
    simp only [hm, dot_neg_left]
    have hn : (fun w => -dot G (p a) (response G p (current G p e) (e a) w)) =
        (fun w => (-1 : K) * dot G (p a) (response G p (current G p e) (e a) w)) := by
      funext w
      ring
    rw [hn, T2_smul, actual_T2_kE_zero h, mul_zero]
  simpa only [hd, actual_T2_divergence h, hz, zero_add] using hs

theorem actual_N1_third {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    (1 / 6) * ymRowMoment 3 G p e a b W =
      2 * T2 (fun i => dot G (p a) (p i)) (W ++ [b]) (connection G (current G p e) (p a))
        (vPair G (response G p (current G p e) (p a)) (response G p (current G p e) (e a))) +
      2 * T1 (fun i => dot G (p a) (p i)) (W ++ [b]) (connection G (current G p e) (p a))
        (vPair G (covVector (fun i => dot G (p a) (p i)) (connection G (current G p e) (p a))
          (response G p (current G p e) (p a))) (response G p (current G p e) (e a))) +
      (4 / 3) * T0 (fun i => dot G (p a) (p i)) (W ++ [b])
        (vPair G (covVector (fun i => dot G (p a) (p i)) (connection G (current G p e) (p a))
          (covVector (fun i => dot G (p a) (p i)) (connection G (current G p e) (p a))
            (response G p (current G p e) (p a)))) (response G p (current G p e) (e a))) := by
  have hs := T3_covDiv_response_form h.1 p (current G p e) (current_nil G p e)
    (p a) (W ++ [b]) (actual_base_weight_zero h) (response G p (current G p e) (e a))
      (response_nil _ _ _ _)
  have hd : covDiv G p (current G p e) (response G p (current G p e) (e a)) =
      contractedDiv G p (current G p e) (e a) := by
    funext w
    exact covDiv_response G p _ (current_nil G p e) (e a) w
  have hm := hardRow_mom p a b W h.2.2.2.2.1 0
  simp only [rotateWord, List.drop_zero, List.take_zero, List.append_nil] at hm
  have hz : T3 (fun i => dot G (p a) (p i)) (W ++ [b]) (connection G (current G p e) (p a))
      (fun w => dot G (mom p (W ++ [b])) (response G p (current G p e) (e a) w)) = 0 := by
    simp only [hm, dot_neg_left]
    have hn : (fun w => -dot G (p a) (response G p (current G p e) (e a) w)) =
        (fun w => (-1 : K) * dot G (p a) (response G p (current G p e) (e a) w)) := by
      funext w
      ring
    rw [hn, T3_smul, actual_T3_kE_zero h, mul_zero]
  simpa only [hd, actual_T3_divergence h, hz, zero_add] using hs

end YMEYM.ActualYMN1Coefficients20261003

