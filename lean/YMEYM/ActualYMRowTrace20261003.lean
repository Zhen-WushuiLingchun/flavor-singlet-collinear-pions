import YMEYM.ActualYMDifferentialContractions20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMFiniteWilson20261003
import YMEYM.ActualYMRowReroot20261003
import YMEYM.ActualYMTwistedDerivative20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyRowIdentity
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.DiskWordConvolution
import YMEYM.F4RowInterface20261003
import YMEYM.TensorGenerators275
import YMEYM.TensorWardF4285Blocks
import YMEYM.TensorWardYM282Gauge
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMRowTrace20261003.lean`.
Original SHA-256 `3d366d853ae986f5610ee09f83f3a609c41701bd5d64e46199101337b7d2df87`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMRowTrace20261003

open TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMTwistedDerivative20261003
open ActualYMFiniteWilson20261003 ActualYMContractions20261003
open ActualYMWilsonTrace20261003 ActualYMRowReroot20261003
open ActualYMDifferentialContractions20261003
open RootVectorInsertion20261002 DiskShufflePrimitive DiskWordConvolution
open CayleyRowIdentity F4RowInterface20261003

section Algebra

variable {K : Type*} [Field K]

theorem convolution_amputated_zero (F L : List ℕ → K) (w : List ℕ)
    (hF : F [] = 0) (hL : L [] = 0)
    (hp : ∀ v : List ℕ, v <:+: w → v ≠ [] → v.length < w.length → L v = 0) :
    convolution F L w = 0 := by
  unfold convolution cutSum
  have hm : (cuts w).map (fun xy => F xy.1 * L xy.2) =
      (cuts w).map (fun _ => (0 : K)) := by
    apply List.map_congr_left
    intro xy hxy
    have hh := mem_cuts.mp hxy
    by_cases hx : xy.1 = []
    · rw [hx, hF, zero_mul]
    by_cases hy : xy.2 = []
    · rw [hy, hL, mul_zero]
    have hlen : xy.2.length < w.length := by
      have hp : 0 < xy.1.length := by
        cases hhx : xy.1 with
        | nil => exact False.elim (hx hhx)
        | cons i u => simp
      rw [← hh, List.length_append]
      omega
    rw [hp xy.2 ⟨xy.1, [], by simpa only [List.append_nil] using hh⟩ hy hlen, mul_zero]
  rw [hm, list_sum_map_zero]

end Algebra

variable {K σ : Type*} [Field K] [Fintype σ]

theorem contractedDiv_nil (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (n : σ → K) : contractedDiv G p J n [] = 0 := by
  simp [contractedDiv, mom_nil, dot_zero_left, sum2_nil]

theorem actual_convolution_divergence_zero {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W)
    (F : List ℕ → K) (hF : F [] = 0) (n : σ → K) {r : ℕ} (hr : r ≤ W.length) :
    convolution F (contractedDiv G p (current G p e) n) (rotateWord (W ++ [b]) r) = 0 := by
  apply convolution_amputated_zero F _ _ hF (contractedDiv_nil G p _ n)
  intro v hv hne hlen
  apply actual_contractedDiv_proper h hr hv hne _ n
  rw [length_rotateWord] at hlen
  simp only [List.length_append, List.length_singleton] at hlen
  omega

theorem actual_trace_convolution_divergence_zero (degree : ℕ)
    {G : Matrix σ σ K} {p e : ℕ → σ → K} {a b : ℕ} {W : List ℕ}
    (h : RowHypotheses G p e a b W) (F : List ℕ → K) (hF : F [] = 0) (n : σ → K) :
    traceMoment degree (fun i => 2 * dot G (p a) (p i)) (W ++ [b])
      (convolution F (contractedDiv G p (current G p e) n)) = 0 := by
  unfold traceMoment
  have hm : ((List.range (W ++ [b]).length).map fun r =>
      wordWeight (fun i => 2 * dot G (p a) (p i)) ((W ++ [b]).take r) ^ degree *
        convolution F (contractedDiv G p (current G p e) n) (rotateWord (W ++ [b]) r)) =
      (List.range (W ++ [b]).length).map (fun _ => (0 : K)) := by
    apply List.map_congr_left
    intro r hr
    have hrl : r ≤ W.length := by
      have := List.mem_range.mp hr
      simp only [List.length_append, List.length_singleton] at this
      omega
    rw [actual_convolution_divergence_zero h F hF n hrl, mul_zero]
  rw [hm, list_sum_map_zero]

theorem actual_row_divergence_trace (degree : ℕ)
    {G : Matrix σ σ K} {p e : ℕ → σ → K} {a b : ℕ} {W : List ℕ}
    (h : RowHypotheses G p e a b W) :
    traceMoment degree (fun i => 2 * dot G (p a) (p i)) (W ++ [b])
      (contractedDiv G p (current G p e) (e a)) = ymRowMoment degree G p e a b W := by
  rw [actual_ymRowMoment_cyclic degree h, traceMoment]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hrl : r ≤ W.length := by
    have := List.mem_range.mp hr
    simp only [List.length_append, List.length_singleton] at this
    omega
  rw [← phase_eq_wordWeight, contractedDiv_eq h.1, actual_hard_root_divergence h hrl,
    dot_comm h.1]

theorem actual_T2_divergence {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    T2 (fun i => dot G (p a) (p i)) (W ++ [b])
      (connection G (current G p e) (p a))
      (contractedDiv G p (current G p e) (e a)) = (1 / 2) * ymRowMoment 2 G p e a b W := by
  rw [T2, actual_row_divergence_trace 2 h]
  have h1 := actual_trace_convolution_divergence_zero 1 h
    (U1 (connection G (current G p e) (p a)))
    (by simp [U1, connection, current_nil, dot_zero_right]) (e a)
  have h2 := actual_trace_convolution_divergence_zero 0 h
    (U2 (fun i => dot G (p a) (p i)) (connection G (current G p e) (p a)))
    (by simp [U2, connection, wordDeriv, wordWeight, convolution_nil, current_nil, dot_zero_right]) (e a)
  rw [h1, T0, h2, add_zero, add_zero]

theorem actual_T3_divergence {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) :
    T3 (fun i => dot G (p a) (p i)) (W ++ [b])
      (connection G (current G p e) (p a))
      (contractedDiv G p (current G p e) (e a)) = (1 / 6) * ymRowMoment 3 G p e a b W := by
  rw [T3, actual_row_divergence_trace 3 h]
  have h1 := actual_trace_convolution_divergence_zero 2 h
    (U1 (connection G (current G p e) (p a)))
    (by simp [U1, connection, current_nil, dot_zero_right]) (e a)
  have h2 := actual_trace_convolution_divergence_zero 1 h
    (U2 (fun i => dot G (p a) (p i)) (connection G (current G p e) (p a)))
    (by simp [U2, connection, wordDeriv, wordWeight, convolution_nil, current_nil, dot_zero_right]) (e a)
  have h3 := actual_trace_convolution_divergence_zero 0 h
    (U3 (fun i => dot G (p a) (p i)) (connection G (current G p e) (p a)))
    (by simp [U3, connection, wordDeriv, wordWeight, convolution_nil, current_nil, dot_zero_right]) (e a)
  rw [h1, h2, T0, h3]
  ring

end YMEYM.ActualYMRowTrace20261003

