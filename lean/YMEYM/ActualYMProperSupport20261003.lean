import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMTwistedDerivative20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyRowIdentity
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.DiskWordConvolution
import YMEYM.F4RowInterface20261003
import YMEYM.TensorGenerators275
import YMEYM.TensorWardF4285Blocks
import YMEYM.TensorWardF4285Field
import YMEYM.TensorWardYM282Gauge
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMProperSupport20261003.lean`.
Original SHA-256 `a16051ecbe63ad375bd531b8cc69a312e24739784010e9861fc3280ffd1a2476`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMProperSupport20261003

open TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMFiniteWilson20261003 ActualYMTwistedDerivative20261003
open ActualYMWilsonTrace20261003 ActualYMVariationalTrace20261003
open ActualYMRowTrace20261003 ActualYMContractions20261003
open ActualYMDifferentialContractions20261003 ActualYMTraceComponents20261003
open ActualYMRawDifferential20261003 ActualYMRowReroot20261003
open DiskWordConvolution DiskShufflePrimitive F4RowInterface20261003 CayleyRowIdentity

variable {K : Type*} [Field K]

def BelowZero (c : List ℕ) (f : List ℕ → K) : Prop :=
  f [] = 0 ∧ ∀ v : List ℕ, v <:+: c → v ≠ [] → v.length < c.length → f v = 0

theorem belowZero_infix {c v : List ℕ} {f : List ℕ → K} (hf : BelowZero c f)
    (hv : v <:+: c) (hlen : v.length < c.length) :
    ∀ u : List ℕ, u <:+: v → f u = 0 := by
  intro u hu
  by_cases he : u = []
  · simpa only [he] using hf.1
  · exact hf.2 u (hu.trans hv) he (lt_of_le_of_lt hu.length_le hlen)

theorem convolution_vanishing_right (A f : List ℕ → K) (v : List ℕ)
    (hf : ∀ u : List ℕ, u <:+: v → f u = 0) : convolution A f v = 0 := by
  unfold convolution cutSum
  have hm : (cuts v).map (fun xy => A xy.1 * f xy.2) = (cuts v).map (fun _ => (0 : K)) := by
    apply List.map_congr_left
    intro xy hxy
    have hh := mem_cuts.mp hxy
    rw [hf xy.2 ⟨xy.1, [], by simpa only [List.append_nil] using hh⟩, mul_zero]
  rw [hm, list_sum_map_zero]

theorem convolution_vanishing_left (f A : List ℕ → K) (v : List ℕ)
    (hf : ∀ u : List ℕ, u <:+: v → f u = 0) : convolution f A v = 0 := by
  unfold convolution cutSum
  have hm : (cuts v).map (fun xy => f xy.1 * A xy.2) = (cuts v).map (fun _ => (0 : K)) := by
    apply List.map_congr_left
    intro xy hxy
    have hh := mem_cuts.mp hxy
    rw [hf xy.1 ⟨[], xy.2, by simpa only [List.nil_append] using hh⟩, zero_mul]
  rw [hm, list_sum_map_zero]

theorem belowZero_covD (wt : ℕ → K) (A : List ℕ → K) {c : List ℕ} {f : List ℕ → K}
    (hf : BelowZero c f) : BelowZero c (covD wt A f) := by
  refine ⟨covD_nil _ _ _, ?_⟩
  intro v hv hne hlen
  have hh := belowZero_infix hf hv hlen
  rw [covD, wordDeriv, hf.2 v hv hne hlen, mul_zero, DiskWordConvolution.commutator,
    convolution_vanishing_left f A v hh, convolution_vanishing_right A f v hh]
  ring

theorem convolution_amputated_zero_left (L F : List ℕ → K) (w : List ℕ)
    (hF : F [] = 0) (hL : BelowZero w L) : convolution L F w = 0 := by
  unfold convolution cutSum
  have hm : (cuts w).map (fun xy => L xy.1 * F xy.2) = (cuts w).map (fun _ => (0 : K)) := by
    apply List.map_congr_left
    intro xy hxy
    have hh := mem_cuts.mp hxy
    by_cases hx : xy.1 = []
    · rw [hx, hL.1, zero_mul]
    by_cases hy : xy.2 = []
    · rw [hy, hF, mul_zero]
    have hlen : xy.1.length < w.length := by
      have hp : 0 < xy.2.length := List.length_pos_iff.mpr hy
      rw [← hh, List.length_append]
      omega
    rw [hL.2 xy.1 ⟨[], xy.2, by simpa only [List.nil_append] using hh⟩ hx hlen, zero_mul]
  rw [hm, list_sum_map_zero]

theorem belowZero_restrict {c v : List ℕ} {f : List ℕ → K} (hf : BelowZero c f)
    (hv : v <:+: c) : BelowZero v f := by
  refine ⟨hf.1, ?_⟩
  intro u hu hne hlen
  exact hf.2 u (hu.trans hv) hne (lt_of_lt_of_le hlen hv.length_le)

def RowZero (c : List ℕ) (f : List ℕ → K) : Prop :=
  ∀ r : ℕ, r < c.length → ∀ v : List ℕ, v <:+: rotateWord c r → f v = 0

theorem rowZero_convolution (c : List ℕ) (A f : List ℕ → K) (hf : RowZero c f) :
    RowZero c (convolution A f) := by
  intro r hr v hv
  apply convolution_vanishing_right A f v
  intro u hu
  exact hf r hr u (hu.trans hv)

theorem rowZero_traceMoment (degree : ℕ) (wt : ℕ → K) (c : List ℕ)
    (f : List ℕ → K) (hf : RowZero c f) : traceMoment degree wt c f = 0 := by
  unfold traceMoment
  have hm : (List.range c.length).map (fun r => wordWeight wt (c.take r) ^ degree * f (rotateWord c r)) =
      (List.range c.length).map (fun _ => (0 : K)) := by
    apply List.map_congr_left
    intro r hr
    rw [hf r (List.mem_range.mp hr) _ (by simp), mul_zero]
  rw [hm, list_sum_map_zero]

theorem rowZero_T0 (wt : ℕ → K) (c : List ℕ) (f : List ℕ → K) (hf : RowZero c f) :
    T0 wt c f = 0 := rowZero_traceMoment 0 _ _ _ hf

theorem rowZero_T1 (wt : ℕ → K) (c : List ℕ) (A f : List ℕ → K) (hf : RowZero c f) :
    T1 wt c A f = 0 := by
  rw [T1, rowZero_traceMoment 1 _ _ _ hf, rowZero_T0 _ _ _ (rowZero_convolution c _ _ hf), zero_add]

theorem rowZero_T2 (wt : ℕ → K) (c : List ℕ) (A f : List ℕ → K) (hf : RowZero c f) :
    T2 wt c A f = 0 := by
  rw [T2, rowZero_traceMoment 2 _ _ _ hf,
    rowZero_traceMoment 1 _ _ _ (rowZero_convolution c _ _ hf),
    rowZero_T0 _ _ _ (rowZero_convolution c _ _ hf)]
  ring

variable {σ : Type*} [Fintype σ]

theorem actual_rawDiv_belowZero {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W)
    {r : ℕ} (hr : r ≤ W.length) (ν : σ) :
    BelowZero (rotateWord (W ++ [b]) r)
      (fun v => rawDiv G p (current G p e) (fieldRawWith p (current G p e)) v ν) := by
  refine ⟨congrFun (rawDiv_nil _ _ _ _) ν, ?_⟩
  intro v hv hne hlen
  have hl : v.length ≤ W.length := by
    rw [length_rotateWord] at hlen
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  exact congrFun (actual_rawDiv_proper h hr hv hne hl) ν

theorem rowZero_pair (c : List ℕ) (G : Matrix σ σ K) (L Z : List ℕ → σ → K)
    (hZ : Z [] = 0) (hL : ∀ r : ℕ, r < c.length → ∀ μ : σ, BelowZero (rotateWord c r) (fun v => L v μ)) :
    RowZero c (vPair G L Z) := by
  intro r hr v hv
  unfold vPair
  apply Finset.sum_eq_zero
  intro μ _
  apply Finset.sum_eq_zero
  intro ν _
  rw [convolution_amputated_zero_left _ _ _ (congrFun hZ ν)
    (belowZero_restrict (hL r hr μ) hv), mul_zero]

theorem actual_rawDiv_pair_rowZero {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W)
    (Z : List ℕ → σ → K) (hZ : Z [] = 0) :
    RowZero (W ++ [b]) (vPair G (rawDiv G p (current G p e) (fieldRawWith p (current G p e))) Z) := by
  apply rowZero_pair _ _ _ _ hZ
  intro r hr μ
  have hrl : r ≤ W.length := by
    simp only [List.length_append, List.length_singleton] at hr
    omega
  exact actual_rawDiv_belowZero h hrl μ

theorem actual_kappa_rawDiv_pair_rowZero {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W)
    (wt : ℕ → K) (A : List ℕ → K) (Z : List ℕ → σ → K) (hZ : Z [] = 0) :
    RowZero (W ++ [b]) (vPair G (covVector wt A
      (rawDiv G p (current G p e) (fieldRawWith p (current G p e)))) Z) := by
  apply rowZero_pair _ _ _ _ hZ
  intro r hr μ
  have hrl : r ≤ W.length := by
    simp only [List.length_append, List.length_singleton] at hr
    omega
  exact belowZero_covD wt A (actual_rawDiv_belowZero h hrl μ)

theorem actual_kappa_twice_rawDiv_pair_rowZero {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W)
    (wt : ℕ → K) (A : List ℕ → K) (Z : List ℕ → σ → K) (hZ : Z [] = 0) :
    RowZero (W ++ [b]) (vPair G (covVector wt A (covVector wt A
      (rawDiv G p (current G p e) (fieldRawWith p (current G p e))))) Z) := by
  apply rowZero_pair _ _ _ _ hZ
  intro r hr μ
  have hrl : r ≤ W.length := by
    simp only [List.length_append, List.length_singleton] at hr
    omega
  exact belowZero_covD wt A (belowZero_covD wt A (actual_rawDiv_belowZero h hrl μ))

end YMEYM.ActualYMProperSupport20261003

