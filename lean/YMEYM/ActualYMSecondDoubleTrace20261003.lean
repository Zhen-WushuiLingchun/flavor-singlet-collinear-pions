import YMEYM.ActualYMBlockContractions20261003
import YMEYM.ActualYMSecondT8Blocks20261003
import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMCovariant20261003
import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMT8Dictionary20261003
import YMEYM.ActualYMTensorTrace20261003
import YMEYM.CayleyRowIdentity
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.F4RowCutProduct20261003
import YMEYM.TensorGenerators275
import YMEYM.TensorSpecialization281Rel
import YMEYM.TensorWardF4285Field

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/actual-ym-second-row-20261003/ActualYMSecondDoubleTrace20261003.lean`.
Original SHA-256 `3960ccd86125e29d957da8b1a8ffec37c0ea413f09b62698be523dd00ed78606`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMSecondDoubleTrace20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285 CayleyRowIdentity
open DiskWordConvolution DiskShufflePrimitive F4RowWord20261003 F4RowCutProduct20261003 F4RowZero20261003
open ActualYMCovariant20261003 ActualYMContractions20261003 ActualYMT8Dictionary20261003
open ActualYMWilsonTrace20261003 ActualYMTwistedDerivative20261003 ActualYMTensorTrace20261003
open ActualYMBlockContractions20261003 ActualYMSecondT8Blocks20261003
open ActualYMRawDifferential20261003

variable {K σ : Type*} [Field K] [Fintype σ]

def rawPairValue (G H L : Matrix σ σ K) : K :=
  ∑ μ, ∑ ν, ∑ ρ, ∑ τ, (G μ ρ * G ν τ) * (H μ ν * L ρ τ)

theorem rawPairValue_eq_neg_trace {G : Matrix σ σ K} (hG : G.IsSymm)
    (H L : Matrix σ σ K) (hL : ∀ μ ν, L μ ν = -L ν μ) :
    rawPairValue G H L = -trace ((H * G) * (L * G)) := by
  unfold rawPairValue
  have hs : (∑ μ, ∑ ν, ∑ ρ, ∑ τ, (G μ ρ * G ν τ) * (H μ ν * L ρ τ)) =
      ∑ μ, ∑ τ, ∑ ν, ∑ ρ, (G μ ρ * G ν τ) * (H μ ν * L ρ τ) := by
    apply Finset.sum_congr rfl
    intro μ _
    calc
      _ = ∑ ν, ∑ τ, ∑ ρ, (G μ ρ * G ν τ) * (H μ ν * L ρ τ) := by
        apply Finset.sum_congr rfl
        intro ν _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hs]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro τ _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ν _
  apply Finset.sum_congr rfl
  intro ρ _
  rw [hL τ ρ, hG.apply ρ μ]
  ring

theorem tPair_eq_cutSum (G : Matrix σ σ K) (H L : List ℕ → Matrix σ σ K)
    (w : List ℕ) :
    tPair G H L w = cutSum (fun x y => rawPairValue G (H x) (L y)) w := by
  rw [tPair_fun]
  simp only [rawPairValue, cutSum_finset_sum]
  simp only [ActualYMBlockContractions20261003.cutSum_smul]
  rfl

theorem fieldRawWith_mul_metric_actual (G : Matrix σ σ K) (p e : ℕ → σ → K)
    (w : List ℕ) : fieldRawWith p (current G p e) w * G = field G p e w := by
  rw [← fieldWith_actual]
  rfl

theorem actual_tPair_eq_negative_trace {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (w : List ℕ) :
    tPair G (fieldRawWith p (current G p e)) (fieldRawWith p (current G p e)) w =
      cutSum (fun x y => -trace (field G p e x * field G p e y)) w := by
  rw [tPair_eq_cutSum]
  apply cutSum_congr
  intro x y
  rw [rawPairValue_eq_neg_trace hG _ _ (raw_skew p (current G p e) y),
    fieldRawWith_mul_metric_actual, fieldRawWith_mul_metric_actual]

theorem actual_double_convolution_eq_full3 {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (a : ℕ) (w : List ℕ) :
    convolution (fun u => dot G (e a) (response G p (current G p e) (p a) u))
      (tPair G (fieldRawWith p (current G p e)) (fieldRawWith p (current G p e))) w =
      full3 (fun x y z => -doubleTrace G p e a x y z) w := by
  change cutSum (fun x r =>
    dot G (e a) (response G p (current G p e) (p a) x) *
      tPair G (fieldRawWith p (current G p e)) (fieldRawWith p (current G p e)) r) w = _
  simp_rw [actual_tPair_eq_negative_trace hG]
  unfold full3
  apply cutSum_congr
  intro x r
  rw [← ActualYMBlockContractions20261003.cutSum_smul]
  apply cutSum_congr
  intro y z
  simp only [doubleTrace, response, fieldWith_actual, ActualYMT8Dictionary20261003.B, mul_neg]

end YMEYM.ActualYMSecondDoubleTrace20261003

