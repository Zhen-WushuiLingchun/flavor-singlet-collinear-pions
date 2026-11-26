import YMEYM.ActualYMT8Dictionary20261003
import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMCovariant20261003
import YMEYM.ActualYMFiniteWilson20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskWordConvolution
import YMEYM.RootVectorInsertion20261002
import YMEYM.TensorGenerators275
import YMEYM.TensorWardF4285Field
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMDifferentialContractions20261003.lean`.
Original SHA-256 `9b162c288f2dccb29d36d493b780e79fb8a39c66d7f49060d709451c0b2f179c`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMDifferentialContractions20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMCovariant20261003 ActualYMWordDifferential20261003
open ActualYMFiniteWilson20261003 ActualYMContractions20261003
open RootVectorInsertion20261002 DiskShufflePrimitive DiskWordConvolution

variable {K σ : Type*} [Field K] [Fintype σ]

theorem covD_smul_fun (wt : ℕ → K) (A f : List ℕ → K) (s : K) :
    covD wt A (fun w => s * f w) = (fun w => s * covD wt A f w) := by
  funext w
  simp only [covD, wordDeriv_smul, DiskWordConvolution.commutator,
    convolution_smul_left, convolution_smul_right]
  ring

theorem curvature_response_fun {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0) (k n : σ → K) :
    curvature (fun i => dot G k (p i)) (fun i => dot G n (p i))
      (connection G J k) (connection G J n) =
      (fun w => dot G n (response G p J k w)) := by
  funext w
  exact curvature_response hG p J hJ k n w

omit [Fintype σ] in
theorem wordWeight_coordinate (p : ℕ → σ → K) (w : List ℕ) (μ : σ) :
    wordWeight (fun i => p i μ) w = mom p w μ := by
  simp only [wordWeight, mom, list_sum_apply, List.map_map, Function.comp_def]

omit [Fintype σ] in
theorem sum2_finset_sum {ι : Type*} (w : List ℕ) (s : Finset ι)
    (f : ι → List ℕ → List ℕ → K) :
    sum2 w (fun x y => ∑ i ∈ s, f i x y) = ∑ i ∈ s, sum2 w (f i) := by
  unfold sum2
  exact list_sum_finset_sum (splits2 w) s (fun xy i => f i xy.1 xy.2)

def covDiv (G : Matrix σ σ K) (p : ℕ → σ → K) (J Y : List ℕ → σ → K) (w : List ℕ) : K :=
  ∑ μ, ∑ ν, G μ ν * covD (fun i => p i μ) (fun u => J u μ) (fun u => Y u ν) w

theorem covDiv_eq_vector (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J Y : List ℕ → σ → K) (hJ : J [] = 0) (hY : Y [] = 0) (w : List ℕ) :
    covDiv G p J Y w = dot G (mom p w) (Y w) -
      sum2 w (fun x y => dot G (J x) (Y y) - dot G (J y) (Y x)) := by
  classical
  have hc : ∀ μ ν : σ,
      G μ ν * covD (fun i => p i μ) (fun u => J u μ) (fun u => Y u ν) w =
      G μ ν * mom p w μ * Y w ν - sum2 w (fun x y =>
        G μ ν * J x μ * Y y ν - G μ ν * J y μ * Y x ν) := by
    intro μ ν
    rw [covD, wordDeriv, wordWeight_coordinate,
      commutator_splits2 (fun u => J u μ) (fun u => Y u ν)
        (congrFun hJ μ) (congrFun hY ν)]
    change G μ ν * (mom p w μ * Y w ν -
      sum2 w (fun x y => J x μ * Y y ν - Y x ν * J y μ)) = _
    rw [mul_sub]
    congr 1
    · ring
    · rw [show G μ ν * sum2 w (fun x y => J x μ * Y y ν - Y x ν * J y μ) =
          sum2 w (fun x y => G μ ν * (J x μ * Y y ν - Y x ν * J y μ)) by
            simpa only [smul_eq_mul] using smul_sum2_gen (G μ ν) w
              (fun x y => J x μ * Y y ν - Y x ν * J y μ)]
      apply sum2_congr
      intro x y _ _ _
      ring
  simp only [covDiv, hc, Finset.sum_sub_distrib, dot_components]
  congr 1
  have hs : sum2 w (fun x y => ∑ μ, ∑ ν,
      (G μ ν * J x μ * Y y ν - G μ ν * J y μ * Y x ν)) =
      ∑ μ, ∑ ν, sum2 w (fun x y =>
        G μ ν * J x μ * Y y ν - G μ ν * J y μ * Y x ν) := by
    simp only [sum2_finset_sum]
  rw [← hs]
  apply sum2_congr
  intro x y _ _ _
  simp only [Finset.sum_sub_distrib]

theorem response_nil (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (k : σ → K) : response G p J k [] = 0 := by
  simp [response, fieldWith, fieldRawWith, mom_nil, wedge, sum2_nil]

theorem covDiv_response (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (hJ : J [] = 0) (k : σ → K) (w : List ℕ) :
    covDiv G p J (response G p J k) w = contractedDiv G p J k w := by
  rw [covDiv_eq_vector G p J _ hJ (response_nil G p J k), contractedDiv]

end YMEYM.ActualYMDifferentialContractions20261003

