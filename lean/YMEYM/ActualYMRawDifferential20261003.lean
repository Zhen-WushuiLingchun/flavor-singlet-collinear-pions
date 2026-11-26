import YMEYM.ActualYMN1Coefficients20261003
import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMCovariant20261003
import YMEYM.ActualYMDifferentialContractions20261003
import YMEYM.ActualYMRowReroot20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskWordConvolution
import YMEYM.F4RowInterface20261003
import YMEYM.RootVectorInsertion20261002
import YMEYM.TensorGenerators275
import YMEYM.TensorSpecialization281Rel
import YMEYM.TensorWardF4285Field
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMRawDifferential20261003.lean`.
Original SHA-256 `5f190630ae92caabaeff369a27350590c364ed600b84e868d9920079b1cdf038`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMRawDifferential20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMCovariant20261003 ActualYMWordDifferential20261003
open ActualYMFiniteWilson20261003 ActualYMContractions20261003
open ActualYMDifferentialContractions20261003 ActualYMTraceComponents20261003
open ActualYMRowReroot20261003 ActualYMN1Coefficients20261003
open RootVectorInsertion20261002 DiskShufflePrimitive DiskWordConvolution
open F4RowInterface20261003 CayleyRowIdentity

variable {K σ : Type*} [Field K] [Fintype σ]

omit [Fintype σ] in
theorem raw_skew (p : ℕ → σ → K) (J : List ℕ → σ → K)
    (w : List ℕ) (μ ν : σ) : fieldRawWith p J w μ ν = -fieldRawWith p J w ν μ := by
  simp only [fieldRawWith, wedge, Matrix.sub_apply, Matrix.vecMulVec_apply,
    sum2, list_sum_matrix_apply, List.map_map, Function.comp_def]
  have hs : ((splits2 w).map fun xy => J xy.1 μ * J xy.2 ν - J xy.2 μ * J xy.1 ν).sum =
      -((splits2 w).map fun xy => J xy.1 ν * J xy.2 μ - J xy.2 ν * J xy.1 μ).sum := by
    change sum2 w (fun x y => J x μ * J y ν - J y μ * J x ν) =
      -sum2 w (fun x y => J x ν * J y μ - J y ν * J x μ)
    rw [← sum2_neg]
    apply sum2_congr
    intro x y _ _ _
    ring
  rw [hs]
  ring

omit [Fintype σ] in
theorem raw_nil (p : ℕ → σ → K) (J : List ℕ → σ → K) : fieldRawWith p J [] = 0 := by
  simp [fieldRawWith, mom_nil, wedge, sum2_nil]

omit [Fintype σ] in
theorem curvature_raw_fun (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0)
    (μ ν : σ) : curvature (fun i => p i μ) (fun i => p i ν)
      (fun u => J u μ) (fun u => J u ν) = (fun u => fieldRawWith p J u μ ν) := by
  funext w
  exact curvature_fieldRawWith p J hJ μ ν w

omit [Fintype σ] in
def covTensor (wt : ℕ → K) (A : List ℕ → K) (H : List ℕ → Matrix σ σ K) :
    List ℕ → Matrix σ σ K := fun w μ ν => covD wt A (fun u => H u μ ν) w

omit [Fintype σ] in
theorem covTensor_component (wt : ℕ → K) (A : List ℕ → K)
    (H : List ℕ → Matrix σ σ K) (μ ν : σ) :
    (fun w => covTensor wt A H w μ ν) = covD wt A (fun u => H u μ ν) := rfl

omit [Fintype σ] in
theorem covTensor_nil (wt : ℕ → K) (A : List ℕ → K) (H : List ℕ → Matrix σ σ K) :
    covTensor wt A H [] = 0 := by
  ext μ ν
  simp [covTensor, covD, wordDeriv, wordWeight, DiskWordConvolution.commutator, convolution_nil, mul_comm]

theorem raw_bianchi {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0)
    (k : σ → K) (μ ν : σ) (w : List ℕ) :
    covD (fun i => dot G k (p i)) (connection G J k) (fun u => fieldRawWith p J u μ ν) w =
      covD (fun i => p i μ) (fun u => J u μ) (fun u => response G p J k u ν) w -
      covD (fun i => p i ν) (fun u => J u ν) (fun u => response G p J k u μ) w := by
  have h := bianchi (fun i => dot G k (p i)) (fun i => p i μ) (fun i => p i ν)
    (connection G J k) (fun u => J u μ) (fun u => J u ν) w
  have hs : curvature (fun i => p i ν) (fun i => dot G k (p i))
      (fun u => J u ν) (connection G J k) = (fun u => (-1 : K) * response G p J k u ν) := by
    funext u
    rw [curvature_skew]
    rw [curvature_response_component_fun hG p J hJ k ν]
    ring
  rw [curvature_raw_fun p J hJ μ ν, hs,
    curvature_response_component_fun hG p J hJ k μ, covD_smul_fun] at h
  linear_combination h

def rawDiv (G : Matrix σ σ K) (p : ℕ → σ → K) (J : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) : List ℕ → σ → K :=
  fun w ν => ∑ μ, ∑ α, G μ α * covD (fun i => p i α) (fun u => J u α) (fun u => H u μ ν) w

theorem rawDiv_eq_neg_divergence (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (hJ : J [] = 0) (w : List ℕ) :
    rawDiv G p J (fieldRawWith p J) w = -divergenceWith G p J w := by
  ext ν
  have hc : ∀ μ α : σ,
      G μ α * covD (fun i => p i α) (fun u => J u α) (fun u => fieldRawWith p J u μ ν) w =
        -(fieldRawWith p J w ν μ * G μ α * mom p w α) -
        sum2 w (fun x y => fieldRawWith p J x ν μ * G μ α * J y α -
          fieldRawWith p J y ν μ * G μ α * J x α) := by
    intro μ α
    rw [covD, wordDeriv, wordWeight_coordinate,
      commutator_splits2 (fun u => J u α) (fun u => fieldRawWith p J u μ ν)
        (congrFun hJ α) (by rw [raw_nil]; rfl)]
    change G μ α * (mom p w α * fieldRawWith p J w μ ν -
      sum2 w (fun x y => J x α * fieldRawWith p J y μ ν - fieldRawWith p J x μ ν * J y α)) = _
    rw [raw_skew p J w μ ν]
    have hs : sum2 w (fun x y => J x α * fieldRawWith p J y μ ν - fieldRawWith p J x μ ν * J y α) =
        sum2 w (fun x y => fieldRawWith p J x ν μ * J y α - fieldRawWith p J y ν μ * J x α) := by
      apply sum2_congr
      intro x y _ _ _
      rw [raw_skew p J x μ ν, raw_skew p J y μ ν]
      ring
    rw [hs, mul_sub]
    congr 1
    · ring
    · rw [show G μ α * sum2 w (fun x y => fieldRawWith p J x ν μ * J y α -
          fieldRawWith p J y ν μ * J x α) = sum2 w (fun x y => G μ α *
          (fieldRawWith p J x ν μ * J y α - fieldRawWith p J y ν μ * J x α)) by
            simpa only [smul_eq_mul] using smul_sum2_gen (G μ α) w
              (fun x y => fieldRawWith p J x ν μ * J y α - fieldRawWith p J y ν μ * J x α)]
      apply sum2_congr
      intro x y _ _ _
      ring
  have ha : ∀ (u : List ℕ) (v : σ → K), (fieldWith G p J u *ᵥ v) ν =
      ∑ μ, ∑ α, fieldRawWith p J u ν μ * G μ α * v α := by
    intro u v
    rw [fieldWith, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hs : (sum2 w (fun x y => fieldWith G p J x *ᵥ J y - fieldWith G p J y *ᵥ J x)) ν =
      sum2 w (fun x y => (fieldWith G p J x *ᵥ J y) ν - (fieldWith G p J y *ᵥ J x) ν) := by
    simp only [sum2, list_sum_apply, List.map_map, Function.comp_def, Pi.sub_apply]
  simp only [rawDiv, hc, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    divergenceWith, Pi.neg_apply, Pi.add_apply, hs, ha]
  have hs' : sum2 w (fun x y => (∑ μ, ∑ α, fieldRawWith p J x ν μ * G μ α * J y α) -
      (∑ μ, ∑ α, fieldRawWith p J y ν μ * G μ α * J x α)) =
      ∑ μ, ∑ α, sum2 w (fun x y => fieldRawWith p J x ν μ * G μ α * J y α -
        fieldRawWith p J y ν μ * G μ α * J x α) := by
    simp only [← Finset.sum_sub_distrib, sum2_finset_sum]
  rw [hs']
  ring

theorem rawDiv_nil (G : Matrix σ σ K) (p : ℕ → σ → K) (J : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) : rawDiv G p J H [] = 0 := by
  ext ν
  simp [rawDiv, covD, wordDeriv, wordWeight, DiskWordConvolution.commutator, convolution_nil, mul_comm]

theorem actual_rawDiv_proper {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W)
    {r : ℕ} (hr : r ≤ W.length) {v : List ℕ}
    (hv : v <:+: rotateWord (W ++ [b]) r) (hne : v ≠ []) (hlen : v.length ≤ W.length) :
    rawDiv G p (current G p e) (fieldRawWith p (current G p e)) v = 0 := by
  rw [rawDiv_eq_neg_divergence G p _ (current_nil G p e),
    actual_hard_block_eom h hr hv hne hlen, neg_zero]

omit [Fintype σ] in
/-- Every derivative is zero at the empty word. -/
theorem covD_nil (wt : ℕ → K) (A f : List ℕ → K) : covD wt A f [] = 0 := by
  simp [covD, wordDeriv, wordWeight, DiskWordConvolution.commutator, convolution_nil, mul_comm]

omit [Fintype σ] in
theorem covD_add_fun (wt : ℕ → K) (A f g : List ℕ → K) :
    covD wt A (fun w => f w + g w) = (fun w => covD wt A f w + covD wt A g w) := by
  funext w
  simp only [covD, partial_add, commutator_add_right]
  ring

omit [Fintype σ] in
theorem covD_sub_fun (wt : ℕ → K) (A f g : List ℕ → K) :
    covD wt A (fun w => f w - g w) = (fun w => covD wt A f w - covD wt A g w) := by
  funext w
  simp only [covD, partial_sub, commutator_sub_right]
  ring

omit [Fintype σ] in
theorem covD_commutator_fun (wt : ℕ → K) (A f g : List ℕ → K) :
    covD wt A (DiskWordConvolution.commutator f g) = (fun w =>
      DiskWordConvolution.commutator (covD wt A f) g w +
      DiskWordConvolution.commutator f (covD wt A g) w) := by
  funext w
  rw [commutator_fun, covD_sub_fun]
  simp only [covD_convolution, DiskWordConvolution.commutator]
  ring

theorem coordinate_kappa_commute {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0)
    (k : σ → K) (μ : σ) (f : List ℕ → K) :
    covD (fun i => p i μ) (fun u => J u μ)
      (covD (fun i => dot G k (p i)) (connection G J k) f) = (fun w =>
        covD (fun i => dot G k (p i)) (connection G J k)
          (covD (fun i => p i μ) (fun u => J u μ) f) w +
        DiskWordConvolution.commutator (fun u => response G p J k u μ) f w) := by
  funext w
  have hc := covD_commutator (fun i => p i μ) (fun i => dot G k (p i))
    (fun u => J u μ) (connection G J k) f w
  have hh : curvature (fun i => p i μ) (fun i => dot G k (p i))
      (fun u => J u μ) (connection G J k) = (fun u => (-1 : K) * response G p J k u μ) := by
    funext u
    rw [curvature_skew, curvature_response_component_fun hG p J hJ k μ]
    ring
  rw [hh] at hc
  simp only [DiskWordConvolution.commutator, convolution_smul_left, convolution_smul_right] at hc ⊢
  linear_combination hc

theorem coordinate_kappa_twice {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0)
    (k : σ → K) (μ : σ) (f : List ℕ → K) :
    covD (fun i => p i μ) (fun u => J u μ)
      (covD (fun i => dot G k (p i)) (connection G J k)
        (covD (fun i => dot G k (p i)) (connection G J k) f)) = (fun w =>
      covD (fun i => dot G k (p i)) (connection G J k)
        (covD (fun i => dot G k (p i)) (connection G J k)
          (covD (fun i => p i μ) (fun u => J u μ) f)) w +
      2 * DiskWordConvolution.commutator (fun u => response G p J k u μ)
        (covD (fun i => dot G k (p i)) (connection G J k) f) w +
      DiskWordConvolution.commutator
        (covD (fun i => dot G k (p i)) (connection G J k) (fun u => response G p J k u μ)) f w) := by
  rw [coordinate_kappa_commute hG p J hJ k μ,
    coordinate_kappa_commute hG p J hJ k μ, covD_add_fun, covD_commutator_fun]
  funext w
  ring

end YMEYM.ActualYMRawDifferential20261003

