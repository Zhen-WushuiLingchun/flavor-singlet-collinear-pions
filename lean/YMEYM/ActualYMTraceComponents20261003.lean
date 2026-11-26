import YMEYM.ActualYMRowTrace20261003
import YMEYM.ActualYMVariationalTrace20261003
import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMCovariant20261003
import YMEYM.ActualYMDifferentialContractions20261003
import YMEYM.ActualYMFiniteWilson20261003
import YMEYM.ActualYMTwistedDerivative20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.DiskWeightedInsertion
import YMEYM.RootVectorInsertion20261002
import YMEYM.TensorGenerators275
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMTraceComponents20261003.lean`.
Original SHA-256 `604386cf61f0679a1c400a2e480df1b32a34b2be5fc39190a233593ea74c6540`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMTraceComponents20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMTwistedDerivative20261003
open ActualYMFiniteWilson20261003 ActualYMWilsonTrace20261003
open ActualYMVariationalTrace20261003 ActualYMContractions20261003
open ActualYMCovariant20261003
open ActualYMDifferentialContractions20261003
open RootVectorInsertion20261002 DiskShufflePrimitive DiskWordConvolution

section Scalar

variable {K : Type*} [Field K]

theorem T1_add (wt : ℕ → K) (c : List ℕ) (A f g : List ℕ → K) :
    T1 wt c A (fun w => f w + g w) = T1 wt c A f + T1 wt c A g := by
  simp only [T1, convolution_add_right_fun, traceMoment_add, T0_add]
  ring

theorem T2_add (wt : ℕ → K) (c : List ℕ) (A f g : List ℕ → K) :
    T2 wt c A (fun w => f w + g w) = T2 wt c A f + T2 wt c A g := by
  simp only [T2, convolution_add_right_fun, traceMoment_add, T0_add]
  ring

theorem T3_add (wt : ℕ → K) (c : List ℕ) (A f g : List ℕ → K) :
    T3 wt c A (fun w => f w + g w) = T3 wt c A f + T3 wt c A g := by
  simp only [T3, convolution_add_right_fun, traceMoment_add, T0_add]
  ring

theorem T1_smul (wt : ℕ → K) (c : List ℕ) (A f : List ℕ → K) (s : K) :
    T1 wt c A (fun w => s * f w) = s * T1 wt c A f := by
  simp only [T1, convolution_smul_right_fun, traceMoment_smul, T0_smul]
  ring

theorem T2_smul (wt : ℕ → K) (c : List ℕ) (A f : List ℕ → K) (s : K) :
    T2 wt c A (fun w => s * f w) = s * T2 wt c A f := by
  simp only [T2, convolution_smul_right_fun, traceMoment_smul, T0_smul]
  ring

theorem T3_smul (wt : ℕ → K) (c : List ℕ) (A f : List ℕ → K) (s : K) :
    T3 wt c A (fun w => s * f w) = s * T3 wt c A f := by
  simp only [T3, convolution_smul_right_fun, traceMoment_smul, T0_smul]
  ring

theorem T0_finset_sum {ι : Type*} (wt : ℕ → K) (c : List ℕ) (s : Finset ι)
    (f : ι → List ℕ → K) :
    T0 wt c (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, T0 wt c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, T0_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, T0_add, ih]

theorem T1_finset_sum {ι : Type*} (wt : ℕ → K) (c : List ℕ) (A : List ℕ → K)
    (s : Finset ι) (f : ι → List ℕ → K) :
    T1 wt c A (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, T1 wt c A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, T1_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, T1_add, ih]

theorem T2_finset_sum {ι : Type*} (wt : ℕ → K) (c : List ℕ) (A : List ℕ → K)
    (s : Finset ι) (f : ι → List ℕ → K) :
    T2 wt c A (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, T2 wt c A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, T2_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, T2_add, ih]

theorem T3_finset_sum {ι : Type*} (wt : ℕ → K) (c : List ℕ) (A : List ℕ → K)
    (s : Finset ι) (f : ι → List ℕ → K) :
    T3 wt c A (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, T3 wt c A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, T3_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, T3_add, ih]

end Scalar

variable {K σ : Type*} [Field K] [Fintype σ]

theorem T2_dot (wt : ℕ → K) (c : List ℕ) (A : List ℕ → K) (G : Matrix σ σ K)
    (k : σ → K) (Y : List ℕ → σ → K) :
    T2 wt c A (fun w => dot G k (Y w)) = ∑ μ, ∑ ν, G μ ν * k μ * T2 wt c A (fun w => Y w ν) := by
  simp only [dot_components, T2_finset_sum, T2_smul]

theorem T3_dot (wt : ℕ → K) (c : List ℕ) (A : List ℕ → K) (G : Matrix σ σ K)
    (k : σ → K) (Y : List ℕ → σ → K) :
    T3 wt c A (fun w => dot G k (Y w)) = ∑ μ, ∑ ν, G μ ν * k μ * T3 wt c A (fun w => Y w ν) := by
  simp only [dot_components, T3_finset_sum, T3_smul]

def vPair (G : Matrix σ σ K) (Y Z : List ℕ → σ → K) : List ℕ → K :=
  fun w => ∑ μ, ∑ ν, G μ ν * convolution (fun u => Y u μ) (fun u => Z u ν) w

def covVector (wt : ℕ → K) (A : List ℕ → K) (Y : List ℕ → σ → K) : List ℕ → σ → K :=
  fun w μ => covD wt A (fun u => Y u μ) w

theorem vPair_fun (G : Matrix σ σ K) (Y Z : List ℕ → σ → K) :
    vPair G Y Z = (fun w => ∑ μ, ∑ ν, G μ ν *
      convolution (fun u => Y u μ) (fun u => Z u ν) w) := rfl

omit [Fintype σ] in
theorem covVector_component (wt : ℕ → K) (A : List ℕ → K) (Y : List ℕ → σ → K) (μ : σ) :
    (fun w => covVector wt A Y w μ) = covD wt A (fun u => Y u μ) := rfl

theorem covDiv_fun (G : Matrix σ σ K) (p : ℕ → σ → K) (J Y : List ℕ → σ → K) :
    covDiv G p J Y = (fun w => ∑ μ, ∑ ν, G μ ν *
      covD (fun i => p i μ) (fun u => J u μ) (fun u => Y u ν) w) := rfl

section CharacteristicZero

variable [CharZero K]

theorem T2_covDiv (wt : ℕ → K) (c : List ℕ) (A : List ℕ → K)
    (G : Matrix σ σ K) (p : ℕ → σ → K) (J Y : List ℕ → σ → K)
    (ht : wordWeight wt c = 0) (hA : A [] = 0) (hJ : J [] = 0) (hY : Y [] = 0) :
    T2 wt c A (covDiv G p J Y) = ∑ μ, ∑ ν, G μ ν *
      (mom p c μ * T2 wt c A (fun u => Y u ν) +
        2 * T1 wt c A (convolution
          (curvature wt (fun i => p i μ) A (fun u => J u μ)) (fun u => Y u ν)) +
        2 * T0 wt c (convolution
          (covD wt A (curvature wt (fun i => p i μ) A (fun u => J u μ))) (fun u => Y u ν))) := by
  have hd : ∀ μ ν : σ, T2 wt c A
      (covD (fun i => p i μ) (fun u => J u μ) (fun u => Y u ν)) =
      mom p c μ * T2 wt c A (fun u => Y u ν) +
        2 * T1 wt c A (convolution
          (curvature wt (fun i => p i μ) A (fun u => J u μ)) (fun u => Y u ν)) +
        2 * T0 wt c (convolution
          (covD wt A (curvature wt (fun i => p i μ) A (fun u => J u μ))) (fun u => Y u ν)) := by
    intro μ ν
    simpa only [wordWeight_coordinate] using
      T2_covD wt (fun i => p i μ) c ht A (fun u => J u μ) (fun u => Y u ν)
        hA (congrFun hJ μ) (congrFun hY ν)
  simp only [covDiv_fun, T2_finset_sum, T2_smul, hd]

theorem T3_covDiv (wt : ℕ → K) (c : List ℕ) (A : List ℕ → K)
    (G : Matrix σ σ K) (p : ℕ → σ → K) (J Y : List ℕ → σ → K)
    (ht : wordWeight wt c = 0) (hA : A [] = 0) (hJ : J [] = 0) (hY : Y [] = 0) :
    T3 wt c A (covDiv G p J Y) = ∑ μ, ∑ ν, G μ ν *
      (mom p c μ * T3 wt c A (fun u => Y u ν) +
        2 * T2 wt c A (convolution
          (curvature wt (fun i => p i μ) A (fun u => J u μ)) (fun u => Y u ν)) +
        2 * T1 wt c A (convolution
          (covD wt A (curvature wt (fun i => p i μ) A (fun u => J u μ))) (fun u => Y u ν)) +
        (4 / 3) * T0 wt c (convolution
          (covD wt A (covD wt A (curvature wt (fun i => p i μ) A (fun u => J u μ))))
            (fun u => Y u ν))) := by
  have hd : ∀ μ ν : σ, T3 wt c A
      (covD (fun i => p i μ) (fun u => J u μ) (fun u => Y u ν)) =
      mom p c μ * T3 wt c A (fun u => Y u ν) +
        2 * T2 wt c A (convolution
          (curvature wt (fun i => p i μ) A (fun u => J u μ)) (fun u => Y u ν)) +
        2 * T1 wt c A (convolution
          (covD wt A (curvature wt (fun i => p i μ) A (fun u => J u μ))) (fun u => Y u ν)) +
        (4 / 3) * T0 wt c (convolution
          (covD wt A (covD wt A (curvature wt (fun i => p i μ) A (fun u => J u μ))))
            (fun u => Y u ν)) := by
    intro μ ν
    simpa only [wordWeight_coordinate] using
      T3_covD wt (fun i => p i μ) c ht A (fun u => J u μ) (fun u => Y u ν)
        hA (congrFun hJ μ) (congrFun hY ν)
  simp only [covDiv_fun, T3_finset_sum, T3_smul, hd]

end CharacteristicZero

theorem curvature_response_component_fun {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0) (k : σ → K) (μ : σ) :
    curvature (fun i => dot G k (p i)) (fun i => p i μ)
      (connection G J k) (fun u => J u μ) = (fun w => response G p J k w μ) := by
  funext w
  rw [curvature, wordDeriv, wordDeriv, wordWeight_dot, wordWeight_coordinate,
    connection_fun, commutator_splits2 (fun u => dot G k (J u)) (fun u => J u μ)
      (by rw [hJ, dot_zero_right]) (congrFun hJ μ)]
  change dot G k (mom p w) * J w μ - mom p w μ * dot G k (J w) -
    sum2 w (fun x y => dot G k (J x) * J y μ - J x μ * dot G k (J y)) = _
  simp only [response, fieldWith_action, wedge_action, Pi.neg_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sum2, list_sum_apply, List.map_map, Function.comp_def]
  rw [dot_comm hG (J w) k, dot_comm hG (mom p w) k]
  have hs : ((splits2 w).map fun xy => dot G k (J xy.1) * J xy.2 μ - J xy.1 μ * dot G k (J xy.2)).sum =
      -((splits2 w).map fun xy => dot G (J xy.2) k * J xy.1 μ - dot G (J xy.1) k * J xy.2 μ).sum := by
    change sum2 w (fun x y => dot G k (J x) * J y μ - J x μ * dot G k (J y)) =
      -(sum2 w (fun x y => dot G (J y) k * J x μ - dot G (J x) k * J y μ))
    rw [← sum2_neg]
    unfold sum2
    congr 1
    apply List.map_congr_left
    intro xy _
    dsimp only
    rw [dot_comm hG (J xy.2) k, dot_comm hG (J xy.1) k]
    ring
  rw [hs]
  ring

end YMEYM.ActualYMTraceComponents20261003

