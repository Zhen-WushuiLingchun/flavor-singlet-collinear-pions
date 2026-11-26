import YMEYM.ActualYMQuadraticCoefficients20261003
import YMEYM.F4RowZero20261003
import YMEYM.ActualYMFiniteWilson20261003
import YMEYM.ActualYMTensorIntegration20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.CayleyRowIdentity
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.F4RowCutProduct20261003
import YMEYM.F4RowWord20261003
import YMEYM.RootVectorInsertion20261002
import YMEYM.TensorGenerators275
import YMEYM.TensorSpecialization281Rel

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMBlockContractions20261003.lean`.
Original SHA-256 `4d09c3c1781bd2d937717f65c616737d7f2cb776ef8ee9bed8dfbca6b94e0fcc`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMBlockContractions20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003 ActualYMFiniteWilson20261003
open ActualYMWilsonTrace20261003 ActualYMVariationalTrace20261003
open ActualYMContractions20261003 ActualYMDifferentialContractions20261003
open ActualYMTraceComponents20261003 ActualYMN1Coefficients20261003
open ActualYMRawDifferential20261003 ActualYMTracePairing20261003
open ActualYMTensorTrace20261003 ActualYMRawContractions20261003 ActualYMTensorIntegration20261003
open ActualYMQuadraticCoefficients20261003 DiskWordConvolution DiskShufflePrimitive
open F4RowCutProduct20261003 F4RowZero20261003
open CayleyRowIdentity RootVectorInsertion20261002

variable {K : Type*} [Field K]

theorem cutSum_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → List ℕ → List ℕ → K) (w : List ℕ) :
    cutSum (fun x y => ∑ i ∈ s, f i x y) w = ∑ i ∈ s, cutSum (f i) w := by
  unfold cutSum
  exact list_sum_finset_sum (cuts w) s (fun xy i => f i xy.1 xy.2)

theorem cutSum_smul (s : K) (f : List ℕ → List ℕ → K) (w : List ℕ) :
    cutSum (fun x y => s * f x y) w = s * cutSum f w := by
  unfold cutSum
  exact List.sum_map_mul_left (cuts w) (fun xy => f xy.1 xy.2) s

theorem full3_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → List ℕ → List ℕ → List ℕ → K) (w : List ℕ) :
    full3 (fun x y z => ∑ i ∈ s, f i x y z) w = ∑ i ∈ s, full3 (f i) w := by
  unfold full3
  simp only [cutSum_finset_sum]

theorem full3_smul (s : K) (f : List ℕ → List ℕ → List ℕ → K) (w : List ℕ) :
    full3 (fun x y z => s * f x y z) w = s * full3 f w := by
  unfold full3
  simp only [cutSum_smul]

theorem full3_separable (f g h : List ℕ → K) (w : List ℕ) :
    full3 (fun x y z => f x * g y * h z) w = convolution f (convolution g h) w := by
  unfold full3 convolution
  simp only [mul_assoc, cutSum_smul]

variable {σ : Type*} [Fintype σ]

theorem sum4_outer_swap (f : σ → σ → σ → σ → K) :
    (∑ μ, ∑ ν, ∑ ρ, ∑ τ, f μ ν ρ τ) = ∑ ρ, ∑ τ, ∑ μ, ∑ ν, f μ ν ρ τ := by
  have hp : (∑ x : σ × σ, ∑ y : σ × σ, f x.1 x.2 y.1 y.2) =
      ∑ y : σ × σ, ∑ x : σ × σ, f x.1 x.2 y.1 y.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using hp

theorem vector_field_components {G : Matrix σ σ K} (hG : G.IsSymm)
    (B E : σ → K) (H : Matrix σ σ K) :
    dot G B ((H * G) *ᵥ E) = ∑ ν, ∑ τ, ∑ μ, ∑ ρ,
      G ν τ * G μ ρ * (B ρ * H μ ν * E τ) := by
  rw [← Matrix.mulVec_mulVec, dot_components]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm, sum4_outer_swap]
  apply Finset.sum_congr rfl
  intro ν _
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ρ _
  rw [hG.apply ρ μ]
  ring

theorem X_eq_full3 {G : Matrix σ σ K} (hG : G.IsSymm)
    (B E : List ℕ → σ → K) (H : List ℕ → Matrix σ σ K) (w : List ℕ) :
    X G B H E w = full3 (fun x y z => dot G (B x) ((H y * G) *ᵥ E z)) w := by
  simp only [vector_field_components hG, full3_finset_sum, full3_smul, full3_separable, X_fun]

theorem Y_fun (G : Matrix σ σ K) (B : List ℕ → σ → K)
    (H : List ℕ → Matrix σ σ K) (E : List ℕ → σ → K) :
    Y G B H E = (fun w => ∑ ν, ∑ τ, ∑ μ, ∑ ρ, G ν τ * G μ ρ * convolution
      (fun u => H u μ ν) (convolution (fun u => B u ρ) (fun u => E u τ)) w) := by
  simp only [Y, vPair_fun, rightTensorProduct, convolution_finset_sum_left_fun,
    convolution_smul_left_fun, convolution_assoc_fun]
  funext w
  simp only [Finset.mul_sum, mul_assoc]

theorem Y_eq_full3 {G : Matrix σ σ K} (hG : G.IsSymm)
    (B E : List ℕ → σ → K) (H : List ℕ → Matrix σ σ K) (w : List ℕ) :
    Y G B H E w = full3 (fun x y z => dot G (B y) ((H x * G) *ᵥ E z)) w := by
  have hh : ∀ x y z : List ℕ, dot G (B y) ((H x * G) *ᵥ E z) =
      ∑ ν, ∑ τ, ∑ μ, ∑ ρ, G ν τ * G μ ρ * (H x μ ν * B y ρ * E z τ) := by
    intro x y z
    rw [vector_field_components hG]
    apply Finset.sum_congr rfl
    intro ν _
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro μ _
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  simp only [hh, full3_finset_sum, full3_smul, full3_separable, Y_fun]

end YMEYM.ActualYMBlockContractions20261003

