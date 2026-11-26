import YMEYM.ActualYMWeightedThreeCycle20261003
import YMEYM.ActualYMBlockContractions20261003
import YMEYM.ActualYMCyclicTriple20261003
import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMTensorIntegration20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.F4RowCutProduct20261003
import YMEYM.TensorGenerators275

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMWeightedBlockContractions20261003.lean`.
Original SHA-256 `7cab01162dea4eddc79c6eb8a8f3ed80b3843a4992b46cfb5e5494db92345814`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMWeightedBlockContractions20261003

open Matrix TensorGenerators275
open ActualYMWordDifferential20261003 ActualYMWilsonTrace20261003
open ActualYMTraceComponents20261003 ActualYMBlockContractions20261003
open ActualYMWeightedThreeCycle20261003 ActualYMCyclicTriple20261003
open ActualYMRawDifferential20261003 ActualYMTensorIntegration20261003
open F4RowCutProduct20261003

variable {K σ : Type*} [Field K] [Fintype σ]

theorem T1_vector_field_orbit {G : Matrix σ σ K} (hG : G.IsSymm)
    (base : ℕ → K) (c : List ℕ) (ht : wordWeight base c = 0)
    (Ak : List ℕ → K) (hA : Ak [] = 0)
    (B E : List ℕ → σ → K) (H : List ℕ → Matrix σ σ K)
    (hB : B [] = 0) (hE : E [] = 0) (hH : H [] = 0) :
    T1 base c Ak (fun w => full3 (fun x y z => dot G (B x) ((H y * G) *ᵥ E z)) w) +
      T1 base c Ak (fun w => full3 (fun x y z => dot G (B z) ((H x * G) *ᵥ E y)) w) +
      T1 base c Ak (fun w => full3 (fun x y z => dot G (B y) ((H z * G) *ᵥ E x)) w) =
      3 * T1 base c Ak (X G B H E) +
      4 * T0 base c (X G (covVector base Ak B) H E) +
      2 * T0 base c (X G B (covTensor base Ak H) E) := by
  classical
  simp only [vector_field_components hG, full3_finset_sum, full3_smul,
    T1_finset_sum, T1_smul, X_fun, T0_finset_sum, T0_smul, covVector, covTensor,
    ← full3_separable_fun, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ν _
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ρ _
  have hr1 : (fun x y z => B z ρ * H x μ ν * E y τ) =
      (fun x y z => H x μ ν * E y τ * B z ρ) := by
    funext x y z
    ring
  have hr2 : (fun x y z => B y ρ * H z μ ν * E x τ) =
      (fun x y z => E x τ * B y ρ * H z μ ν) := by
    funext x y z
    ring
  rw [hr1, hr2]
  have hp := T1_full3_cycle_sum base c ht Ak (fun u => B u ρ) (fun u => H u μ ν) (fun u => E u τ)
    hA (by rw [hB]; rfl) (by rw [hH]; rfl) (by rw [hE]; rfl)
  linear_combination (G ν τ * G μ ρ) * hp

theorem T1_vector_field_orbit_Y {G : Matrix σ σ K} (hG : G.IsSymm)
    (base : ℕ → K) (c : List ℕ) (ht : wordWeight base c = 0)
    (Ak : List ℕ → K) (hA : Ak [] = 0)
    (B E : List ℕ → σ → K) (H : List ℕ → Matrix σ σ K)
    (hB : B [] = 0) (hE : E [] = 0) (hH : H [] = 0) :
    T1 base c Ak (fun w => full3 (fun x y z => dot G (B y) ((H x * G) *ᵥ E z)) w) +
      T1 base c Ak (fun w => full3 (fun x y z => dot G (B x) ((H z * G) *ᵥ E y)) w) +
      T1 base c Ak (fun w => full3 (fun x y z => dot G (B z) ((H y * G) *ᵥ E x)) w) =
      3 * T1 base c Ak (Y G B H E) +
      4 * T0 base c (Y G B (covTensor base Ak H) E) +
      2 * T0 base c (Y G (covVector base Ak B) H E) := by
  classical
  simp only [vector_field_components hG, full3_finset_sum, full3_smul,
    T1_finset_sum, T1_smul, Y_fun, T0_finset_sum, T0_smul, covVector, covTensor,
    ← full3_separable_fun, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ν _
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ρ _
  have hr0 : (fun x y z => B y ρ * H x μ ν * E z τ) =
      (fun x y z => H x μ ν * B y ρ * E z τ) := by
    funext x y z
    ring
  have hr1 : (fun x y z => B x ρ * H z μ ν * E y τ) =
      (fun x y z => B x ρ * E y τ * H z μ ν) := by
    funext x y z
    ring
  have hr2 : (fun x y z => B z ρ * H y μ ν * E x τ) =
      (fun x y z => E x τ * H y μ ν * B z ρ) := by
    funext x y z
    ring
  rw [hr0, hr1, hr2]
  have hp := T1_full3_cycle_sum base c ht Ak (fun u => H u μ ν) (fun u => B u ρ) (fun u => E u τ)
    hA (by rw [hH]; rfl) (by rw [hB]; rfl) (by rw [hE]; rfl)
  linear_combination (G ν τ * G μ ρ) * hp

end YMEYM.ActualYMWeightedBlockContractions20261003

