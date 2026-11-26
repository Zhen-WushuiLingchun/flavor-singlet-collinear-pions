import YMEYM.ActualYMSecondDoubleTrace20261003
import YMEYM.ActualYMWeightedBlockContractions20261003
import YMEYM.ActualYMBlockContractions20261003
import YMEYM.ActualYMRawDifferential20261003
import YMEYM.ActualYMTensorTrace20261003
import YMEYM.ActualYMTraceComponents20261003
import YMEYM.ActualYMWeightedThreeCycle20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyRowIdentity
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.F4RowCutProduct20261003

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMWeightedDoubleTrace20261003.lean`.
Original SHA-256 `0e85255021ec408ffdef25d67584e43f9e81e1c9bc7174c331ada4404c281a83`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMWeightedDoubleTrace20261003

open Matrix TensorGenerators275 CayleyRowIdentity
open DiskWordConvolution DiskShufflePrimitive F4RowCutProduct20261003
open ActualYMWordDifferential20261003 ActualYMWilsonTrace20261003
open ActualYMTraceComponents20261003 ActualYMTensorTrace20261003
open ActualYMBlockContractions20261003
open ActualYMWeightedThreeCycle20261003 ActualYMCyclicTriple20261003
open ActualYMRawDifferential20261003 ActualYMSecondDoubleTrace20261003

variable {K σ : Type*} [Field K] [Fintype σ]

theorem full3_rawPair_fun (G : Matrix σ σ K) (n : List ℕ → K)
    (H L : List ℕ → Matrix σ σ K) :
    (fun w => full3 (fun x y z => n x * rawPairValue G (H y) (L z)) w) =
      convolution n (tPair G H L) := by
  funext w
  change full3 (fun x y z => n x * rawPairValue G (H y) (L z)) w =
    cutSum (fun x r => n x * tPair G H L r) w
  simp_rw [tPair_eq_cutSum]
  simp only [full3, cutSum_smul]

theorem scalar_rawPair_components (G H L : Matrix σ σ K) (n : K) :
    n * rawPairValue G H L = ∑ μ, ∑ ν, ∑ ρ, ∑ τ,
      G μ ρ * G ν τ * (n * H μ ν * L ρ τ) := by
  unfold rawPairValue
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro τ _
  ring

theorem T1_rawPair_orbit (G : Matrix σ σ K) (base : ℕ → K) (c : List ℕ)
    (ht : wordWeight base c = 0) (Ak n : List ℕ → K) (hA : Ak [] = 0) (hn : n [] = 0)
    (H : List ℕ → Matrix σ σ K) (hH : H [] = 0) :
    T1 base c Ak (fun w => full3 (fun x y z => n x * rawPairValue G (H y) (H z)) w) +
      T1 base c Ak (fun w => full3 (fun x y z => n z * rawPairValue G (H x) (H y)) w) +
      T1 base c Ak (fun w => full3 (fun x y z => n y * rawPairValue G (H z) (H x)) w) =
      3 * T1 base c Ak (convolution n (tPair G H H)) +
      4 * T0 base c (convolution (covD base Ak n) (tPair G H H)) +
      2 * T0 base c (convolution n (tPair G (covTensor base Ak H) H)) := by
  classical
  rw [← full3_rawPair_fun G n H H,
    ← full3_rawPair_fun G (covD base Ak n) H H,
    ← full3_rawPair_fun G n (covTensor base Ak H) H]
  simp only [scalar_rawPair_components, full3_finset_sum, full3_smul,
    T1_finset_sum, T1_smul, T0_finset_sum, T0_smul, covTensor, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro τ _
  have hr1 : (fun x y z => n z * H x μ ν * H y ρ τ) =
      (fun x y z => H x μ ν * H y ρ τ * n z) := by
    funext x y z
    ring
  have hr2 : (fun x y z => n y * H z μ ν * H x ρ τ) =
      (fun x y z => H x ρ τ * n y * H z μ ν) := by
    funext x y z
    ring
  rw [hr1, hr2]
  have hp := T1_full3_cycle_sum base c ht Ak n (fun u => H u μ ν) (fun u => H u ρ τ)
    hA hn (by rw [hH]; rfl) (by rw [hH]; rfl)
  linear_combination (G μ ρ * G ν τ) * hp

end YMEYM.ActualYMWeightedDoubleTrace20261003

