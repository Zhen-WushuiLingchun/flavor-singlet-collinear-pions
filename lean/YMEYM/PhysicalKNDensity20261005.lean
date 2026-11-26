import YMEYM.PhysicalKNParameters20261005
import Mathlib.LinearAlgebra.BilinearMap

/-! Literal Jac * directed PT * actual finite-distance KN, and the physical
massless momentum specialization with s_ab = B(p_a,p_b), without a factor 2. -/

namespace YMEYM.PhysicalKNDensity20261005

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005
open YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005
open YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.HamiltonPathDensity20261005
open YMEYM.CartesianDensityControls20261005
open YMEYM.ActualPairKobaNielsen20261005
open YMEYM.PhysicalKNParameters20261005
open YMEYM.PositiveKobaNielsenControls20261005
open scoped BigOperators

theorem shifted_mellin_powers (S : GapShape) (hS : 0 < S.size) (q : PairParameter S)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i) :
    (∏ v, (t v : ℂ) ^ (mellinExponentMap S hS q v - 1)) =
      (∏ v, (t v : ℂ)⁻¹) * ∏ v, (t v : ℂ) ^ ratioExponent S hS q v := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [mellinExponentMap_apply, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr (ht v).ne'),
    Complex.cpow_one]
  ring

theorem actual_density_general_table (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (q : PairParameter S) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) :
    ((actualJacobian S hS t * actualOpenPT S hS Q t : ℝ) : ℂ) * actualFiniteKN S hS q t =
      (∏ v, (t v : ℂ) ^ (mellinExponentMap S hS q v - 1)) *
        chartNumerator S hS Q (normalizerAbsorption S q) t := by
  rw [actual_density_complex_dictionary S hS Q t ht, chartNumerator_zero_parameters,
    actualFiniteKN_factor S hS q t ht, chartNumerator_absorption S hS Q q t ht,
    chartNumerator_eq_actual_unit_cpow S hS Q q t
      (fun i _ => ⟨(ht i).1.le, (ht i).2.le⟩),
    shifted_mellin_powers S hS q t (fun i => (ht i).1)]
  ring

theorem actual_density_uncancelled_normalizer (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (q : PairParameter S) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) :
    ((actualJacobian S hS t * actualOpenPT S hS Q t : ℝ) : ℂ) * actualFiniteKN S hS q t =
      (∏ v, (t v : ℂ) ^ (subtreePairSum S hS q v - 1)) *
        chartNumerator S hS Q q t * (normalizer S t : ℂ) ^ (-∑ a, q a) := by
  rw [actual_density_general_table S hS Q q t ht, chartNumerator_absorption S hS Q q t ht]
  simp only [mellinExponentMap_subtree]
  ring

theorem actual_density_total_zero (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (q : PairParameter S) (hq : ∑ a, q a = 0)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    ((actualJacobian S hS t * actualOpenPT S hS Q t : ℝ) : ℂ) * actualFiniteKN S hS q t =
      (∏ v, (t v : ℂ) ^ (subtreePairSum S hS q v - 1)) * chartNumerator S hS Q q t := by
  rw [actual_density_uncancelled_normalizer S hS Q q t ht, hq]
  simp

def kinematicLine (S : GapShape) (s : PairParameter S) : ℂ →L[ℂ] PairParameter S :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) s

theorem kinematicLine_apply (S : GapShape) (s : PairParameter S) (a : ℂ) :
    kinematicLine S s a = a • s := rfl

theorem physical_exponent_map_same_parameter (S : GapShape) (hS : 0 < S.size)
    (s : PairParameter S) :
    (mellinExponentMap S hS).comp ((normalizerAbsorption S).comp (kinematicLine S s)) =
      (mellinExponentMap S hS).comp (kinematicLine S s) := by
  rw [← ContinuousLinearMap.comp_assoc, mellinExponentMap_comp_absorption]

section Kinematics
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def momentumPairTable (S : GapShape) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (p : PointIndex S → V) : PairParameter S := fun a =>
  B (p (pairEnumeration S a).val.1) (p (pairEnumeration S a).val.2)

theorem pairTable_sum_upperTriangle (S : GapShape) (b : PointIndex S → PointIndex S → ℂ) :
    (∑ a, b (pairEnumeration S a).val.1 (pairEnumeration S a).val.2) =
      ∑ i, ∑ j, if i < j then b i j else 0 := by
  rw [(pairEnumeration S).sum_comp (fun a : PairIndex S => b a.val.1 a.val.2)]
  rw [← Fintype.sum_prod_type' (fun i j => if i < j then b i j else 0)]
  have hf := Finset.sum_subtype (p := fun ab : PointIndex S × PointIndex S => ab.1 < ab.2)
    (F := inferInstance)
    (Finset.univ.filter (fun ab : PointIndex S × PointIndex S => ab.1 < ab.2))
    (fun ab => by simp) (fun ab => b ab.1 ab.2)
  rw [Finset.sum_filter] at hf
  exact hf.symm

theorem symmetric_double_sum (S : GapShape) (b : PointIndex S → PointIndex S → ℂ)
    (hb : ∀ i j, b i j = b j i) :
    (∑ i, ∑ j, b i j) = (∑ i, b i i) + 2 * (∑ i, ∑ j, if i < j then b i j else 0) := by
  have he (i j : PointIndex S) :
      b i j = (if i = j then b i j else 0) +
        (if i < j then b i j else 0) + (if j < i then b i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · subst j; simp
    · simp [h, (ne_of_lt h).symm, not_lt_of_ge h.le]
  have hg : (∑ i, ∑ j, if j < i then b i j else 0) =
      ∑ i, ∑ j, if i < j then b i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hb j i]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [he i j]
  simp only [Finset.sum_add_distrib]
  rw [hg]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left]
  ring

theorem momentumPairTable_total_squared (S : GapShape) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hB : ∀ x y, B x y = B y x) (p : PointIndex S → V) :
    B (∑ i, p i) (∑ i, p i) = (∑ i, B (p i) (p i)) + 2 * ∑ a, momentumPairTable S B p a := by
  change B (∑ i, p i) (∑ i, p i) = (∑ i, B (p i) (p i)) +
    2 * (∑ a, B (p (pairEnumeration S a).val.1) (p (pairEnumeration S a).val.2))
  rw [pairTable_sum_upperTriangle S (fun i j => B (p i) (p j)), LinearMap.map_sum₂]
  simp_rw [map_sum]
  exact symmetric_double_sum S _ (fun i j => hB (p i) (p j))

theorem momentumPairTable_total_zero (S : GapShape) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hB : ∀ x y, B x y = B y x) (p : PointIndex S → V) (pInfinity : V)
    (hfinite : ∀ i, B (p i) (p i) = 0) (hinfty : B pInfinity pInfinity = 0)
    (hconservation : (∑ i, p i) + pInfinity = 0) :
    (∑ a, momentumPairTable S B p a) = 0 := by
  have hs : (∑ i, p i) = -pInfinity := eq_neg_of_add_eq_zero_left hconservation
  have he := momentumPairTable_total_squared S B hB p
  rw [hs] at he
  simp only [map_neg, LinearMap.neg_apply, neg_neg, hinfty, hfinite, Finset.sum_const_zero,
    zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)

theorem actual_density_massless_momenta (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ x y, B x y = B y x)
    (p : PointIndex S → V) (pInfinity : V)
    (hfinite : ∀ i, B (p i) (p i) = 0) (hinfty : B pInfinity pInfinity = 0)
    (hconservation : (∑ i, p i) + pInfinity = 0) (a : ℂ)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    ((actualJacobian S hS t * actualOpenPT S hS Q t : ℝ) : ℂ) *
      actualFiniteKN S hS (a • momentumPairTable S B p) t =
      (∏ v, (t v : ℂ) ^ (a * subtreePairSum S hS (momentumPairTable S B p) v - 1)) *
        chartNumerator S hS Q (a • momentumPairTable S B p) t := by
  have hsum := momentumPairTable_total_zero S B hB p pInfinity hfinite hinfty hconservation
  have hqa : (∑ j, (a • momentumPairTable S B p) j) = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_zero]
  rw [actual_density_total_zero S hS Q _ hqa t ht]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  rw [← mellinExponentMap_subtree, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mellinExponentMap_subtree]

end Kinematics
end
end YMEYM.PhysicalKNDensity20261005
