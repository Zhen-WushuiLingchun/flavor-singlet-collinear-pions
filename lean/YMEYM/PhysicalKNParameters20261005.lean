import YMEYM.ActualPairKobaNielsen20261005

/-! Explicit shared/negative complex-linear unit pullback. The extreme
unit absorbs the complete normalizer exponent and leaves every actual
proper-subtree Mellin exponent unchanged. No factorization hypothesis. -/

namespace YMEYM.PhysicalKNParameters20261005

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
open YMEYM.PositiveKobaNielsenControls20261005
open scoped BigOperators

def totalPairExponent (S : GapShape) : PairParameter S →L[ℂ] ℂ :=
  ∑ a, ContinuousLinearMap.proj a

def mellinExponentMap (S : GapShape) (hS : 0 < S.size) :
    PairParameter S →L[ℂ] (Fin (S.size - 1) → ℂ) :=
  ContinuousLinearMap.pi (fun v =>
    ∑ a, if v ∈ pairCoordinates S hS a then ContinuousLinearMap.proj a else 0)

def normalizerAbsorption (S : GapShape) : PairParameter S →L[ℂ] PairParameter S :=
  ContinuousLinearMap.pi (fun a => ContinuousLinearMap.proj a -
    if a = extremeCoordinate S then totalPairExponent S else 0)

theorem totalPairExponent_apply (S : GapShape) (q : PairParameter S) :
    totalPairExponent S q = ∑ a, q a := by simp [totalPairExponent]

theorem mellinExponentMap_apply (S : GapShape) (hS : 0 < S.size) (q : PairParameter S)
    (v : Fin (S.size - 1)) : mellinExponentMap S hS q v = ratioExponent S hS q v := by
  simp only [mellinExponentMap, ContinuousLinearMap.pi_apply, sum_apply,
    ratioExponent]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> rfl

theorem mellinExponentMap_subtree (S : GapShape) (hS : 0 < S.size) (q : PairParameter S)
    (v : Fin (S.size - 1)) : mellinExponentMap S hS q v = subtreePairSum S hS q v := by
  rw [mellinExponentMap_apply, ratioExponent_eq_subtreePairSum]

theorem normalizerAbsorption_apply (S : GapShape) (q : PairParameter S)
    (a : Fin (Fintype.card (PairIndex S))) :
    normalizerAbsorption S q a = q a - if a = extremeCoordinate S then ∑ b, q b else 0 := by
  by_cases ha : a = extremeCoordinate S <;>
    simp [normalizerAbsorption, ha, totalPairExponent]

theorem extreme_pairCoordinates_empty (S : GapShape) (hS : 0 < S.size) :
    pairCoordinates S hS (extremeCoordinate S) = ∅ := by
  simp only [pairCoordinates, extremeCoordinate, Equiv.apply_symm_apply,
    extreme_coordinateSet_empty S hS]

theorem mellinExponentMap_absorption (S : GapShape) (hS : 0 < S.size)
    (q : PairParameter S) :
    mellinExponentMap S hS (normalizerAbsorption S q) = mellinExponentMap S hS q := by
  funext v
  simp only [mellinExponentMap_apply, ratioExponent]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a = extremeCoordinate S
  · subst a
    simp [extreme_pairCoordinates_empty S hS]
  · simp [normalizerAbsorption_apply, ha]

theorem mellinExponentMap_comp_absorption (S : GapShape) (hS : 0 < S.size) :
    (mellinExponentMap S hS).comp (normalizerAbsorption S) = mellinExponentMap S hS := by
  ext q v
  exact congrFun (mellinExponentMap_absorption S hS q) v

theorem normalizerAbsorption_eq_self_of_total_zero (S : GapShape) (q : PairParameter S)
    (hq : ∑ a, q a = 0) : normalizerAbsorption S q = q := by
  funext a
  simp [normalizerAbsorption_apply, hq]

theorem unitLogFunctional_absorption (S : GapShape) (hS : 0 < S.size)
    (q : PairParameter S) (t : Fin (S.size - 1) → ℝ) :
    unitLogFunctional (allPairUnits S hS) t (normalizerAbsorption S q) =
      unitLogFunctional (allPairUnits S hS) t q -
        (∑ a, q a) * (Real.log (normalizer S t) : ℂ) := by
  simp only [unitLogFunctional_apply, normalizerAbsorption_apply, sub_mul,
    Finset.sum_sub_distrib]
  congr 1
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left,
    extreme_unit_eq_normalizer S hS]

theorem chartNumerator_absorption (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (q : PairParameter S) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) :
    chartNumerator S hS Q (normalizerAbsorption S q) t =
      chartNumerator S hS Q q t * (normalizer S t : ℂ) ^ (-∑ a, q a) := by
  have hD : 0 < normalizer S t := lt_of_lt_of_le zero_lt_one
    (actual_normalizer_bounds S hS t (fun i => ⟨(ht i).1.le, (ht i).2.le⟩)).1
  simp only [chartNumerator, positiveKN, unitLogFunctional_absorption]
  rw [sub_eq_add_neg, Complex.exp_add]
  rw [show -((∑ a, q a) * (Real.log (normalizer S t) : ℂ)) =
    (-∑ a, q a) * (Real.log (normalizer S t) : ℂ) by ring, positive_unit_cpow _ hD]
  ring

theorem normalizerAbsorption_idempotent (S : GapShape) :
    (normalizerAbsorption S).comp (normalizerAbsorption S) = normalizerAbsorption S := by
  ext q a
  simp only [ContinuousLinearMap.comp_apply, normalizerAbsorption_apply]
  have ht : ∑ b, (q b - if b = extremeCoordinate S then ∑ c, q c else 0) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [ht]
  simp

end
end YMEYM.PhysicalKNParameters20261005
