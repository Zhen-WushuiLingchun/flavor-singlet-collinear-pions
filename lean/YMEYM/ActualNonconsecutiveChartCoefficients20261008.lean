import YMEYM.ActualPeriodCommonDenominator20261008
import YMEYM.ChartFaceSupport20261005
import YMEYM.FaceCoefficientBridge20261008

/-! Literal nonconsecutivity in the original Hamilton word forces actual KN
face zero. The exact face coefficient theorem then reads the actual absorbed
chart blocks on the whole complex cut, before the linear divisor criterion.
No remaining-exponent positivity or transverse limit is used. -/
noncomputable section
namespace YMEYM.ActualNonconsecutiveChartCoefficients20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianPartition20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005
open YMEYM.HamiltonPathDensity20261005 YMEYM.CartesianDensityControls20261005
open YMEYM.HamiltonIntervalCriterion20261005 YMEYM.SubtreeFaceSupport20261005
open YMEYM.ChartFaceSupport20261005
open YMEYM.PositiveKobaNielsenControls20261005 YMEYM.FiniteCornerParameters20261005
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerPoles20261005
open YMEYM.FiniteCornerFace20261005 YMEYM.FaceCoefficientBridge20261008
open YMEYM.WorldsheetPeanoIdentities20261005

/-- Positions of the literal original labels in Q form one inclusive interval. -/
def clusterConsecutive {m : ℕ} (Q : Equiv.Perm (CommonPoint m))
    (I : ProperCluster m) : Prop := occupiesInterval Q (clusterPoints I)

theorem occupiesInterval_pointTransport (S : GapShape) {m : ℕ}
    (h : S.size - 1 = m) (Q : Equiv.Perm (CommonPoint m)) (V : Finset (PointIndex S)) :
    occupiesInterval (fun j => orderTransport h Q j) V ↔
      occupiesInterval Q (V.image (pointEquiv h)) := by
  cases h
  simp [orderTransport, pointEquiv, finCongr_refl]

theorem subtreeConsecutive_common_iff {m : ℕ} (S : AtlasShape m)
    (Q : Equiv.Perm (CommonPoint m)) (v : Fin (S.val.size - 1)) :
    subtreeConsecutive S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q) v ↔
      clusterConsecutive Q (atlasCluster S v) := by
  rw [clusterConsecutive, atlasCluster_points]
  exact occupiesInterval_pointTransport S.val (atlasDimension S) Q _

/-- The actual PT polynomial supplies global face zero, not an input hypothesis. -/
theorem chartNumerator_global_face_zero (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hn : ¬ subtreeConsecutive S hS Q v)
    (q : ParameterSpace (Fintype.card (PairIndex S)))
    (t : Fin (S.size - 1) → ℝ) (htv : t v = 0) : chartNumerator S hS Q q t = 0 := by
  simp only [chartNumerator, positiveKN, fixedUnitPrefactor,
    ptNumeratorPolynomial_zero_of_not_consecutive S hS Q v hn t htv, zero_div, zero_mul]

theorem chart_faceNumerator_zero (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hn : ¬ subtreeConsecutive S hS Q v)
    (q : ParameterSpace (Fintype.card (PairIndex S))) :
    faceNumerator v (chartNumerator S hS Q q) = 0 := by
  funext t
  exact chartNumerator_global_face_zero S hS Q v hn q (insertZero v t) (by simp [insertZero])

theorem finiteCornerRenormalized_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → ℂ) : finiteCornerRenormalized (0 : (ι → ℝ) → ℂ) σ = 0 := by
  simp [finiteCornerRenormalized, subsetMellinIntegral, delta]

/-- The actual absorbed pullback, including its common array coordinates. -/
theorem atlas_cut_parameter {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size - 1))
    (s : CommonParameter m) (hs : eval s (clusterSigma (atlasCluster S v)) = 0) :
    atlasExponent S (atlasParameterPullback S (commonCoordinates m s)) v = 0 := by
  rw [atlasParameterPullback_coordinates, atlasExponent_parameterMap,
    ← commonChannelSum_eq_mellin, ← atlasCluster_sigma_eval]
  exact hs

/-- All three actual chart block values vanish on the full complex channel hyperplane. -/
theorem atlas_blocks_zero_on_nonconsecutive_cut {m : ℕ} (S : AtlasShape m)
    (Q : Equiv.Perm (CommonPoint m)) (v : Fin (S.val.size - 1))
    (hn : ¬ clusterConsecutive Q (atlasCluster S v))
    (s : CommonParameter m) (hs : eval s (clusterSigma (atlasCluster S v)) = 0) :
    eval (commonCoordinates m s) (atlasP0 S Q) = 0 ∧
      eval (commonCoordinates m s) (atlasP1 S Q) = 0 ∧
      eval (commonCoordinates m s) (atlasP2 S Q) = 0 := by
  have hnc : ¬ subtreeConsecutive S.val (atlasShape_positive S)
      (orderTransport (atlasDimension S) Q) v :=
    fun hc => hn ((subtreeConsecutive_common_iff S Q v).mp hc)
  have hc := positiveKN_exact_face_coefficients (atlasExponent S)
    (allPairUnits S.val (atlasShape_positive S))
    (ptNumeratorPolynomial S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))
    (ptUnitDenominators S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))
    (allPairUnits_pos S.val (atlasShape_positive S))
    (ptUnitDenominators_pos S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))
    (allPairUnits_zero_space S.val (atlasShape_positive S))
    (atlasParameterPullback S) (commonCoordinates m s) v (atlas_cut_parameter S v s hs)
  apply coefficients_zero_of_positive_identity _ _ _ _ hc
  intro a _
  rw [show faceNumerator v (positiveKN (allPairUnits S.val (atlasShape_positive S))
    (ptNumeratorPolynomial S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))
    (ptUnitDenominators S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))
    (atlasParameterPullback S ((a : ℂ) • commonCoordinates m s))) = 0 from
      chart_faceNumerator_zero S.val (atlasShape_positive S)
        (orderTransport (atlasDimension S) Q) v hnc _]
  exact finiteCornerRenormalized_zero _

/-- Renaming retains exactly the original independent pair-table coordinates. -/
theorem pair_blocks_zero_on_nonconsecutive_cut {m : ℕ} (S : AtlasShape m)
    (Q : Equiv.Perm (CommonPoint m)) (v : Fin (S.val.size - 1))
    (hn : ¬ clusterConsecutive Q (atlasCluster S v))
    (s : CommonParameter m) (hs : eval s (clusterSigma (atlasCluster S v)) = 0) :
    eval s (pairP0 S Q) = 0 ∧ eval s (pairP1 S Q) = 0 ∧ eval s (pairP2 S Q) = 0 := by
  simp only [pairP0, pairP1, pairP2, pairRename_eval]
  exact atlas_blocks_zero_on_nonconsecutive_cut S Q v hn s hs

/-- Literal divisibility; no residue-vanishing or coefficient-vanishing input. -/
theorem nonconsecutive_chart_channels_divide_blocks {m : ℕ} (S : AtlasShape m)
    (Q : Equiv.Perm (CommonPoint m)) (v : Fin (S.val.size - 1))
    (hn : ¬ clusterConsecutive Q (atlasCluster S v)) :
    clusterSigma (atlasCluster S v) ∣ pairP0 S Q ∧
      clusterSigma (atlasCluster S v) ∣ pairP1 S Q ∧
      clusterSigma (atlasCluster S v) ∣ pairP2 S Q := by
  have hc : clusterIndicator (atlasCluster S v) (atlasCluster S v).val ≠ 0 := by
    rw [clusterIndicator_anchor]
    exact one_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · exact YMEYM.LinearDivisorCriterion255.linForm_dvd_of_vanish _ _ hc _
      (fun s hs => (pair_blocks_zero_on_nonconsecutive_cut S Q v hn s hs).1)
  · exact YMEYM.LinearDivisorCriterion255.linForm_dvd_of_vanish _ _ hc _
      (fun s hs => (pair_blocks_zero_on_nonconsecutive_cut S Q v hn s hs).2.1)
  · exact YMEYM.LinearDivisorCriterion255.linForm_dvd_of_vanish _ _ hc _
      (fun s hs => (pair_blocks_zero_on_nonconsecutive_cut S Q v hn s hs).2.2)

end YMEYM.ActualNonconsecutiveChartCoefficients20261008
