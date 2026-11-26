import YMEYM.ActualChannelFaceAlgebra20261008
import YMEYM.ActualNonconsecutiveChartCoefficients20261008
import YMEYM.CornerTransverseResidue20261005

/-! Coefficients of the original named chart faceIntegral at exact sigma_v=0.
The actual positive-KN polynomial jet and remaining exponent product determine
all three coefficients; no transverse limit or sewing identity is an input. -/
noncomputable section
namespace YMEYM.ActualChartFaceCoefficients20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial Filter
open scoped BigOperators Topology
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008 YMEYM.ActualPeriodPoleRemoval20261008
open YMEYM.ActualNonconsecutiveChartCoefficients20261008
open YMEYM.CartesianPartition20261005 YMEYM.CartesianPairUnits20261005
open YMEYM.HamiltonPathDensity20261005 YMEYM.CartesianDensityControls20261005
open YMEYM.FiniteCornerMellin20261005 YMEYM.FiniteCornerFace20261005
open YMEYM.FaceCoefficientBridge20261008 YMEYM.CornerTransverseResidue20261005
open YMEYM.WorldsheetPeanoIdentities20261005
open YMEYM.ActualChannelFaceAlgebra20261008

/-- The existing named faceIntegral of the actual absorbed chart numerator. -/
def atlasNamedFaceIntegral {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m))
    (v : Fin (S.val.size-1)) (s : CommonParameter m) : ℂ :=
  faceIntegral (atlasExponent S) (atlasNumerator S Q) v (chartParameterMap S s)

theorem faceIndex_fin_card {n : ℕ} (v : Fin n) : Fintype.card (FaceIndex v) = n-1 := by
  calc
    Fintype.card (FaceIndex v) = (Finset.univ.erase v).card :=
      Fintype.card_of_subtype (Finset.univ.erase v) (by simp)
    _ = n-1 := by simp

theorem atlasFaceIndex_card {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size-1)) :
    Fintype.card (FaceIndex v) = m-1 := by
  rw [faceIndex_fin_card, atlasDimension]

theorem atlas_face_coefficients {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m))
    (v : Fin (S.val.size-1)) (s : CommonParameter m)
    (hcut : eval s (clusterSigma (atlasCluster S v)) = 0)
    (hpositive : ∀ i : FaceIndex v, 0 < (commonChannelSum S s i).re) :
    HasRightCoefficients2
      (fun a : ℝ => (a : ℂ) ^ (m-1) * atlasNamedFaceIntegral S Q v ((a : ℂ) • s))
      (eval s (pairP0 S Q) / ∏ i : FaceIndex v, commonChannelSum S s i)
      (eval s (pairP1 S Q) / ∏ i : FaceIndex v, commonChannelSum S s i)
      (eval s (pairP2 S Q) / ∏ i : FaceIndex v, commonChannelSum S s i) := by
  have hp : ∀ i : FaceIndex v, 0 < (atlasExponent S
      (atlasParameterPullback S (commonCoordinates m s)) i).re := by
    simpa only [atlasParameterPullback_coordinates, atlasExponent_parameterMap,
      ← commonChannelSum_eq_mellin] using hpositive
  have hc := positiveKN_normalized_face_coefficients (atlasExponent S)
    (allPairUnits S.val (atlasShape_positive S))
    (ptNumeratorPolynomial S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))
    (ptUnitDenominators S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))
    (allPairUnits_pos S.val (atlasShape_positive S))
    (ptUnitDenominators_pos S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))
    (allPairUnits_zero_space S.val (atlasShape_positive S))
    (atlasParameterPullback S) (commonCoordinates m s) v (atlas_cut_parameter S v s hcut) hp
  change HasRightCoefficients2
    (fun a : ℝ => (a : ℂ) ^ Fintype.card (FaceIndex v) *
      faceIntegral (atlasExponent S) (atlasNumerator S Q) v
        (atlasParameterPullback S ((a : ℂ) • commonCoordinates m s)))
    (eval (commonCoordinates m s) (atlasP0 S Q) /
      ∏ i : FaceIndex v, atlasExponent S (atlasParameterPullback S (commonCoordinates m s)) i)
    (eval (commonCoordinates m s) (atlasP1 S Q) /
      ∏ i : FaceIndex v, atlasExponent S (atlasParameterPullback S (commonCoordinates m s)) i)
    (eval (commonCoordinates m s) (atlasP2 S Q) /
      ∏ i : FaceIndex v, atlasExponent S (atlasParameterPullback S (commonCoordinates m s)) i) at hc
  simpa only [atlasNamedFaceIntegral, atlasFaceIndex_card, map_smul,
    atlasParameterPullback_coordinates, atlasExponent_parameterMap,
    ← commonChannelSum_eq_mellin, pairP0, pairP1, pairP2, pairRename_eval] using hc

/-- Finite sum law retains c1 and follows directly from the accepted Peano limits. -/
theorem coefficients_finset_sum {ι : Type*} [DecidableEq ι] (L : Finset ι)
    (f : ι → ℝ → ℂ) (c0 c1 c2 : ι → ℂ)
    (hc : ∀ i ∈ L, HasRightCoefficients2 (f i) (c0 i) (c1 i) (c2 i)) :
    HasRightCoefficients2 (fun a => ∑ i ∈ L, f i a)
      (∑ i ∈ L, c0 i) (∑ i ∈ L, c1 i) (∑ i ∈ L, c2 i) := by
  induction L using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using coefficients_const_zero
  | @insert i L hi ih =>
    have ht := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    have hh := coefficients_add (f i) (fun a => ∑ j ∈ L, f j a)
      (c0 i) (c1 i) (c2 i) (∑ j ∈ L,c0 j) (∑ j ∈ L,c1 j) (∑ j ∈ L,c2 j)
      (hc i (Finset.mem_insert_self i L)) ht
    simpa only [Finset.sum_insert hi] using hh

end YMEYM.ActualChartFaceCoefficients20261008
end