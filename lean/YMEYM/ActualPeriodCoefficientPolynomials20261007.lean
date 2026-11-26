import YMEYM.ActualPeriodAssembly20261007
import YMEYM.PositiveKNPolynomialCoefficients20261005

/-! Actual common-pair coordinates and homogeneous polynomial blocks for the
original ordered finite-point chamber period. Every chart pullback includes
the actual normalizer absorption; no coefficient limit is a hypothesis. -/
noncomputable section
namespace YMEYM.ActualPeriodCoefficientPolynomials20261007
set_option autoImplicit false
set_option maxHeartbeats 4000000
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.CartesianPartition20261005 YMEYM.CartesianDensityControls20261005
open YMEYM.ActualPairKobaNielsen20261005 YMEYM.PhysicalKNParameters20261005
open YMEYM.FiniteCornerParameters20261005 YMEYM.PositiveKobaNielsenControls20261005
open YMEYM.CornerPolynomialBlocks20261005 YMEYM.CornerDirectionalCoefficients20261005
open YMEYM.PositiveKNPolynomialCoefficients20261005

abbrev CommonCoordinate (m : ℕ) := Fin (Fintype.card (CommonPair m))
abbrev CommonCoordinateSpace (m : ℕ) := ParameterSpace (Fintype.card (CommonPair m))

def commonEnumeration (m : ℕ) : CommonCoordinate m ≃ CommonPair m :=
  (Fintype.equivFin (CommonPair m)).symm

def commonCoordinates (m : ℕ) : CommonParameter m →L[ℂ] CommonCoordinateSpace m :=
  ContinuousLinearMap.pi (fun a => ContinuousLinearMap.proj (commonEnumeration m a))

def commonFromCoordinates (m : ℕ) : CommonCoordinateSpace m →L[ℂ] CommonParameter m :=
  ContinuousLinearMap.pi (fun ab => ContinuousLinearMap.proj ((commonEnumeration m).symm ab))

theorem commonCoordinates_apply {m : ℕ} (s : CommonParameter m) (a : CommonCoordinate m) :
    commonCoordinates m s a = s (commonEnumeration m a) := rfl

theorem commonFromCoordinates_apply {m : ℕ} (s : CommonCoordinateSpace m) (ab : CommonPair m) :
    commonFromCoordinates m s ab = s ((commonEnumeration m).symm ab) := rfl

theorem commonFromCoordinates_coordinates {m : ℕ} (s : CommonParameter m) :
    commonFromCoordinates m (commonCoordinates m s) = s := by
  ext ab
  simp only [commonFromCoordinates_apply, commonCoordinates_apply, Equiv.apply_symm_apply]

theorem commonCoordinates_fromCoordinates {m : ℕ} (s : CommonCoordinateSpace m) :
    commonCoordinates m (commonFromCoordinates m s) = s := by
  ext a
  simp only [commonCoordinates_apply, commonFromCoordinates_apply, Equiv.symm_apply_apply]

def atlasParameterPullback {m : ℕ} (S : AtlasShape m) :
    CommonCoordinateSpace m →L[ℂ] PairParameter S.val :=
  (chartParameterMap S).comp (commonFromCoordinates m)

theorem atlasParameterPullback_coordinates {m : ℕ} (S : AtlasShape m) (s : CommonParameter m) :
    atlasParameterPullback S (commonCoordinates m s) = chartParameterMap S s := by
  simp only [atlasParameterPullback, ContinuousLinearMap.comp_apply, commonFromCoordinates_coordinates]

def atlasExponent {m : ℕ} (S : AtlasShape m) := mellinExponentMap S.val (atlasShape_positive S)

theorem atlasExponent_parameterMap {m : ℕ} (S : AtlasShape m) (s : CommonParameter m) :
    atlasExponent S (chartParameterMap S s) =
      mellinExponentMap S.val (atlasShape_positive S) (tableTransport (atlasDimension S) s) :=
  mellinExponentMap_absorption S.val (atlasShape_positive S) _

def atlasNumerator {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) :=
  chartNumerator S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q)

def atlasAxisDerivative {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) :=
  actualAxisParameterDerivative (allPairUnits S.val (atlasShape_positive S))
    (ptNumeratorPolynomial S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))
    (ptUnitDenominators S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))

def atlasP0 {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) :
    MvPolynomial (CommonCoordinate m) ℂ :=
  linearPullback (atlasParameterPullback S) (block0 (atlasNumerator S Q))

def atlasP1 {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) :
    MvPolynomial (CommonCoordinate m) ℂ :=
  linearPullback (atlasParameterPullback S) (block1 (atlasExponent S) (atlasNumerator S Q) 0)

def atlasP2 {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) :
    MvPolynomial (CommonCoordinate m) ℂ :=
  linearPullback (atlasParameterPullback S)
    (block2 (atlasExponent S) (atlasNumerator S Q) (atlasAxisDerivative S Q) 0)

def atlasD {m : ℕ} (S : AtlasShape m) : MvPolynomial (CommonCoordinate m) ℂ :=
  linearPullback (atlasParameterPullback S) (exponentDenominator (atlasExponent S))

theorem atlasP0_homogeneous {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) :
    (atlasP0 S Q).IsHomogeneous 0 :=
  linearPullback_homogeneous _ _ _ (block0_homogeneous _)

theorem atlasP1_homogeneous {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) :
    (atlasP1 S Q).IsHomogeneous 1 :=
  linearPullback_homogeneous _ _ _ (block1_homogeneous _ _ _)

theorem atlasP2_homogeneous {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) :
    (atlasP2 S Q).IsHomogeneous 2 :=
  linearPullback_homogeneous _ _ _ (block2_homogeneous _ _ _ _)

theorem atlasD_homogeneous {m : ℕ} (S : AtlasShape m) : (atlasD S).IsHomogeneous m := by
  have h := linearPullback_homogeneous (atlasParameterPullback S) _ _
    (exponentDenominator_homogeneous (atlasExponent S))
  simpa only [atlasD, Fintype.card_fin, atlasDimension S] using h

theorem atlasD_eval {m : ℕ} (S : AtlasShape m) (s : CommonParameter m) :
    eval (commonCoordinates m s) (atlasD S) = ∏ v, commonChannelSum S s v := by
  simp only [atlasD, eval_linearPullback, atlasParameterPullback_coordinates,
    eval_exponentDenominator, atlasExponent_parameterMap, commonChannelSum_eq_mellin]

theorem atlasD_eval_ne_zero {m : ℕ} (S : AtlasShape m) (s : CommonParameter m)
    (hs : s ∈ convergenceCone m) : eval (commonCoordinates m s) (atlasD S) ≠ 0 := by
  rw [atlasD_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro v _ hz
  have h := hs S v
  rw [hz, Complex.zero_re] at h
  exact lt_irrefl 0 h

def chartC0 {m : ℕ} (S : AtlasShape m) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) : ℂ :=
  eval (commonCoordinates m s) (atlasP0 S Q) / eval (commonCoordinates m s) (atlasD S)

def chartC1 {m : ℕ} (S : AtlasShape m) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) : ℂ :=
  eval (commonCoordinates m s) (atlasP1 S Q) / eval (commonCoordinates m s) (atlasD S)

def chartC2 {m : ℕ} (S : AtlasShape m) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) : ℂ :=
  eval (commonCoordinates m s) (atlasP2 S Q) / eval (commonCoordinates m s) (atlasD S)

theorem chartC0_eval {m : ℕ} (S : AtlasShape m) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) :
    chartC0 S s Q = eval (chartParameterMap S s) (block0 (atlasNumerator S Q)) /
      eval (chartParameterMap S s) (exponentDenominator (atlasExponent S)) := by
  simp only [chartC0, atlasP0, atlasD, eval_linearPullback, atlasParameterPullback_coordinates]

theorem chartC1_eval {m : ℕ} (S : AtlasShape m) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) :
    chartC1 S s Q = eval (chartParameterMap S s) (block1 (atlasExponent S) (atlasNumerator S Q) 0) /
      eval (chartParameterMap S s) (exponentDenominator (atlasExponent S)) := by
  simp only [chartC1, atlasP1, atlasD, eval_linearPullback, atlasParameterPullback_coordinates]

theorem chartC2_eval {m : ℕ} (S : AtlasShape m) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) :
    chartC2 S s Q = eval (chartParameterMap S s)
      (block2 (atlasExponent S) (atlasNumerator S Q) (atlasAxisDerivative S Q) 0) /
      eval (chartParameterMap S s) (exponentDenominator (atlasExponent S)) := by
  simp only [chartC2, atlasP2, atlasD, eval_linearPullback, atlasParameterPullback_coordinates]

def actualC0 {m : ℕ} (s : CommonParameter m) (Q : Equiv.Perm (CommonPoint m)) : ℂ :=
  ∑ S : AtlasShape m, chartC0 S s Q

def actualC1 {m : ℕ} (s : CommonParameter m) (Q : Equiv.Perm (CommonPoint m)) : ℂ :=
  ∑ S : AtlasShape m, chartC1 S s Q

def actualC2 {m : ℕ} (s : CommonParameter m) (Q : Equiv.Perm (CommonPoint m)) : ℂ :=
  ∑ S : AtlasShape m, chartC2 S s Q

theorem chartCoefficients_scaling {m : ℕ} (S : AtlasShape m) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (a : ℂ) (ha : a ≠ 0) :
    chartC0 S (a • s) Q = a ^ ((0 : ℤ) - m) * chartC0 S s Q ∧
    chartC1 S (a • s) Q = a ^ ((1 : ℤ) - m) * chartC1 S s Q ∧
    chartC2 S (a • s) Q = a ^ ((2 : ℤ) - m) * chartC2 S s Q := by
  simp only [chartC0_eval, chartC1_eval, chartC2_eval, map_smul]
  simpa only [Fintype.card_fin, atlasDimension S, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using
    rationalBlocks_scaling_degree (atlasExponent S) (atlasNumerator S Q)
      (atlasAxisDerivative S Q) 0 0 a ha (chartParameterMap S s)

theorem actualCoefficients_scaling {m : ℕ} (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (a : ℂ) (ha : a ≠ 0) :
    actualC0 (a • s) Q = a ^ ((0 : ℤ) - m) * actualC0 s Q ∧
    actualC1 (a • s) Q = a ^ ((1 : ℤ) - m) * actualC1 s Q ∧
    actualC2 (a • s) Q = a ^ ((2 : ℤ) - m) * actualC2 s Q := by
  constructor
  · simp only [actualC0, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun S _ => (chartCoefficients_scaling S s Q a ha).1)
  constructor
  · simp only [actualC1, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun S _ => (chartCoefficients_scaling S s Q a ha).2.1)
  · simp only [actualC2, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun S _ => (chartCoefficients_scaling S s Q a ha).2.2)

end YMEYM.ActualPeriodCoefficientPolynomials20261007
end
