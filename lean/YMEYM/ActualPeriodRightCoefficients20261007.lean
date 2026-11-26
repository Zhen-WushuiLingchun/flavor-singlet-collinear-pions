import YMEYM.ActualPeriodCoefficientPolynomials20261007

/-! Genuine three right-real coefficient limits of the original chamber
integral. The eventual identity is obtained from the proved positive-ray
assembly theorem, then the actual positive-KN coefficient limits are summed. -/
noncomputable section
namespace YMEYM.ActualPeriodRightCoefficients20261007
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Filter MvPolynomial
open scoped BigOperators Topology
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.CartesianPartition20261005 YMEYM.CartesianDensityControls20261005
open YMEYM.PhysicalKNParameters20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.PositiveKobaNielsenControls20261005
open YMEYM.CornerDirectionalCoefficients20261005
open YMEYM.PositiveKNPolynomialCoefficients20261005
open YMEYM.WorldsheetPeanoIdentities20261005


def normalizedChart {m : ℕ} (S : AtlasShape m) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (a : ℝ) : ℂ :=
  (a : ℂ) ^ m * finiteCornerIntegral
    (atlasNumerator S Q (chartParameterMap S ((a : ℂ) • s)))
    (atlasExponent S (chartParameterMap S ((a : ℂ) • s)))

theorem normalizedChart_hasRightCoefficients2 {m : ℕ} (S : AtlasShape m)
    (s : CommonParameter m) (Q : Equiv.Perm (CommonPoint m)) (hs : s ∈ convergenceCone m) :
    HasRightCoefficients2 (normalizedChart S s Q) (chartC0 S s Q) (chartC1 S s Q) (chartC2 S s Q) := by
  have hpos : ∀ v, 0 < (((atlasExponent S).comp (atlasParameterPullback S))
      (commonCoordinates m s) v).re := by
    intro v
    simp only [ContinuousLinearMap.comp_apply, atlasParameterPullback_coordinates,
      atlasExponent_parameterMap]
    exact cone_mellin_positive s hs S v
  have hc : HasRightCoefficients2
      (fun a : ℝ => (a : ℂ) ^ (S.val.size - 1) * finiteCornerIntegral
        (atlasNumerator S Q (atlasParameterPullback S ((a : ℂ) • commonCoordinates m s)))
        (atlasExponent S (atlasParameterPullback S ((a : ℂ) • commonCoordinates m s))))
      (chartC0 S s Q) (chartC1 S s Q) (chartC2 S s Q) := by
    dsimp only [chartC0, chartC1, chartC2, atlasP0, atlasP1, atlasP2, atlasD,
      atlasNumerator, chartNumerator, atlasExponent, atlasAxisDerivative]
    exact positiveKN_normalizedIntegral_pullback_coefficients (atlasExponent S)
        (allPairUnits S.val (atlasShape_positive S))
        (ptNumeratorPolynomial S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))
        (ptUnitDenominators S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))
        (allPairUnits_pos S.val (atlasShape_positive S))
        (ptUnitDenominators_pos S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q))
        (allPairUnits_zero_space S.val (atlasShape_positive S))
        (atlasParameterPullback S) (commonCoordinates m s) hpos
  apply rightCoefficients_congr hc
  apply Eventually.of_forall
  intro a
  have hp : (a : ℂ) ^ (S.val.size - 1) = (a : ℂ) ^ m :=
    congrArg (fun n => (a : ℂ) ^ n) (atlasDimension S)
  have hline : atlasParameterPullback S ((a : ℂ) • commonCoordinates m s) =
      chartParameterMap S ((a : ℂ) • s) := by
    simp only [map_smul, atlasParameterPullback_coordinates]
  simp only [normalizedChart, hp, hline]

theorem coefficients_finset_sum {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (f : ι → ℝ → ℂ) (c0 c1 c2 : ι → ℂ)
    (hf : ∀ i ∈ A, HasRightCoefficients2 (f i) (c0 i) (c1 i) (c2 i)) :
    HasRightCoefficients2 (fun a => ∑ i ∈ A, f i a)
      (∑ i ∈ A, c0 i) (∑ i ∈ A, c1 i) (∑ i ∈ A, c2 i) := by
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using coefficients_const_zero
  | @insert i A hi ih =>
      have ht := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hc := coefficients_add (f i) (fun a => ∑ j ∈ A, f j a)
        (c0 i) (c1 i) (c2 i) (∑ j ∈ A, c0 j) (∑ j ∈ A, c1 j) (∑ j ∈ A, c2 j)
        (hf i (Finset.mem_insert_self i A)) ht
      simpa only [Finset.sum_insert hi] using hc

theorem normalizedActualPeriod_eventually_eq_sum {m : ℕ} (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (hs : s ∈ convergenceCone m) :
    (fun a : ℝ => (a : ℂ) ^ m * actualPeriod ((a : ℂ) • s) Q) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun a => ∑ S : AtlasShape m, normalizedChart S s Q a) := by
  obtain ⟨ε, hε, he⟩ := actualPeriod_positive_ray_assembly s Q hs
  have hnear : ∀ᶠ a : ℝ in 𝓝[>] 0, a < ε :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hε)
  filter_upwards [hnear, self_mem_nhdsWithin] with a ha hapos
  rw [(he a hapos ha).2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [normalizedChart, atlasExponent_parameterMap]
  rfl

theorem actualPeriod_hasRightCoefficients2 {m : ℕ} (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (hs : s ∈ convergenceCone m) :
    HasRightCoefficients2 (fun a : ℝ => (a : ℂ) ^ m * actualPeriod ((a : ℂ) • s) Q)
      (actualC0 s Q) (actualC1 s Q) (actualC2 s Q) := by
  have hc := coefficients_finset_sum (Finset.univ : Finset (AtlasShape m))
    (fun S => normalizedChart S s Q) (fun S => chartC0 S s Q)
    (fun S => chartC1 S s Q) (fun S => chartC2 S s Q)
    (fun S _ => normalizedChart_hasRightCoefficients2 S s Q hs)
  exact rightCoefficients_congr hc (normalizedActualPeriod_eventually_eq_sum s Q hs).symm

theorem actualPeriod_three_right_limits {m : ℕ} (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (hs : s ∈ convergenceCone m) :
    Tendsto (fun a : ℝ => (a : ℂ) ^ m * actualPeriod ((a : ℂ) • s) Q)
      (𝓝[>] (0 : ℝ)) (𝓝 (actualC0 s Q)) ∧
    Tendsto (fun a : ℝ => ((a : ℂ) ^ m * actualPeriod ((a : ℂ) • s) Q - actualC0 s Q) / (a : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (actualC1 s Q)) ∧
    Tendsto (fun a : ℝ => ((a : ℂ) ^ m * actualPeriod ((a : ℂ) • s) Q -
      actualC0 s Q - (a : ℂ) * actualC1 s Q) / (a : ℂ) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (actualC2 s Q)) :=
  actualPeriod_hasRightCoefficients2 s Q hs

end YMEYM.ActualPeriodRightCoefficients20261007
end
