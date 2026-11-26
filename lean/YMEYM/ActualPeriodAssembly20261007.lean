import YMEYM.ActualPeriodTransport20261007

/-! A nonempty explicit common-array convergence cone and integrability of
its literal chamber density. The chamber period is assembled only after
integrability is derived from finite positive Mellin powers. -/
noncomputable section
namespace YMEYM.ActualPeriodAssembly20261007
open MeasureTheory Set Filter
open scoped BigOperators Topology
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 (coordinatePath coordinatePath_mem)
open YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPartition20261005
open YMEYM.CartesianMeasure20261005
open YMEYM.CartesianPairUnits20261005
open YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.HamiltonPathDensity20261005
open YMEYM.CartesianDensityControls20261005
open YMEYM.ActualPairKobaNielsen20261005
open YMEYM.PhysicalKNParameters20261005
open YMEYM.FiniteCornerDifference20261005
open YMEYM.FiniteCornerParameters20261005
open YMEYM.FiniteCornerMellin20261005
open YMEYM.CubeMeasureBridge20261005
open YMEYM.ActualPeriodTransport20261007
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.maxSteps 20000

abbrev channelPath {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size - 1)) :=
  coordinatePath S.val v

def commonChannelPoints {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size - 1)) :
    Finset (CommonPoint m) :=
  (subtreePointSet S.val (atlasShape_positive S) (channelPath S v)
    ((nonrootPaths_mem_iff S.val _).mp (coordinatePath_mem S.val v)).1).image
      (pointEquiv (atlasDimension S))

theorem commonChannelPoints_mem_equiv {m : ℕ} (S : AtlasShape m)
    (v : Fin (S.val.size - 1)) (a : PointIndex S.val) :
    pointEquiv (atlasDimension S) a ∈ commonChannelPoints S v ↔
      a ∈ subtreePointSet S.val (atlasShape_positive S) (channelPath S v)
        ((nonrootPaths_mem_iff S.val _).mp (coordinatePath_mem S.val v)).1 := by
  simp [commonChannelPoints]

theorem commonChannelPoints_mem_iff {m : ℕ} (S : AtlasShape m)
    (v : Fin (S.val.size - 1)) (a : CommonPoint m) :
    a ∈ commonChannelPoints S v ↔
      subtreeStart S.val (channelPath S v) ≤ a.val ∧
      a.val ≤ subtreeStart S.val (channelPath S v) + subtreeGapCount S.val (channelPath S v) := by
  rw [← Equiv.apply_symm_apply (pointEquiv (atlasDimension S)) a,
    commonChannelPoints_mem_equiv, mem_subtreePointSet]
  rfl

theorem commonChannelPoints_card {m : ℕ} (S : AtlasShape m)
    (v : Fin (S.val.size - 1)) :
    (commonChannelPoints S v).card = subtreeGapCount S.val (channelPath S v) + 1 := by
  rw [commonChannelPoints, Finset.card_image_of_injective _ (pointEquiv _).injective,
    subtreePointSet_card]
  rfl

theorem commonChannelPoints_at_least_two {m : ℕ} (S : AtlasShape m)
    (v : Fin (S.val.size - 1)) : 2 ≤ (commonChannelPoints S v).card := by
  rw [commonChannelPoints_card]
  have hp := ((nonrootPaths_mem_iff S.val _).mp (coordinatePath_mem S.val v)).1
  have hg := subtreeGapCount_pos S.val (channelPath S v) hp
  omega

def commonChannelSum {m : ℕ} (S : AtlasShape m) (q : CommonParameter m)
    (v : Fin (S.val.size - 1)) : ℂ :=
  ∑ ab : CommonPair m,
    if ab.val.1 ∈ commonChannelPoints S v ∧ ab.val.2 ∈ commonChannelPoints S v then q ab else 0

theorem commonChannelSum_eq_subtree {m : ℕ} (S : AtlasShape m) (q : CommonParameter m)
    (v : Fin (S.val.size - 1)) :
    commonChannelSum S q v = subtreePairSum S.val (atlasShape_positive S)
      (tableTransport (atlasDimension S) q) v := by
  unfold commonChannelSum subtreePairSum
  rw [← (pairEquiv (atlasDimension S)).sum_comp,
    ← (pairEnumeration S.val).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  simp only [pairEquiv_fst, pairEquiv_snd, commonChannelPoints_mem_equiv,
    tableTransport_apply, channelPath]

theorem commonChannelSum_eq_mellin {m : ℕ} (S : AtlasShape m) (q : CommonParameter m)
    (v : Fin (S.val.size - 1)) :
    commonChannelSum S q v = mellinExponentMap S.val (atlasShape_positive S)
      (tableTransport (atlasDimension S) q) v := by
  rw [commonChannelSum_eq_subtree, mellinExponentMap_subtree]

def convergenceCone (m : ℕ) : Set (CommonParameter m) :=
  {q | ∀ S : AtlasShape m, ∀ v, 0 < (commonChannelSum S q v).re}

def onesParameter (m : ℕ) : CommonParameter m := fun _ => 1

theorem onesParameter_in_convergenceCone (m : ℕ) : onesParameter m ∈ convergenceCone m := by
  intro S v
  have hp := ((nonrootPaths_mem_iff S.val _).mp (coordinatePath_mem S.val v)).1
  have hg := subtreeGapCount_pos S.val (channelPath S v) hp
  have hend := subtreeStart_end_le S.val (channelPath S v) hp
  let a : PointIndex S.val := ⟨subtreeStart S.val (channelPath S v), by
    have hs := atlasShape_positive S; omega⟩
  let b : PointIndex S.val :=
    ⟨subtreeStart S.val (channelPath S v) + subtreeGapCount S.val (channelPath S v), by
      have hs := atlasShape_positive S; omega⟩
  have hab : a < b := by change subtreeStart _ _ < subtreeStart _ _ + subtreeGapCount _ _; omega
  let ab : CommonPair m := ⟨(pointEquiv (atlasDimension S) a, pointEquiv (atlasDimension S) b), hab⟩
  have ha : ab.val.1 ∈ commonChannelPoints S v := by
    rw [commonChannelPoints_mem_equiv, mem_subtreePointSet]; dsimp [a]; omega
  have hb : ab.val.2 ∈ commonChannelPoints S v := by
    rw [commonChannelPoints_mem_equiv, mem_subtreePointSet]; dsimp [b]; omega
  change 0 < (commonChannelSum S (onesParameter m) v).re
  simp only [commonChannelSum, Complex.re_sum]
  apply Finset.sum_pos'
  · intro i _
    split_ifs <;> simp [onesParameter]
  · exact ⟨ab, Finset.mem_univ _, by simp [ha, hb, onesParameter]⟩

theorem convergenceCone_nonempty (m : ℕ) : (convergenceCone m).Nonempty :=
  ⟨onesParameter m, onesParameter_in_convergenceCone m⟩

def smallParameters {m : ℕ} (q : CommonParameter m) : Prop :=
  ∀ S : AtlasShape m, normalizerAbsorption S.val (tableTransport (atlasDimension S) q) ∈
    Metric.ball (0 : PairParameter S.val) (1 / 2)

theorem chartNumerator_spatial_continuous {m : ℕ} (S : AtlasShape m)
    (Q : Equiv.Perm (CommonPoint m)) (q : CommonParameter m)
    (hq : smallParameters q) :
    ContinuousOn (chartNumerator S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q)
      (normalizerAbsorption S.val (tableTransport (atlasDimension S) q))) closedCube := by
  obtain ⟨C, K, hC, _⟩ := chartNumerator_controls S.val (atlasShape_positive S)
    (orderTransport (atlasDimension S) Q)
  exact (hC.2 _ (hq S)).2.1

theorem cone_mellin_positive {m : ℕ} (q : CommonParameter m)
    (hq : q ∈ convergenceCone m) (S : AtlasShape m) :
    ∀ v, 0 < (mellinExponentMap S.val (atlasShape_positive S)
      (tableTransport (atlasDimension S) q) v).re := by
  intro v
  rw [← commonChannelSum_eq_mellin]
  exact hq S v

theorem atlas_density_ae {m : ℕ} (S : AtlasShape m) (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) :
    (fun t => atlasJacobian S t • originalIntegrand q Q (atlasInterior S t)) =ᵐ[cubeMeasure]
      (fun t => powerWeight (fun v => mellinExponentMap S.val (atlasShape_positive S)
        (tableTransport (atlasDimension S) q) v - 1) (parameterTransport (atlasDimension S) t) *
        chartNumerator S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q)
          (normalizerAbsorption S.val (tableTransport (atlasDimension S) q))
          (parameterTransport (atlasDimension S) t)) := by
  rw [cubeMeasure_eq_atlas_volume]
  filter_upwards [ae_restrict_mem (YMEYM.CartesianMeasure20261005.openCube_isOpen m).measurableSet]
    with t ht
  simpa only [Complex.real_smul] using atlas_density S q Q t ht

theorem originalIntegrand_integrable {m : ℕ} (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (hq : q ∈ convergenceCone m)
    (hsmall : smallParameters q) :
    IntegrableOn (originalIntegrand q Q) (orderedInteriorDomain m) := by
  rw [chamber_integrable_cubeMeasure_iff]
  intro S
  apply (integrable_congr (atlas_density_ae S q Q)).mpr
  exact (integrable_parameterTransport_iff (atlasDimension S)
    (fun t => powerWeight (fun v => mellinExponentMap S.val (atlasShape_positive S)
        (tableTransport (atlasDimension S) q) v - 1) t *
      chartNumerator S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q)
        (normalizerAbsorption S.val (tableTransport (atlasDimension S) q)) t)).mpr
    (finiteCornerIntegrand_integrable (chartNumerator_spatial_continuous S Q q hsmall)
      (cone_mellin_positive q hq S))

theorem actualPeriod_eq_atlas_sum {m : ℕ} (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (hq : q ∈ convergenceCone m)
    (hsmall : smallParameters q) :
    actualPeriod q Q = ∑ S : AtlasShape m,
      finiteCornerIntegral
        (chartNumerator S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q)
          (normalizerAbsorption S.val (tableTransport (atlasDimension S) q)))
        (mellinExponentMap S.val (atlasShape_positive S) (tableTransport (atlasDimension S) q)) := by
  rw [actualPeriod, chamber_integral_cubeMeasure m _ (originalIntegrand_integrable q Q hq hsmall)]
  apply Finset.sum_congr rfl
  intro S _
  rw [integral_congr_ae (atlas_density_ae S q Q)]
  exact integral_parameterTransport (atlasDimension S)
    (fun t => powerWeight (fun v => mellinExponentMap S.val (atlasShape_positive S)
        (tableTransport (atlasDimension S) q) v - 1) t *
      chartNumerator S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q)
        (normalizerAbsorption S.val (tableTransport (atlasDimension S) q)) t)

theorem exists_small_positive_ray {m : ℕ} (s : CommonParameter m) :
    ∃ ε > 0, ∀ α : ℝ, 0 < α → α < ε → smallParameters ((α : ℂ) • s) := by
  have hnear : ∀ᶠ α : ℝ in 𝓝 0, smallParameters ((α : ℂ) • s) := by
    apply Filter.eventually_all.mpr
    intro S
    have hc : ContinuousAt (fun α : ℝ =>
        normalizerAbsorption S.val (tableTransport (atlasDimension S) ((α : ℂ) • s))) 0 :=
      ((normalizerAbsorption S.val).continuous.comp
        ((tableTransport (atlasDimension S)).continuous.comp
          (Complex.continuous_ofReal.smul continuous_const))).continuousAt
    have hb : Metric.ball (0 : PairParameter S.val) (1 / 2) ∈
        𝓝 (normalizerAbsorption S.val (tableTransport (atlasDimension S) ((0 : ℂ) • s))) := by
      simpa only [zero_smul, map_zero] using
        Metric.ball_mem_nhds (0 : PairParameter S.val) (show (0 : ℝ) < 1 / 2 by norm_num)
    exact hc.preimage_mem_nhds hb
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨ε, hε, fun α hα hαε => he ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_of_pos hα] using hαε

theorem convergenceCone_positive_ray {m : ℕ} (s : CommonParameter m)
    (hs : s ∈ convergenceCone m) (α : ℝ) (hα : 0 < α) :
    ((α : ℂ) • s) ∈ convergenceCone m := by
  intro S v
  rw [commonChannelSum_eq_mellin, map_smul, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos hα (cone_mellin_positive s hs S v)

theorem actualPeriod_positive_ray_assembly {m : ℕ} (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (hs : s ∈ convergenceCone m) :
    ∃ ε > 0, ∀ α : ℝ, 0 < α → α < ε →
      IntegrableOn (originalIntegrand ((α : ℂ) • s) Q) (orderedInteriorDomain m) ∧
      actualPeriod ((α : ℂ) • s) Q = ∑ S : AtlasShape m,
        finiteCornerIntegral
          (chartNumerator S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q)
            (normalizerAbsorption S.val (tableTransport (atlasDimension S) ((α : ℂ) • s))))
          (mellinExponentMap S.val (atlasShape_positive S)
            (tableTransport (atlasDimension S) ((α : ℂ) • s))) := by
  obtain ⟨ε, hε, he⟩ := exists_small_positive_ray s
  refine ⟨ε, hε, fun α hα hαε => ?_⟩
  have hc := convergenceCone_positive_ray s hs α hα
  have hsmall := he α hα hαε
  exact ⟨originalIntegrand_integrable _ Q hc hsmall, actualPeriod_eq_atlas_sum _ Q hc hsmall⟩

end YMEYM.ActualPeriodAssembly20261007
end
