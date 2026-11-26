import YMEYM.ActualDensityCollar20261008
import YMEYM.CartesianGraftFaceIntegral20261007

/-! Continuity of the original chart numerator identifies its genuine zero-face
integrand with the proved actual radial density coefficient. A single nontrivial
right radial filter is used throughout; no limit/interchange input is needed. -/
namespace YMEYM.ActualDensityFace20261008
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCoordinateSplit20261007
open YMEYM.HamiltonPathDensity20261005 YMEYM.CartesianDensityControls20261005
open YMEYM.PositiveKobaNielsenControls20261005 YMEYM.ActualPairKobaNielsen20261005
open YMEYM.PhysicalKNParameters20261005 YMEYM.PhysicalKNDensity20261005
open YMEYM.ActualCollarPoints20261008 YMEYM.ActualDirectedPTCollar20261008
open YMEYM.ActualDensityCollar20261008
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.FiniteCornerFace20261005 YMEYM.CartesianGraftFaceMeasure20261007
open YMEYM.CartesianGraftFaceIntegral20261007

/-- The frozen original numerator required by the raw actual density dictionary. -/
def actualChartNumerator (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (q : PairParameter S) : (Fin (S.size - 1) → ℝ) → ℂ :=
  chartNumerator S hS Q (normalizerAbsorption S q)

/-- Fixed spatial continuity uses actual positive units; arbitrary complex tables are allowed. -/
theorem chartNumerator_continuousOn_all_parameters (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (q : PairParameter S) :
    ContinuousOn (chartNumerator S hS Q q) closedCube := by
  intro t ht
  have hz : t ∈ positiveUnitDomain (allPairUnits S hS) (ptUnitDenominators S hS Q) :=
    ⟨fun a => allPairUnits_pos S hS a t ht, fun e => ptUnitDenominators_pos S hS Q e t ht⟩
  have h := (positiveKN_contDiffAt (allPairUnits S hS) (ptNumeratorPolynomial S hS Q)
    (ptUnitDenominators S hS Q) (z := (q, t)) hz).continuousAt
  exact (h.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem actualChartNumerator_continuousOn (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (q : PairParameter S) :
    ContinuousOn (actualChartNumerator S hS Q q) closedCube :=
  chartNumerator_continuousOn_all_parameters S hS Q (normalizerAbsorption S q)

/-- Mellin powers use the original q and the numerator uses its exact absorption. -/
theorem actualChartDensity_dictionary (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (q : PairParameter S) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) :
    actualChartDensity S hS Q q t =
      powerWeight (fun i => mellinExponentMap S hS q i - 1) t * actualChartNumerator S hS Q q t :=
  actual_density_general_table S hS Q q t ht

/-- Exact original Mellin-product splitting, including the radial exponent minus one. -/
theorem radial_powerWeight_split (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (σ : Fin (S.size - 1) → ℂ)
    (tE : Fin ((prune S p).size - 1) → ℝ) (tT : Fin ((subtreeShape S p).size - 1) → ℝ) (r : ℝ) :
    powerWeight (fun i => σ i - 1) (radialParameters S p hp hne tE tT r) =
      powerWeight (fun j => externalExponent S p σ j - 1) tE *
        ((r : ℂ) ^ (σ (radialCoordinate S p hp hne) - 1) *
          powerWeight (fun j => internalExponent S p hp σ j - 1) tT) := by
  classical
  let tr := radialParameters S p hp hne tE tT r
  have he (j : Fin ((prune S p).size - 1)) : tr (externalCoordinate S p j) = tE j := by
    have h := congrFun (radialParameters_split S p hp hne tE tT r).1 j
    simpa only [externalParameters_literal] using h
  have hi (j : Fin ((subtreeShape S p).size - 1)) : tr (internalCoordinate S p hp j) = tT j := by
    have h := congrFun (radialParameters_split S p hp hne tE tT r).2.2 j
    simpa only [internalParameters_literal S p hp] using h
  have hr : tr (radialCoordinate S p hp hne) = r := (radialParameters_split S p hp hne tE tT r).2.1
  unfold powerWeight
  rw [← (coordinateEquiv S p hp hne).symm.prod_comp
    (fun i => (radialParameters S p hp hne tE tT r i : ℂ) ^ (σ i - 1))]
  change (∏ a : SplitCoordinates S p, (tr (coordinateEmbedding S p hp hne a) : ℂ) ^
    (σ (coordinateEmbedding S p hp hne a) - 1)) = _
  simp only [Fintype.prod_sum_type, coordinateEmbedding, he, hi,
    hr,
    Fintype.prod_unique, externalExponent, internalExponent]

/-- At sigma_I=0 multiplication by r cancels precisely the actual r^(-1). -/
theorem radial_actual_density_sigma_zero (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ []) (Q : HamiltonPath S) (q : PairParameter S)
    (tE : Fin ((prune S p).size - 1) → ℝ) (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0)
    (r : ℝ) (hr : 0 < r ∧ r < 1) :
    (r : ℂ) * actualChartDensity S (shape_pos_of_nodePath S p hp) Q q
      (radialParameters S p hp hne tE tT r) =
    powerWeight (fun j => externalExponent S p (mellinExponentMap S (shape_pos_of_nodePath S p hp) q) j - 1) tE *
      powerWeight (fun j => internalExponent S p hp (mellinExponentMap S (shape_pos_of_nodePath S p hp) q) j - 1) tT *
      actualChartNumerator S (shape_pos_of_nodePath S p hp) Q q (radialParameters S p hp hne tE tT r) := by
  rw [actualChartDensity_dictionary S _ Q q _ (radialParameters_openCube S p hp hne tE tT hE hT r hr),
    radial_powerWeight_split S p hp hne, hsig]
  simp only [zero_sub, Complex.cpow_neg_one]
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  field_simp

/-- The original absorbed numerator tends to its genuine zero-face value. -/
theorem actualChartNumerator_radial_tendsto (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ []) (Q : HamiltonPath S) (q : PairParameter S)
    (tE : Fin ((prune S p).size - 1) → ℝ) (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 ≤ tE j ∧ tE j ≤ 1) (hT : ∀ j, 0 ≤ tT j ∧ tT j ≤ 1) :
    Tendsto (fun r => actualChartNumerator S (shape_pos_of_nodePath S p hp) Q q
      (radialParameters S p hp hne tE tT r)) (𝓝[Set.Ioo (0 : ℝ) 1] 0)
      (𝓝 (actualChartNumerator S (shape_pos_of_nodePath S p hp) Q q
        (faceReconstruct S p hp hne (tE, tT)))) := by
  let tr := radialParameters S p hp hne tE tT
  have ht0 : tr 0 ∈ closedCube := mem_closedCube.mpr
    (radialParameters_closedCube S p hp hne tE tT hE hT 0 ⟨le_rfl, zero_le_one⟩)
  have htr : Tendsto tr (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝[closedCube] (tr 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(radialParameters_continuous S p hp hne tE tT).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedCube.mpr (radialParameters_closedCube S p hp hne tE tT hE hT r ⟨hr.1.le, hr.2.le⟩)
  exact ((actualChartNumerator_continuousOn S (shape_pos_of_nodePath S p hp) Q q) (tr 0) ht0).tendsto.comp htr

/-- The very same raw radial coefficient tends to the frozen finite-corner face integrand. -/
theorem tendsto_actual_density_to_faceProduct (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ []) (Q : HamiltonPath S) (q : PairParameter S)
    (tE : Fin ((prune S p).size - 1) → ℝ) (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0) :
    Tendsto (fun r : ℝ => (r : ℂ) * actualChartDensity S (shape_pos_of_nodePath S p hp) Q q
      (radialParameters S p hp hne tE tT r)) (𝓝[Set.Ioo (0 : ℝ) 1] 0)
      (𝓝 (faceProductIntegrand S p hp hne (actualChartNumerator S (shape_pos_of_nodePath S p hp) Q q)
        (mellinExponentMap S (shape_pos_of_nodePath S p hp) q) (tE, tT))) := by
  have h := (actualChartNumerator_radial_tendsto S p hp hne Q q tE tT
    (fun j => ⟨(hE j).1.le, (hE j).2.le⟩) (fun j => ⟨(hT j).1.le, (hT j).2.le⟩)).const_mul
    (powerWeight (fun j => externalExponent S p (mellinExponentMap S (shape_pos_of_nodePath S p hp) q) j - 1) tE *
      powerWeight (fun j => internalExponent S p hp (mellinExponentMap S (shape_pos_of_nodePath S p hp) q) j - 1) tT)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (radial_actual_density_sigma_zero S p hp hne Q q tE tT hE hT hsig r hr).symm

/-- Limit uniqueness on the reachable right radial filter proves actual face factorization. -/
theorem actualDensity_faceProduct_eq_lower (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S) (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0) :
    faceProductIntegrand S p hp hne (actualChartNumerator S (shape_pos_of_nodePath S p hp) Q q)
      (mellinExponentMap S (shape_pos_of_nodePath S p hp) q) (tE, tT) =
      lowerWordDensityProduct S p hp hne Q lo hi hlohi q tE tT := by
  let _ : NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 0) := radial_filter_neBot
  exact tendsto_nhds_unique
    (tendsto_actual_density_to_faceProduct S p hp hne Q q tE tT hE hT hsig)
    (tendsto_actual_density_sigma_zero S p hp hne Q lo hi hlohi hmem q tE tT hE hT hsig)

/-- The original FaceIndex/insertZero integrand itself has the actual density product. -/
theorem actualDensity_actualFaceIntegrand_eq_lower (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S) (u : FaceIndex (radialCoordinate S p hp hne) → ℝ)
    (hE : ∀ j, 0 < (faceParameterEquiv S p hp hne u).1 j ∧ (faceParameterEquiv S p hp hne u).1 j < 1)
    (hT : ∀ j, 0 < (faceParameterEquiv S p hp hne u).2 j ∧ (faceParameterEquiv S p hp hne u).2 j < 1)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0) :
    actualFaceIntegrand S p hp hne (actualChartNumerator S (shape_pos_of_nodePath S p hp) Q q)
      (mellinExponentMap S (shape_pos_of_nodePath S p hp) q) u =
      lowerWordDensityProduct S p hp hne Q lo hi hlohi q
        (externalParameters S p (insertZero (radialCoordinate S p hp hne) u))
        (internalParameters S p (insertZero (radialCoordinate S p hp hne) u)) := by
  rw [actualFaceIntegrand_eq_product_pullback]
  have h := actualDensity_faceProduct_eq_lower S p hp hne Q lo hi hlohi hmem q
    (faceParameterEquiv S p hp hne u).1 (faceParameterEquiv S p hp hne u).2 hE hT hsig
  simp only [Prod.eta] at h
  simpa only [faceParameterEquiv_external, faceParameterEquiv_internal] using h
end
end YMEYM.ActualDensityFace20261008