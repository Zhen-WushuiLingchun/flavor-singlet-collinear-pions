import YMEYM.ActualDensityFaceIntegral20261008
import YMEYM.LowerPeriodProduct20261008

/-! Genuine lower word densities are identified with the original actual chart
integrals. All finite endpoint casts, sorted finite pair tables and the actual
Pi cube measure are retained. No period or sewing identity is an input. -/
namespace YMEYM.LowerDensityAtlasBridge20261008
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open MeasureTheory
open scoped BigOperators
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPartition20261005 YMEYM.CartesianPairUnits20261005
open YMEYM.CartesianMeasure20261005 YMEYM.CartesianGraftFamily20261007
open YMEYM.CartesianSubtreeIncidence20261005 YMEYM.CartesianGraft20261005
open YMEYM.HamiltonPathDensity20261005 YMEYM.CartesianDensityControls20261005
open YMEYM.ActualPairKobaNielsen20261005 YMEYM.PhysicalKNParameters20261005
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.ActualKNPairTables20261008 YMEYM.ActualDensityCollar20261008
open YMEYM.ActualDensityFace20261008 YMEYM.ActualDensityFaceIntegral20261008
open YMEYM.LowerHamiltonPaths20261008 YMEYM.LowerAtlasFamily20261008
open YMEYM.LowerAtlasOrders20261008 YMEYM.LowerPeriodProduct20261008
open YMEYM.ActualPeriodTransport20261007

/-- The cardinality cast transports the literal Pi measure on Ioc(0,1). -/
theorem parameterTransport_measurePreserving {a b : ℕ} (h : a = b) :
    MeasurePreserving (parameterTransport h) (cubeMeasure : Measure (Fin b → ℝ))
      (cubeMeasure : Measure (Fin a → ℝ)) := by
  cases h
  exact MeasurePreserving.id _

/-- This map is a measurable equivalence, including dimension zero. -/
def parameterTransportMeasurableEquiv {a b : ℕ} (h : a = b) :
    (Fin b → ℝ) ≃ᵐ (Fin a → ℝ) := by
  cases h
  exact MeasurableEquiv.refl _

theorem parameterTransportMeasurableEquiv_apply {a b : ℕ} (h : a = b)
    (t : Fin b → ℝ) : parameterTransportMeasurableEquiv h t = parameterTransport h t := by
  cases h
  rfl

/-- Genuine actual density equals its original Mellin integrand almost everywhere. -/
theorem actualChartDensity_ae_mellin (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (q : PairParameter S) :
    (fun t => actualChartDensity S hS Q q t) =ᵐ[cubeMeasure]
      (fun t => powerWeight (fun v => mellinExponentMap S hS q v - 1) t *
        actualChartNumerator S hS Q q t) :=
  ae_strictCube.mono (fun t ht => actualChartDensity_dictionary S hS Q q t ht)

/-- Totalized integral equality from the actual density dictionary; convergence
is supplied separately by the already proved single-chart face theorem. -/
theorem actualChartDensity_integral_eq_mellin (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (q : PairParameter S) :
    (∫ t, actualChartDensity S hS Q q t ∂cubeMeasure) =
      finiteCornerIntegral (actualChartNumerator S hS Q q) (mellinExponentMap S hS q) :=
  integral_congr_ae (actualChartDensity_ae_mellin S hS Q q)

/-- The literal internal PT word is the original lower Hamilton-path density. -/
theorem internalWordDensity_actualChartDensity (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (Q : HamiltonPath S)
    (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S) (t : Fin ((subtreeShape S p).size - 1) → ℝ) :
    internalWordDensity S p hp Q lo hi hlohi q t =
      actualChartDensity (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
        (internalHamiltonPath p hp Q lo hi hlohi hmem) (internalPairParameter S p hp q) t := by
  unfold internalWordDensity actualChartDensity
  rw [internal_word_openPT_actual p hp Q lo hi hlohi hmem, Complex.ofReal_mul]

/-- The literal contracted PT word retains the node and the exact directed order. -/
theorem externalWordDensity_actualChartDensity (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ []) (Q : HamiltonPath S)
    (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S) (t : Fin ((prune S p).size - 1) → ℝ) :
    externalWordDensity S p hp hne Q lo hi q t =
      actualChartDensity (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
        (externalHamiltonPath p hp hne Q lo hi hlohi hmem) (externalPairParameter S p hp hne q) t := by
  unfold externalWordDensity actualChartDensity
  rw [external_word_openPT_actual p hp hne Q lo hi hlohi hmem, Complex.ofReal_mul]

/-- The chart is the original atlas chart, with its genuine transported pair table. -/
theorem actualChartDensity_integral_eq_lowerChartIntegral {m : ℕ} (S : AtlasShape m)
    (q : CommonParameter m) (Q : Equiv.Perm (CommonPoint m)) :
    (∫ t, actualChartDensity S.val (atlasShape_positive S)
      (orderTransport (atlasDimension S) Q) (tableTransport (atlasDimension S) q) t ∂cubeMeasure) =
      lowerChartIntegral S q Q :=
  actualChartDensity_integral_eq_mellin _ _ _ _

/-- Same original integral read with the common lower Fin coordinates. -/
theorem actualChartDensity_integral_cast_eq_lowerChartIntegral {m : ℕ} (S : AtlasShape m)
    (q : CommonParameter m) (Q : Equiv.Perm (CommonPoint m)) :
    (∫ t : Fin m → ℝ, actualChartDensity S.val (atlasShape_positive S)
      (orderTransport (atlasDimension S) Q) (tableTransport (atlasDimension S) q)
      (parameterTransport (atlasDimension S) t) ∂cubeMeasure) = lowerChartIntegral S q Q := by
  rw [integral_parameterTransport]
  exact actualChartDensity_integral_eq_lowerChartIntegral S q Q

/-- The original chamber-chart density has the same literal actual J, PT and KN. -/
theorem atlas_original_density_eq_actual {m : ℕ} (S : AtlasShape m)
    (q : CommonParameter m) (Q : Equiv.Perm (CommonPoint m))
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    (atlasJacobian S t : ℂ) * originalIntegrand q Q (atlasInterior S t) =
      actualChartDensity S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q)
        (tableTransport (atlasDimension S) q) (parameterTransport (atlasDimension S) t) := by
  rw [originalIntegrand, atlasKN_eq_actual S q t ht, atlasPT_eq_actual S Q t ht,
    atlasJacobian_eq_actual S t ht, actualChartDensity, Complex.ofReal_mul]
  ring

/-- Actual facet internal density in the original lower atlas coordinates.
The only table hypothesis is a literal pair-table equality, to be discharged
by the separately frozen restriction dictionary. -/
theorem facet_internal_density_eq_atlas {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (d : ActualFacetFamily e h k)
    (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : CommonParameter (e + h - 1)) (qT : CommonParameter (h - 1))
    (hqt : tableTransport (facetInternalDimension d) qT =
      internalPairParameter d.val.1 d.val.2 d.property.2.1 (tableTransport (facetParentDimension d) q))
    (tT : Fin (h - 1) → ℝ) (htT : ∀ i, 0 < tT i ∧ tT i < 1) :
    internalWordDensity d.val.1 d.val.2 d.property.2.1 (facetParentPath d Q)
      (facetPosition d lo) (facetPosition d hi) (facetPosition_le d lo hi hlohi)
      (tableTransport (facetParentDimension d) q)
      (parameterTransport (atlasDimension (actualFacetAtlasEquiv he hh k d).2) tT) =
    (atlasJacobian (actualFacetAtlasEquiv he hh k d).2 tT : ℂ) *
      originalIntegrand qT (fixedInternalOrder he hh k Q lo hi hlohi hmem)
        (atlasInterior (actualFacetAtlasEquiv he hh k d).2 tT) := by
  rw [atlas_original_density_eq_actual _ _ _ _ htT]
  rw [internalWordDensity_actualChartDensity _ _ _ _ _ _ _ (facet_interval_mem he hh k d Q lo hi hmem)]
  change actualChartDensity _ _ (facetInternalPath he hh k d Q lo hi hlohi hmem) _ _ = _
  rw [facetInternalPath_eq_transport he hh k d Q lo hi hlohi hmem, ← hqt]
  rfl

/-- The actual exterior factor uses the original lower atlas, with the fiber-sum table. -/
theorem facet_external_density_eq_atlas {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (d : ActualFacetFamily e h k)
    (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : CommonParameter (e + h - 1)) (qE : CommonParameter (e - 1))
    (hqe : tableTransport (facetExternalDimension d) qE =
      externalPairParameter d.val.1 d.val.2 d.property.2.1 d.property.2.2.1
        (tableTransport (facetParentDimension d) q))
    (tE : Fin (e - 1) → ℝ) (htE : ∀ i, 0 < tE i ∧ tE i < 1) :
    externalWordDensity d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 (facetParentPath d Q)
      (facetPosition d lo) (facetPosition d hi) (tableTransport (facetParentDimension d) q)
      (parameterTransport (atlasDimension (actualFacetAtlasEquiv he hh k d).1) tE) =
    (atlasJacobian (actualFacetAtlasEquiv he hh k d).1 tE : ℂ) *
      originalIntegrand qE (fixedExternalOrder he hh k Q lo hi hlohi hmem)
        (atlasInterior (actualFacetAtlasEquiv he hh k d).1 tE) := by
  rw [atlas_original_density_eq_actual _ _ _ _ htE]
  rw [externalWordDensity_actualChartDensity _ _ _ _ _ _ _ _ (facet_interval_mem he hh k d Q lo hi hmem)]
  change actualChartDensity _ _ (facetExternalPath he hh k d Q lo hi hlohi hmem) _ _ = _
  rw [facetExternalPath_eq_transport he hh k d Q lo hi hlohi hmem, ← hqe]
  rfl

/-- Internal word integral equals the previously defined genuine lower chart integral. -/
theorem facet_internal_integral_eq_lowerChart {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (d : ActualFacetFamily e h k)
    (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : CommonParameter (e + h - 1)) (qT : CommonParameter (h - 1))
    (hqt : tableTransport (facetInternalDimension d) qT =
      internalPairParameter d.val.1 d.val.2 d.property.2.1 (tableTransport (facetParentDimension d) q)) :
    (∫ tT, internalWordDensity d.val.1 d.val.2 d.property.2.1 (facetParentPath d Q)
      (facetPosition d lo) (facetPosition d hi) (facetPosition_le d lo hi hlohi)
      (tableTransport (facetParentDimension d) q) tT ∂cubeMeasure) =
    lowerChartIntegral (actualFacetAtlasEquiv he hh k d).2 qT
      (fixedInternalOrder he hh k Q lo hi hlohi hmem) := by
  have hw : (fun tT => internalWordDensity d.val.1 d.val.2 d.property.2.1 (facetParentPath d Q)
      (facetPosition d lo) (facetPosition d hi) (facetPosition_le d lo hi hlohi)
      (tableTransport (facetParentDimension d) q) tT) =
    (fun tT => actualChartDensity (subtreeShape d.val.1 d.val.2)
      (subtree_pos_of_nodePath d.val.1 d.val.2 d.property.2.1)
      (facetInternalPath he hh k d Q lo hi hlohi hmem)
      (internalPairParameter d.val.1 d.val.2 d.property.2.1 (tableTransport (facetParentDimension d) q)) tT) := by
    funext tT
    exact internalWordDensity_actualChartDensity _ _ _ _ _ _ _ (facet_interval_mem he hh k d Q lo hi hmem) _ _
  rw [hw, facetInternalPath_eq_transport he hh k d Q lo hi hlohi hmem, ← hqt]
  exact actualChartDensity_integral_eq_lowerChartIntegral (actualFacetAtlasEquiv he hh k d).2 qT
    (fixedInternalOrder he hh k Q lo hi hlohi hmem)

/-- Exterior word integral has the same true Pi measure and the genuine lower table. -/
theorem facet_external_integral_eq_lowerChart {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (d : ActualFacetFamily e h k)
    (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : CommonParameter (e + h - 1)) (qE : CommonParameter (e - 1))
    (hqe : tableTransport (facetExternalDimension d) qE =
      externalPairParameter d.val.1 d.val.2 d.property.2.1 d.property.2.2.1
        (tableTransport (facetParentDimension d) q)) :
    (∫ tE, externalWordDensity d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 (facetParentPath d Q)
      (facetPosition d lo) (facetPosition d hi) (tableTransport (facetParentDimension d) q) tE ∂cubeMeasure) =
    lowerChartIntegral (actualFacetAtlasEquiv he hh k d).1 qE
      (fixedExternalOrder he hh k Q lo hi hlohi hmem) := by
  have hw : (fun tE => externalWordDensity d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 (facetParentPath d Q)
      (facetPosition d lo) (facetPosition d hi) (tableTransport (facetParentDimension d) q) tE) =
    (fun tE => actualChartDensity (prune d.val.1 d.val.2)
      (prune_pos_of_nonroot d.val.1 d.val.2 (shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1) d.property.2.2.1)
      (facetExternalPath he hh k d Q lo hi hlohi hmem)
      (externalPairParameter d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 (tableTransport (facetParentDimension d) q)) tE) := by
    funext tE
    exact externalWordDensity_actualChartDensity _ _ _ _ _ _ _ _ (facet_interval_mem he hh k d Q lo hi hmem) _ _
  rw [hw, facetExternalPath_eq_transport he hh k d Q lo hi hlohi hmem, ← hqe]
  exact actualChartDensity_integral_eq_lowerChartIntegral (actualFacetAtlasEquiv he hh k d).1 qE
    (fixedExternalOrder he hh k Q lo hi hlohi hmem)

end
end YMEYM.LowerDensityAtlasBridge20261008