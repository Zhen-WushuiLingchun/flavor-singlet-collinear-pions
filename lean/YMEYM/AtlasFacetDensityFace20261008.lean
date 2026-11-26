import YMEYM.LowerDensityAtlasBridge20261008

/-! The original parent named face integral in literal path and integral-atlas
indices. Its lower chart product is proved from single-chart actual density
sewing, with only genuine table equalities supplied by the parameter dictionary. -/
namespace YMEYM.AtlasFacetDensityFace20261008
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open MeasureTheory
open scoped BigOperators
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianJacobian20261005
open YMEYM.CartesianPartition20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianGraftFamily20261007
open YMEYM.HamiltonPathDensity20261005 YMEYM.PhysicalKNParameters20261005
open YMEYM.FiniteCornerFace20261005 YMEYM.CornerTransverseResidue20261005
open YMEYM.ActualKNPairTables20261008 YMEYM.ActualDensityFace20261008
open YMEYM.ActualDirectedPTCollar20261008
open YMEYM.ActualDensityFaceIntegral20261008 YMEYM.ActualPeriodTransport20261007
open YMEYM.LowerAtlasFamily20261008 YMEYM.LowerAtlasOrders20261008
open YMEYM.LowerPeriodProduct20261008 YMEYM.LowerDensityAtlasBridge20261008

/-- The frozen original faceIntegral, indexed by a literal actual tree/path facet. -/
def actualFacetFaceIntegral {e h : ℕ} {k : Fin (e + 1)} (d : ActualFacetFamily e h k)
    (q : CommonParameter (e + h - 1)) (Q : Equiv.Perm (CommonPoint (e + h - 1))) : ℂ :=
  faceIntegral (mellinExponentMap d.val.1 (shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1))
    (actualChartNumerator d.val.1 (shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1) (facetParentPath d Q))
    (radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1)
    (tableTransport (facetParentDimension d) q)

/-- The same original named faceIntegral at the actual integral-atlas radial coordinate. -/
def atlasFacetFaceIntegral {e h : ℕ} {k : Fin (e + 1)} (d : AtlasFacetFamily e h k)
    (q : CommonParameter (e + h - 1)) (Q : Equiv.Perm (CommonPoint (e + h - 1))) : ℂ :=
  faceIntegral (mellinExponentMap d.val.1.val (atlasShape_positive d.val.1))
    (actualChartNumerator d.val.1.val (atlasShape_positive d.val.1) (orderTransport (atlasDimension d.val.1) Q))
    d.val.2 (tableTransport (atlasDimension d.val.1) q)

/-- This is an equality of the original faces, rather than a replacement by lower periods. -/
theorem chartFacetToActual_faceIntegral {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (d : AtlasFacetFamily e h k)
    (q : CommonParameter (e + h - 1)) (Q : Equiv.Perm (CommonPoint (e + h - 1))) :
    actualFacetFaceIntegral (chartFacetToActual he hh k d) q Q = atlasFacetFaceIntegral d q Q := by
  unfold actualFacetFaceIntegral atlasFacetFaceIntegral
  change faceIntegral (mellinExponentMap d.val.1.val _) (actualChartNumerator d.val.1.val _ _)
    (radialCoordinate d.val.1.val (coordinatePath d.val.1.val d.val.2) _ _) _ = _
  rw [radialCoordinate_chart_coordinate]
  rfl

/-- The original actual facet face has the two actual lower atlas chart factors.
The table inputs are literal restriction/fiber-sum transport equalities, never
an integral factorization or period sewing assumption. -/
theorem actualFacetFaceIntegral_eq_lowerCharts {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (d : ActualFacetFamily e h k)
    (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : CommonParameter (e + h - 1))
    (qE : CommonParameter (e - 1)) (qT : CommonParameter (h - 1))
    (hqe : tableTransport (facetExternalDimension d) qE =
      externalPairParameter d.val.1 d.val.2 d.property.2.1 d.property.2.2.1
        (tableTransport (facetParentDimension d) q))
    (hqt : tableTransport (facetInternalDimension d) qT =
      internalPairParameter d.val.1 d.val.2 d.property.2.1 (tableTransport (facetParentDimension d) q))
    (hsig : mellinExponentMap d.val.1 (shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1)
      (tableTransport (facetParentDimension d) q)
      (radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1) = 0)
    (hσ : ∀ i : FaceIndex (radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1),
      0 < (mellinExponentMap d.val.1 (shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1)
        (tableTransport (facetParentDimension d) q) i).re) :
    actualFacetFaceIntegral d q Q =
      lowerChartIntegral (actualFacetAtlasEquiv he hh k d).1 qE
        (fixedExternalOrder he hh k Q lo hi hlohi hmem) *
      lowerChartIntegral (actualFacetAtlasEquiv he hh k d).2 qT
        (fixedInternalOrder he hh k Q lo hi hlohi hmem) := by
  unfold actualFacetFaceIntegral
  rw [actual_named_faceIntegral_sewing d.val.1 d.val.2 d.property.2.1 d.property.2.2.1
    (facetParentPath d Q) (facetPosition d lo) (facetPosition d hi) (facetPosition_le d lo hi hlohi)
    (facet_interval_mem he hh k d Q lo hi hmem) (tableTransport (facetParentDimension d) q) hsig hσ]
  rw [facet_external_integral_eq_lowerChart he hh k d Q lo hi hlohi hmem q qE hqe,
    facet_internal_integral_eq_lowerChart he hh k d Q lo hi hlohi hmem q qT hqt]

/-- Sum the actual original faces using the genuine chart/path facet equivalence. -/
theorem sum_actualFacetFaceIntegral_eq_chartFacet {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (q : CommonParameter (e + h - 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) :
    (∑ d : ActualFacetFamily e h k, actualFacetFaceIntegral d q Q) =
      ∑ d : AtlasFacetFamily e h k, atlasFacetFaceIntegral d q Q := by
  rw [← (chartFacetEquiv he hh k).sum_comp (fun d => actualFacetFaceIntegral d q Q)]
  apply Finset.sum_congr rfl
  intro d _
  exact chartFacetToActual_faceIntegral he hh k d q Q

end
end YMEYM.AtlasFacetDensityFace20261008