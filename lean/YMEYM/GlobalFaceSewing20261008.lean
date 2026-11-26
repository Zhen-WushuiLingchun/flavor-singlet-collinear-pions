import YMEYM.AtlasFacetDensityFace20261008
import YMEYM.LowerPairDomains20261008

/-! Sum the genuine original faces for one fixed geometric cluster. The actual
restricted and contraction-fiber pair tables, literal Hamilton paths and lower
atlas chart integrals are proved dictionaries, not sewing hypotheses. -/
namespace YMEYM.GlobalFaceSewing20261008
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianJacobian20261005
open YMEYM.CartesianGraftFamily20261007 YMEYM.PhysicalKNParameters20261005
open YMEYM.FiniteCornerFace20261005 YMEYM.ActualPeriodTransport20261007
open YMEYM.ActualPeriodAssembly20261007 YMEYM.LowerAtlasFamily20261008
open YMEYM.LowerAtlasOrders20261008 YMEYM.LowerPeriodProduct20261008
open YMEYM.AtlasFacetDensityFace20261008 YMEYM.LowerPairTables20261008
open YMEYM.LowerFacetMellin20261008 YMEYM.LowerPairDomains20261008

/-- The finite sum is over the original parent atlas/radial-coordinate facets. -/
def fixedClusterFaceSum {e h : ℕ} (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) (Q : Equiv.Perm (CommonPoint (e + h - 1))) : ℂ :=
  ∑ d : AtlasFacetFamily e h k, atlasFacetFaceIntegral d q Q

/-- Every true facet has the two lower chart factors with the actual mapped tables. -/
theorem actualFacetFaceIntegral_eq_actualLowerCharts {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (d : ActualFacetFamily e h k)
    (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : CommonParameter (e + h - 1)) (hcut : fixedSigma he hh k q = 0)
    (hremaining : actualRemainingMellinPositive k q) :
    actualFacetFaceIntegral d q Q =
      lowerChartIntegral (actualFacetAtlasEquiv he hh k d).1 (externalTableMap he hh k q)
        (fixedExternalOrder he hh k Q lo hi hlohi hmem) *
      lowerChartIntegral (actualFacetAtlasEquiv he hh k d).2 (internalTableMap he hh k q)
        (fixedInternalOrder he hh k Q lo hi hlohi hmem) := by
  apply actualFacetFaceIntegral_eq_lowerCharts he hh k d Q lo hi hlohi hmem q
    (externalTableMap he hh k q) (internalTableMap he hh k q)
    (facet_external_table he hh k d q) (facet_internal_table he hh k d q)
  · exact (fixedSigma_actual_mellin he hh k d q).symm.trans hcut
  · intro i
    exact hremaining d i.val i.property

/-- Same proved product for the original integral-atlas facet, with no table-interface inputs. -/
theorem atlasFacetFaceIntegral_eq_actualLowerCharts {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (d : AtlasFacetFamily e h k)
    (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : CommonParameter (e + h - 1)) (hcut : fixedSigma he hh k q = 0)
    (hremaining : actualRemainingMellinPositive k q) :
    atlasFacetFaceIntegral d q Q =
      lowerChartIntegral (chartFacetAtlasEquiv he hh k d).1 (externalTableMap he hh k q)
        (fixedExternalOrder he hh k Q lo hi hlohi hmem) *
      lowerChartIntegral (chartFacetAtlasEquiv he hh k d).2 (internalTableMap he hh k q)
        (fixedInternalOrder he hh k Q lo hi hlohi hmem) := by
  rw [← chartFacetToActual_faceIntegral he hh k d q Q]
  exact actualFacetFaceIntegral_eq_actualLowerCharts he hh k (chartFacetToActual he hh k d)
    Q lo hi hlohi hmem q hcut hremaining

/-- Fixed-cluster sewing of all original actual faces to two original chamber periods.
Smallness is retained only for the accepted chamber-period assembly theorem. -/
theorem fixed_cluster_actual_face_sum {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : CommonParameter (e + h - 1)) (hcut : fixedSigma he hh k q = 0)
    (hremaining : actualRemainingMellinPositive k q)
    (hsmallE : smallParameters (externalTableMap he hh k q))
    (hsmallT : smallParameters (internalTableMap he hh k q)) :
    fixedClusterFaceSum (e := e) (h := h) k q Q =
      actualPeriod (externalTableMap he hh k q) (fixedExternalOrder he hh k Q lo hi hlohi hmem) *
      actualPeriod (internalTableMap he hh k q) (fixedInternalOrder he hh k Q lo hi hlohi hmem) := by
  have hc := (actualRemainingMellin_iff_lower_cones he hh k q hcut).mp hremaining
  unfold fixedClusterFaceSum
  rw [← sum_actualFacetFaceIntegral_eq_chartFacet he hh k q Q]
  rw [lower_actualPeriod_product_eq_actualFacet_sum he hh k (externalTableMap he hh k q)
    (internalTableMap he hh k q) _ _ hc.1 hc.2 hsmallE hsmallT]
  apply Finset.sum_congr rfl
  intro d _
  exact actualFacetFaceIntegral_eq_actualLowerCharts he hh k d Q lo hi hlohi hmem q hcut hremaining

/-- Equivalent lower-cone formulation on the same exact cut, with no parent full cone. -/
theorem fixed_cluster_actual_face_sum_of_lower_cones {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : CommonParameter (e + h - 1)) (hcut : fixedSigma he hh k q = 0)
    (hqE : externalTableMap he hh k q ∈ convergenceCone (e - 1))
    (hqT : internalTableMap he hh k q ∈ convergenceCone (h - 1))
    (hsmallE : smallParameters (externalTableMap he hh k q))
    (hsmallT : smallParameters (internalTableMap he hh k q)) :
    fixedClusterFaceSum (e := e) (h := h) k q Q =
      actualPeriod (externalTableMap he hh k q) (fixedExternalOrder he hh k Q lo hi hlohi hmem) *
      actualPeriod (internalTableMap he hh k q) (fixedInternalOrder he hh k Q lo hi hlohi hmem) :=
  fixed_cluster_actual_face_sum he hh k Q lo hi hlohi hmem q hcut
    ((actualRemainingMellin_iff_lower_cones he hh k q hcut).mpr ⟨hqE, hqT⟩) hsmallE hsmallT

/-- Exact normalized face-coefficient powers. This is not the meromorphic residue
change of variable from the radial Mellin sigma to a physical channel invariant. -/
theorem normalized_fixed_cluster_actual_face_sum {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (s : CommonParameter (e + h - 1)) (a : ℂ) (hcut : fixedSigma he hh k s = 0)
    (hremaining : actualRemainingMellinPositive k (a • s))
    (hsmallE : smallParameters (externalTableMap he hh k (a • s)))
    (hsmallT : smallParameters (internalTableMap he hh k (a • s))) :
    a ^ (e + h - 2) * fixedClusterFaceSum (e := e) (h := h) k (a • s) Q =
      (a ^ (e - 1) * actualPeriod (a • externalTableMap he hh k s)
        (fixedExternalOrder he hh k Q lo hi hlohi hmem)) *
      (a ^ (h - 1) * actualPeriod (a • internalTableMap he hh k s)
        (fixedInternalOrder he hh k Q lo hi hlohi hmem)) := by
  have hcut' : fixedSigma he hh k (a • s) = 0 := by rw [fixedSigma_smul, hcut, mul_zero]
  rw [fixed_cluster_actual_face_sum he hh k Q lo hi hlohi hmem (a • s) hcut' hremaining hsmallE hsmallT,
    externalTableMap_smul, internalTableMap_smul]
  have hd : e + h - 2 = (e - 1) + (h - 1) := by omega
  rw [hd, pow_add]
  ring

/-- A nontrivial common positive alpha interval proves the same normalized sewing
from precisely the fixed-face remaining-channel domain; no upper full cone. -/
theorem normalized_fixed_cluster_face_sum_positive_ray {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (s : CommonParameter (e + h - 1)) (hcut : fixedSigma he hh k s = 0)
    (hremaining : actualRemainingMellinPositive k s) :
    ∃ ε > 0, ∀ a : ℝ, 0 < a → a < ε →
      (a : ℂ) ^ (e + h - 2) * fixedClusterFaceSum (e := e) (h := h) k ((a : ℂ) • s) Q =
        ((a : ℂ) ^ (e - 1) * actualPeriod ((a : ℂ) • externalTableMap he hh k s)
          (fixedExternalOrder he hh k Q lo hi hlohi hmem)) *
        ((a : ℂ) ^ (h - 1) * actualPeriod ((a : ℂ) • internalTableMap he hh k s)
          (fixedInternalOrder he hh k Q lo hi hlohi hmem)) := by
  obtain ⟨ε, hε, hs⟩ := exists_small_lower_ray he hh k s
  refine ⟨ε, hε, fun a ha hae => ?_⟩
  have hdomains := lower_cones_positive_ray he hh k s hcut
    ((remainingPositive_actual he hh k s).mpr hremaining) a ha
  have hrem := (remainingPositive_actual he hh k ((a : ℂ) • s)).mp hdomains.2.1
  exact normalized_fixed_cluster_actual_face_sum he hh k Q lo hi hlohi hmem s (a : ℂ) hcut hrem
    (hs a ha hae).2.1 (hs a ha hae).2.2

end
end YMEYM.GlobalFaceSewing20261008