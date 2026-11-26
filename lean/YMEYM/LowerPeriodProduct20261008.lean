import YMEYM.LowerAtlasOrders20261008
import YMEYM.ActualPeriodAssembly20261007

/-! Reindex products of actual lower period chart integrals by the genuine
fixed-cluster face atlas. This theorem identifies the separated lower sums;
it does not identify an upper face integral with their summands. -/
namespace YMEYM.LowerPeriodProduct20261008
set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianJacobian20261005
open YMEYM.CartesianPartition20261005 YMEYM.HamiltonPathDensity20261005
open YMEYM.CartesianDensityControls20261005 YMEYM.PhysicalKNParameters20261005
open YMEYM.PhysicalKNDensity20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.CartesianGraftFamily20261007 YMEYM.LowerAtlasFamily20261008
open YMEYM.LowerAtlasOrders20261008
open scoped BigOperators

/-- The actual, already assembled chart integral for a fixed lower finite-point table. -/
def lowerChartIntegral {m : ℕ} (S : AtlasShape m) (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) : ℂ :=
  finiteCornerIntegral
    (chartNumerator S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q)
      (normalizerAbsorption S.val (tableTransport (atlasDimension S) q)))
    (mellinExponentMap S.val (atlasShape_positive S) (tableTransport (atlasDimension S) q))

theorem actualPeriod_eq_lowerChart_sum {m : ℕ} (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (hq : q ∈ convergenceCone m) (hsmall : smallParameters q) :
    actualPeriod q Q = ∑ S : AtlasShape m, lowerChartIntegral S q Q :=
  actualPeriod_eq_atlas_sum q Q hq hsmall

/-- Exact finite-index assembly of two genuine lower periods on their proved convergence cones. -/
theorem lower_actualPeriod_product_eq_actualFacet_sum {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (qE : CommonParameter (e - 1)) (qT : CommonParameter (h - 1))
    (QE : Equiv.Perm (CommonPoint (e - 1))) (QT : Equiv.Perm (CommonPoint (h - 1)))
    (hqE : qE ∈ convergenceCone (e - 1)) (hqT : qT ∈ convergenceCone (h - 1))
    (hsE : smallParameters qE) (hsT : smallParameters qT) :
    actualPeriod qE QE * actualPeriod qT QT =
      ∑ d : ActualFacetFamily e h k,
        lowerChartIntegral (actualFacetAtlasEquiv he hh k d).1 qE QE *
        lowerChartIntegral (actualFacetAtlasEquiv he hh k d).2 qT QT := by
  rw [sum_actualFacetAtlas_product he hh k (fun E => lowerChartIntegral E qE QE)
    (fun T => lowerChartIntegral T qT QT)]
  rw [actualPeriod_eq_lowerChart_sum qE QE hqE hsE, actualPeriod_eq_lowerChart_sum qT QT hqT hsT]

theorem lower_actualPeriod_product_eq_chartFacet_sum {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (qE : CommonParameter (e - 1)) (qT : CommonParameter (h - 1))
    (QE : Equiv.Perm (CommonPoint (e - 1))) (QT : Equiv.Perm (CommonPoint (h - 1)))
    (hqE : qE ∈ convergenceCone (e - 1)) (hqT : qT ∈ convergenceCone (h - 1))
    (hsE : smallParameters qE) (hsT : smallParameters qT) :
    actualPeriod qE QE * actualPeriod qT QT =
      ∑ d : AtlasFacetFamily e h k,
        lowerChartIntegral (chartFacetAtlasEquiv he hh k d).1 qE QE *
        lowerChartIntegral (chartFacetAtlasEquiv he hh k d).2 qT QT := by
  rw [sum_chartFacetAtlas_product he hh k (fun E => lowerChartIntegral E qE QE)
    (fun T => lowerChartIntegral T qT QT)]
  rw [actualPeriod_eq_lowerChart_sum qE QE hqE hsE, actualPeriod_eq_lowerChart_sum qT QT hqT hsT]

/-- The orderings here are derived from the actual upper Hamilton interval,
not supplied as lower amplitude or sewing assumptions. The two fixed lower
pair tables still remain explicit independent inputs. -/
theorem fixed_cluster_lower_actualPeriod_product {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (qE : CommonParameter (e - 1)) (qT : CommonParameter (h - 1))
    (hqE : qE ∈ convergenceCone (e - 1)) (hqT : qT ∈ convergenceCone (h - 1))
    (hsE : smallParameters qE) (hsT : smallParameters qT) :
    actualPeriod qE (fixedExternalOrder he hh k Q lo hi hlohi hmem) *
      actualPeriod qT (fixedInternalOrder he hh k Q lo hi hlohi hmem) =
      ∑ d : AtlasFacetFamily e h k,
        lowerChartIntegral (chartFacetAtlasEquiv he hh k d).1 qE (fixedExternalOrder he hh k Q lo hi hlohi hmem) *
        lowerChartIntegral (chartFacetAtlasEquiv he hh k d).2 qT (fixedInternalOrder he hh k Q lo hi hlohi hmem) :=
  lower_actualPeriod_product_eq_chartFacet_sum he hh k qE qT _ _ hqE hqT hsE hsT

end
end YMEYM.LowerPeriodProduct20261008