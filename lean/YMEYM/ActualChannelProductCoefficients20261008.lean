import YMEYM.ActualFaceProductCoefficients20261008
import YMEYM.ActualChannelFaceCoefficients20261008

/-! The two independently proved coefficient triples refer to the same original
named face function. Their equality follows from uniqueness of those positive
alpha limits, retaining all three actual coefficients and the first-order cross
term. No meromorphic residue or reference/BG identity is asserted. -/
noncomputable section
namespace YMEYM.ActualChannelProductCoefficients20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open MvPolynomial Filter
open scoped BigOperators Topology
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007 YMEYM.ActualDensityFace20261008
open YMEYM.AtlasFacetDensityFace20261008 YMEYM.GlobalFaceSewing20261008
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.LowerAtlasFamily20261008 YMEYM.LowerAtlasOrders20261008
open YMEYM.LowerPairTables20261008 YMEYM.LowerPairDomains20261008
open YMEYM.LowerCompatibleChannels20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.ChannelOpenRemainder20261008 YMEYM.ActualChannelFaceAlgebra20261008
open YMEYM.ActualChartFaceCoefficients20261008 YMEYM.ActualChannelFaceCoefficients20261008
open YMEYM.ActualFaceProductCoefficients20261008 YMEYM.CornerTransverseResidue20261005

/-- Original absorbed atlas numerator and unabsorbed Mellin table give the identical face. -/
theorem atlasNamedFaceIntegral_eq_atlasFacetFaceIntegral {e h : ℕ} {k : Fin (e + 1)}
    (d : AtlasFacetFamily e h k) (q : CommonParameter (e + h - 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) :
    atlasNamedFaceIntegral d.val.1 Q d.val.2 q = atlasFacetFaceIntegral d q Q := by
  unfold atlasNamedFaceIntegral atlasFacetFaceIntegral faceIntegral
  rw [atlasExponent_parameterMap]
  rfl

/-- Exact finite sum of the same original named integrals; no replacement by a product. -/
theorem fixedFaceIntegralSum_eq_fixedClusterFaceSum {e h : ℕ} (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (q : CommonParameter (e + h - 1)) :
    fixedFaceIntegralSum k Q q = fixedClusterFaceSum (e := e) (h := h) k q Q := by
  unfold fixedFaceIntegralSum fixedClusterFaceSum
  exact Finset.sum_congr rfl (fun d _ => atlasNamedFaceIntegral_eq_atlasFacetFaceIntegral d q Q)

/-- Identical normalization and positive-alpha function in the two frozen developments. -/
theorem normalizedFixedFaceLine_eq_normalizedActualFaceLine {e h : ℕ} (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1))) (s : CommonParameter (e + h - 1)) :
    normalizedFixedFaceLine k Q s = normalizedActualFaceLine (e := e) (h := h) k Q s := by
  funext a
  unfold normalizedFixedFaceLine normalizedActualFaceLine
  rw [fixedFaceIntegralSum_eq_fixedClusterFaceSum]
  have hd : (e + h - 1) - 1 = e + h - 2 := by omega
  rw [hd]

/-- Literal ambient cleared channel fractions equal the complete actual lower convolution. -/
theorem ambient_channel_fraction_lower_convolution {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (s : CommonParameter (e + h - 1)) (hcut : fixedSigma he hh k s = 0)
    (hreg : ∀ J : ProperCluster (e + h - 1), J ≠ fixedProperCluster he hh k → eval s (clusterSigma J) ≠ 0)
    (hpositive : actualRemainingMellinPositive k s) :
    let sE := externalTableMap he hh k s
    let sT := internalTableMap he hh k s
    let QE := fixedExternalOrder he hh k Q lo hi hlohi hmem
    let QT := fixedInternalOrder he hh k Q lo hi hlohi hmem
    ambientChannelFraction (0 : Fin 3) Q (fixedProperCluster he hh k) s =
      actualC0 sE QE * actualC0 sT QT ∧
    ambientChannelFraction (1 : Fin 3) Q (fixedProperCluster he hh k) s =
      actualC0 sE QE * actualC1 sT QT + actualC1 sE QE * actualC0 sT QT ∧
    ambientChannelFraction (2 : Fin 3) Q (fixedProperCluster he hh k) s =
      actualC0 sE QE * actualC2 sT QT + actualC1 sE QE * actualC1 sT QT +
        actualC2 sE QE * actualC0 sT QT := by
  have hc := fixed_actual_face_sum_hasRightCoefficients2 he hh k Q s hcut hreg hpositive
  rw [normalizedFixedFaceLine_eq_normalizedActualFaceLine] at hc
  exact rightCoefficients_unique hc
    (fixed_cluster_actual_face_hasRightCoefficients2 he hh k Q lo hi hlohi hmem s hcut hpositive)

/-- The sole total-pair-zero free table specialization identifies literal actualChannelFraction.
All lower coefficients still belong to the original true chamber periods. -/
theorem actual_channel_fraction_lower_convolution {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : FreeParameter (e + h - 1))
    (hcut : eval q (freeClusterSigma (fixedProperCluster he hh k)) = 0)
    (hreg : ∀ J : ProperCluster (e + h - 1), J ≠ fixedProperCluster he hh k → eval q (freeClusterSigma J) ≠ 0)
    (hpositive : actualRemainingMellinPositive k (totalZeroTableMap (e + h - 1) q)) :
    let s := totalZeroTableMap (e + h - 1) q
    let sE := externalTableMap he hh k s
    let sT := internalTableMap he hh k s
    let QE := fixedExternalOrder he hh k Q lo hi hlohi hmem
    let QT := fixedInternalOrder he hh k Q lo hi hlohi hmem
    actualChannelFraction (0 : Fin 3) Q (fixedProperCluster he hh k) q =
      actualC0 sE QE * actualC0 sT QT ∧
    actualChannelFraction (1 : Fin 3) Q (fixedProperCluster he hh k) q =
      actualC0 sE QE * actualC1 sT QT + actualC1 sE QE * actualC0 sT QT ∧
    actualChannelFraction (2 : Fin 3) Q (fixedProperCluster he hh k) q =
      actualC0 sE QE * actualC2 sT QT + actualC1 sE QE * actualC1 sT QT +
        actualC2 sE QE * actualC0 sT QT := by
  have hc := actual_channel_face_sum_hasRightCoefficients2 he hh k Q q hcut hreg hpositive
  rw [normalizedFixedFaceLine_eq_normalizedActualFaceLine] at hc
  have hcut' : fixedSigma he hh k (totalZeroTableMap (e + h - 1) q) = 0 := by
    rw [← fixedSigma_clusterSigma, ← totalSubstitution_eval, totalSubstitution_clusterSigma]
    exact hcut
  exact rightCoefficients_unique hc
    (fixed_cluster_actual_face_hasRightCoefficients2 he hh k Q lo hi hlohi hmem _ hcut' hpositive)

end YMEYM.ActualChannelProductCoefficients20261008
end