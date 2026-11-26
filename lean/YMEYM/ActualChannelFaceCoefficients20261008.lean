import YMEYM.ActualChartFaceCoefficients20261008
import YMEYM.ChannelOpenRemainder20261008

/-! The literal actual cleared channel fraction is derived as the first three
right coefficients of a finite sum of genuine normalized named face integrals.
The independent-pair theorem precedes the sole total-pair-zero specialization. -/
noncomputable section
namespace YMEYM.ActualChannelFaceCoefficients20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial Filter
open scoped BigOperators Topology
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008 YMEYM.ActualPeriodPoleRemoval20261008
open YMEYM.FiniteCornerFace20261005 YMEYM.WorldsheetPeanoIdentities20261005
open YMEYM.CornerDirectionalCoefficients20261005
open YMEYM.LowerAtlasFamily20261008 YMEYM.LowerPairTables20261008
open YMEYM.LowerCompatibleChannels20261008 YMEYM.LowerPairDomains20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.FinitePairActualCoefficients20261008 YMEYM.ChannelOpenRemainder20261008
open YMEYM.ActualChannelFaceAlgebra20261008 YMEYM.ActualChartFaceCoefficients20261008

/-- Sum of the original named faceIntegral, indexed by the actual fixed facets. -/
def fixedFaceIntegralSum {e h : ℕ} (k : Fin (e+1))
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (s : CommonParameter (e+h-1)) : ℂ :=
  ∑ d : AtlasFacetFamily e h k, atlasNamedFaceIntegral d.val.1 Q d.val.2 s

def normalizedFixedFaceLine {e h : ℕ} (k : Fin (e+1))
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (s : CommonParameter (e+h-1)) (a : ℝ) : ℂ :=
  (a : ℂ) ^ ((e+h-1)-1) * fixedFaceIntegralSum k Q ((a : ℂ) • s)

theorem fixed_face_normalization {e h : ℕ} (he : 0 < e) (hh : 0 < h) :
    ((e+h-1)-1) = (e-1)+(h-1) := by omega

/-- No residue comparison or limit interchange: use the exact chart face jet. -/
theorem fixed_chart_face_sum_hasRightCoefficients2 {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (s : CommonParameter (e+h-1))
    (hcut : fixedSigma he hh k s = 0)
    (hreg : ∀ J : ProperCluster (e+h-1), J ≠ fixedProperCluster he hh k → eval s (clusterSigma J) ≠ 0)
    (hpositive : chartRemainingPositive k s) :
    HasRightCoefficients2 (normalizedFixedFaceLine k Q s)
      (ambientChannelFraction (0 : Fin 3) Q (fixedProperCluster he hh k) s)
      (ambientChannelFraction (1 : Fin 3) Q (fixedProperCluster he hh k) s)
      (ambientChannelFraction (2 : Fin 3) Q (fixedProperCluster he hh k) s) := by
  classical
  have hchart : ∀ d : AtlasFacetFamily e h k,
      HasRightCoefficients2
        (fun a : ℝ => (a : ℂ) ^ ((e+h-1)-1) * atlasNamedFaceIntegral d.val.1 Q d.val.2 ((a : ℂ) • s))
        (eval s (pairP0 d.val.1 Q) / ∏ i : FaceIndex d.val.2, commonChannelSum d.val.1 s i)
        (eval s (pairP1 d.val.1 Q) / ∏ i : FaceIndex d.val.2, commonChannelSum d.val.1 s i)
        (eval s (pairP2 d.val.1 Q) / ∏ i : FaceIndex d.val.2, commonChannelSum d.val.1 s i) := by
    intro d
    have hI := (atlasCluster_fixed_iff he hh k d.val.1 d.val.2).mpr d.property
    apply atlas_face_coefficients
    · rw [hI,fixedSigma_clusterSigma]
      exact hcut
    · intro i
      exact hpositive d i i.property
  have hc := coefficients_finset_sum Finset.univ
    (fun d : AtlasFacetFamily e h k => fun a : ℝ =>
      (a : ℂ) ^ ((e+h-1)-1) * atlasNamedFaceIntegral d.val.1 Q d.val.2 ((a : ℂ) • s))
    (fun d => eval s (pairP0 d.val.1 Q) / ∏ i : FaceIndex d.val.2,commonChannelSum d.val.1 s i)
    (fun d => eval s (pairP1 d.val.1 Q) / ∏ i : FaceIndex d.val.2,commonChannelSum d.val.1 s i)
    (fun d => eval s (pairP2 d.val.1 Q) / ∏ i : FaceIndex d.val.2,commonChannelSum d.val.1 s i)
    (fun d _ => hchart d)
  have h0 := ambientChannelFraction_fixed_facets he hh k (0 : Fin 3) Q s hcut hreg
  have h1 := ambientChannelFraction_fixed_facets he hh k (1 : Fin 3) Q s hcut hreg
  have h2 := ambientChannelFraction_fixed_facets he hh k (2 : Fin 3) Q s hcut hreg
  change ambientChannelFraction (0 : Fin 3) Q (fixedProperCluster he hh k) s =
    ∑ d : AtlasFacetFamily e h k,eval s (pairP0 d.val.1 Q) / ∏ i : FaceIndex d.val.2,commonChannelSum d.val.1 s i at h0
  change ambientChannelFraction (1 : Fin 3) Q (fixedProperCluster he hh k) s =
    ∑ d : AtlasFacetFamily e h k,eval s (pairP1 d.val.1 Q) / ∏ i : FaceIndex d.val.2,commonChannelSum d.val.1 s i at h1
  change ambientChannelFraction (2 : Fin 3) Q (fixedProperCluster he hh k) s =
    ∑ d : AtlasFacetFamily e h k,eval s (pairP2 d.val.1 Q) / ∏ i : FaceIndex d.val.2,commonChannelSum d.val.1 s i at h2
  rw [←h0,←h1,←h2] at hc
  apply rightCoefficients_congr hc
  exact Eventually.of_forall (fun a => by simp only [normalizedFixedFaceLine,fixedFaceIntegralSum,Finset.mul_sum])

/-- Positivity is read from the original actual mellinExponentMap, not a surrogate. -/
theorem fixed_actual_face_sum_hasRightCoefficients2 {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (s : CommonParameter (e+h-1))
    (hcut : fixedSigma he hh k s = 0)
    (hreg : ∀ J : ProperCluster (e+h-1), J ≠ fixedProperCluster he hh k → eval s (clusterSigma J) ≠ 0)
    (hpositive : actualRemainingMellinPositive k s) :
    HasRightCoefficients2 (normalizedFixedFaceLine k Q s)
      (ambientChannelFraction (0 : Fin 3) Q (fixedProperCluster he hh k) s)
      (ambientChannelFraction (1 : Fin 3) Q (fixedProperCluster he hh k) s)
      (ambientChannelFraction (2 : Fin 3) Q (fixedProperCluster he hh k) s) :=
  fixed_chart_face_sum_hasRightCoefficients2 he hh k Q s hcut hreg
    ((chartRemainingPositive_iff he hh k s).mpr ((remainingPositive_actual he hh k s).mpr hpositive))

theorem totalSubstitution_channelComplement {m : ℕ} (I : ProperCluster m) :
    totalSubstitution m (channelComplement I) = freeChannelComplement I := by
  rw [channelComplement,freeChannelComplement,map_prod]
  exact Finset.prod_congr rfl (fun J _ => totalSubstitution_clusterSigma J)

theorem actualChannelFraction_ambient {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m) (q : FreeParameter m) :
    actualChannelFraction w Q I q = ambientChannelFraction w Q I (totalZeroTableMap m q) := by
  rw [actualChannelFraction,ambientChannelFraction,freeClearedCoefficient,totalSubstitution_eval,
    ← totalSubstitution_channelComplement I,totalSubstitution_eval]

/-- The coefficients are the literal accepted actualChannelFraction, including w=1. -/
theorem actual_channel_face_sum_hasRightCoefficients2 {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (q : FreeParameter (e+h-1))
    (hcut : eval q (freeClusterSigma (fixedProperCluster he hh k)) = 0)
    (hreg : ∀ J : ProperCluster (e+h-1), J ≠ fixedProperCluster he hh k → eval q (freeClusterSigma J) ≠ 0)
    (hpositive : actualRemainingMellinPositive k (totalZeroTableMap (e+h-1) q)) :
    HasRightCoefficients2 (normalizedFixedFaceLine k Q (totalZeroTableMap (e+h-1) q))
      (actualChannelFraction (0 : Fin 3) Q (fixedProperCluster he hh k) q)
      (actualChannelFraction (1 : Fin 3) Q (fixedProperCluster he hh k) q)
      (actualChannelFraction (2 : Fin 3) Q (fixedProperCluster he hh k) q) := by
  have hc : fixedSigma he hh k (totalZeroTableMap (e+h-1) q) = 0 := by
    rw [←fixedSigma_clusterSigma,←totalSubstitution_eval,totalSubstitution_clusterSigma]
    exact hcut
  have hr : ∀ J : ProperCluster (e+h-1), J ≠ fixedProperCluster he hh k →
      eval (totalZeroTableMap (e+h-1) q) (clusterSigma J) ≠ 0 := by
    intro J hJ
    rw [←totalSubstitution_eval,totalSubstitution_clusterSigma]
    exact hreg J hJ
  simpa only [actualChannelFraction_ambient] using
    fixed_actual_face_sum_hasRightCoefficients2 he hh k Q (totalZeroTableMap (e+h-1) q) hc hr hpositive

end YMEYM.ActualChannelFaceCoefficients20261008
end