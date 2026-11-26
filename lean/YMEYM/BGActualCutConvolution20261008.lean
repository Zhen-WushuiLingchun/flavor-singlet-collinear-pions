import YMEYM.BGActualCutSpecPair20261008

/-! Literal cleared BG channel fractions and the original lower raw coefficients. -/
noncomputable section
namespace YMEYM.BGActualCutConvolution20261008
set_option autoImplicit false
set_option maxHeartbeats 4000000
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualSubtreeClusters20261008
open YMEYM.LowerAtlasOrders20261008 YMEYM.LowerPairTables20261008
open YMEYM.LowerCompatibleChannels20261008 YMEYM.FinitePairQuotient20261008
open YMEYM.FinitePairChannelDivisors20261008 YMEYM.BGActualReference20261008
open YMEYM.BGRawPhase20261008 YMEYM.BGPolynomialCutSpecialization20261008
open YMEYM.BGAffineTransverse20261008 YMEYM.ActualBGChannelComparison20261008
open YMEYM.BGActualCutWords20261008 YMEYM.BGActualCutSpecPair20261008
open YMEYM.CutPositiveDomain20261008 YMEYM.CutSubsetRegularity20261008
open YMEYM.DiskPeriodBG YMEYM.ChiralSoftRegular YMEYM.CayleySoftRegular YMEYM.BGRightCut140

/-- External first, internal second, exactly as the genuine actual-period
lower convolution. The weight-one cross term is retained explicitly. -/
def lowerBGConvolution {e h : ℕ} (w : Fin 3) (sE : CommonParameter (e-1))
    (sT : CommonParameter (h-1)) (QE : Equiv.Perm (CommonPoint (e-1)))
    (QT : Equiv.Perm (CommonPoint (h-1))) : ℂ :=
  match w.val with
  | 0 => rawBGCoefficient sE QE 0 * rawBGCoefficient sT QT 0
  | 1 => rawBGCoefficient sE QE 0 * rawBGCoefficient sT QT 1 +
      rawBGCoefficient sE QE 1 * rawBGCoefficient sT QT 0
  | _ => rawBGCoefficient sE QE 0 * rawBGCoefficient sT QT 2 +
      rawBGCoefficient sE QE 1 * rawBGCoefficient sT QT 1 +
      rawBGCoefficient sE QE 2 * rawBGCoefficient sT QT 0

theorem lowerBGConvolution_referenceJet {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) (w : Fin 3) :
    referenceJet (e+h-1) (truncatedProduct
      (lowerInternalNumer he hh k q Q lo hi hlohi hmem)
      (lowerExternalNumer he hh k q Q lo hi hlohi hmem)) w =
    lowerBGConvolution w (externalTableMap he hh k q) (internalTableMap he hh k q)
      (fixedExternalOrder he hh k Q lo hi hlohi hmem)
      (fixedInternalOrder he hh k Q lo hi hlohi hmem) := by
  have hc := referenceJet_cut_convolution he hh
    (lowerInternalNumer he hh k q Q lo hi hlohi hmem)
    (lowerExternalNumer he hh k q Q lo hi hlohi hmem)
  fin_cases w <;> simp only [lowerBGConvolution,rawBGCoefficient_referenceJet]
  · exact hc.1.trans (mul_comm _ _)
  · refine hc.2.1.trans ?_
    unfold lowerInternalNumer lowerExternalNumer
    ring
  · refine hc.2.2.trans ?_
    unfold lowerInternalNumer lowerExternalNumer
    ring

/-- All genuine Hamilton permutations supporting the fixed cluster have
the literal BG channel fraction equal to the full original lower convolution.
The affine path, recursive SpecPair, label transport, phase and zeta factor
are all proved inputs. There is no product/residue identity premise. -/
theorem bg_channel_convolution_of_all_subset_regular {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (q : FreeParameter (e+h-1))
    (hq : MvPolynomial.eval q (freeClusterSigma (fixedProperCluster he hh k))=0)
    (hr : otherSubsetRegular (fixedProperCluster he hh k) q)
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) (w : Fin 3) :
    bgChannelFraction w Q (fixedProperCluster he hh k) q =
      lowerBGConvolution w (externalTableMap he hh k (totalZeroTableMap (e+h-1) q))
        (internalTableMap he hh k (totalZeroTableMap (e+h-1) q))
        (fixedExternalOrder he hh k Q lo hi hlohi hmem)
        (fixedInternalOrder he hh k Q lo hi hlohi hmem) := by
  have hs := actual_contiguous_cut_SpecPair he hh k q hq hr Q lo hi hlohi hmem
  have hj := actual_finite_cut_SpecPair_channel_fraction (fixedProperCluster he hh k) q hq hr Q
    (cutPointWord he hh k) (cutPointWord_nodup he hh k) (cutPointWord_set he hh k)
    (truncatedProduct
      (lowerInternalNumer he hh k (totalZeroTableMap (e+h-1) q) Q lo hi hlohi hmem)
      (lowerExternalNumer he hh k (totalZeroTableMap (e+h-1) q) Q lo hi hlohi hmem))
    (by rw [cutPointWord_labels]; exact hs) w
  exact hj.symm.trans (lowerBGConvolution_referenceJet he hh k _ Q lo hi hlohi hmem w)

theorem original_bg_channel_convolution {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (q : ActualCutParameter (fixedProperCluster he hh k))
    (hr : q ∈ originalSubsetRegularCutDomain (fixedProperCluster he hh k))
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) (w : Fin 3) :
    bgChannelFraction w Q (fixedProperCluster he hh k) (originalFreeParameter q) =
      lowerBGConvolution w (externalTableMap he hh k q.val) (internalTableMap he hh k q.val)
        (fixedExternalOrder he hh k Q lo hi hlohi hmem)
        (fixedInternalOrder he hh k Q lo hi hlohi hmem) := by
  obtain ⟨_,hc,hreg⟩ := original_cut_transverse_dictionary (fixedProperCluster he hh k) q hr
  simpa only [originalFreeParameter_totalMap] using
    bg_channel_convolution_of_all_subset_regular he hh k (originalFreeParameter q) hc hreg
      Q lo hi hlohi hmem w

end YMEYM.BGActualCutConvolution20261008
