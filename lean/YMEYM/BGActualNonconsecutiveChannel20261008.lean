import YMEYM.BGActualCutConvolution20261008
import YMEYM.BGNonconsecutiveCut20261008

/-! Actual Hamilton nonconsecutivity and literal same-endpoint BG channel zero. -/
noncomputable section
namespace YMEYM.BGActualNonconsecutiveChannel20261008
set_option autoImplicit false
set_option maxHeartbeats 4000000
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualSubtreeClusters20261008
open YMEYM.LowerAtlasOrders20261008 YMEYM.LowerCompatibleChannels20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.BGCommonPairDictionary20261008 YMEYM.BGActualReference20261008
open YMEYM.BGRawPhase20261008 YMEYM.BGPolynomialCutSpecialization20261008
open YMEYM.BGAffineTransverse20261008 YMEYM.ActualBGChannelComparison20261008
open YMEYM.BGActualCutWords20261008 YMEYM.BGActualCutSpecPair20261008
open YMEYM.BGActualCutConvolution20261008 YMEYM.BGNonconsecutiveCut20261008
open YMEYM.BGSecondWordNonconsecutive20261008 YMEYM.HamiltonIntervalCriterion20261005
open YMEYM.BGRightCut140 YMEYM.ChiralSoftRegular
open YMEYM.CutPositiveDomain20261008 YMEYM.CutSubsetRegularity20261008
open YMEYM.DiskPeriodBG

theorem actual_HasSecondCut_iff_interval {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (Q : Equiv.Perm (CommonPoint (e+h-1))) :
    HasSecondCut (firstCut (h:=h) k) (integrandWord Q) ↔ occupiesInterval Q (fixedCluster he hh k) :=
  ⟨literal_second_cut_implies_interval he hh k Q,interval_implies_literal_second_cut he hh k Q⟩

/-- The independently proved full nonconsecutive recursion is instantiated
on the original free/total-zero affine family, with no extra word assumptions. -/
theorem actual_nonconsecutive_cut_SpecPair {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (q : FreeParameter (e+h-1))
    (hq : MvPolynomial.eval q (freeClusterSigma (fixedProperCluster he hh k))=0)
    (hr : otherSubsetRegular (fixedProperCluster he hh k) q)
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (hno : ¬ occupiesInterval Q (fixedCluster he hh k)) :
    SpecPair
      (scaledPair (sA (laurentTable (transverseTable (fixedProperCluster he hh k) q))
          (firstCut (h:=h) k))
        (numer (laurentTable (transverseTable (fixedProperCluster he hh k) q))
          (domainWord (e+h-1)) (integrandWord Q))) (0,0) := by
  let I := fixedProperCluster he hh k
  let s := transverseTable I q
  have hc : sA (laurentTable s) (firstCut (h:=h) k) =
      inclusion (PowerSeries.X * (1 : PowerSeries ℂ)) := by
    rw [← cutPointWord_labels he hh k]
    simpa only [mul_one] using transverse_finite_cut_mass I q hq (cutPointWord he hh k)
      (cutPointWord_nodup he hh k) (cutPointWord_set he hh k)
  have hother := transverse_endpoint_all_sublist_regular I q hr (cutPointWord he hh k)
    (cutPointWord_nodup he hh k) (cutPointWord_set he hh k)
  rw [cutPointWord_labels he hh k] at hother
  have hd := first_domain_decomposition he hh k
  have hn := domainWord_nodup (e+h-1)
  rw [hd] at hn hother
  have hsecond : ¬ HasSecondCut (firstCut (h:=h) k) (integrandWord Q) :=
    fun hhsecond => hno ((actual_HasSecondCut_iff_interval he hh k Q).mp hhsecond)
  have hs := numer_pair_nonconsecutive_cut s (firstCut (h:=h) k) (firstCut_two_le hh k)
    (1 : PowerSeries ℂ) hc (firstPrefix k) (firstPostfix (h:=h) k) hn hother
    (integrandWord Q) hsecond
  rw [← hd] at hs
  exact hs

theorem bg_nonconsecutive_channel_zero {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (q : FreeParameter (e+h-1))
    (hq : MvPolynomial.eval q (freeClusterSigma (fixedProperCluster he hh k))=0)
    (hr : otherSubsetRegular (fixedProperCluster he hh k) q)
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (hno : ¬ occupiesInterval Q (fixedCluster he hh k))
    (w : Fin 3) : bgChannelFraction w Q (fixedProperCluster he hh k) q = 0 := by
  have hs := actual_nonconsecutive_cut_SpecPair he hh k q hq hr Q hno
  have hj := actual_finite_cut_SpecPair_channel_fraction (fixedProperCluster he hh k) q hq hr Q
    (cutPointWord he hh k) (cutPointWord_nodup he hh k) (cutPointWord_set he hh k) (0,0)
    (by rw [cutPointWord_labels]; exact hs) w
  simpa only [referenceJet,mul_zero,ite_self] using hj.symm

theorem original_bg_nonconsecutive_channel_zero {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (q : ActualCutParameter (fixedProperCluster he hh k))
    (hr : q ∈ originalSubsetRegularCutDomain (fixedProperCluster he hh k))
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (hno : ¬ occupiesInterval Q (fixedCluster he hh k))
    (w : Fin 3) : bgChannelFraction w Q (fixedProperCluster he hh k) (originalFreeParameter q)=0 := by
  obtain ⟨_,hc,hreg⟩ := original_cut_transverse_dictionary (fixedProperCluster he hh k) q hr
  exact bg_nonconsecutive_channel_zero he hh k (originalFreeParameter q) hc hreg Q hno w

/-- Complete Hamilton channel dichotomy. Every literal interval witness gives
the same lower convolution, while every noninterval Hamilton order gives zero. -/
theorem actual_bg_channel_complete {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (q : FreeParameter (e+h-1))
    (hq : MvPolynomial.eval q (freeClusterSigma (fixedProperCluster he hh k))=0)
    (hr : otherSubsetRegular (fixedProperCluster he hh k) q)
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (w : Fin 3) :
    (¬ occupiesInterval Q (fixedCluster he hh k) → bgChannelFraction w Q (fixedProperCluster he hh k) q=0) ∧
    (∀ lo hi : CommonPoint (e+h-1), ∀ hlohi : lo ≤ hi,
      ∀ hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi,
      bgChannelFraction w Q (fixedProperCluster he hh k) q =
        lowerBGConvolution w (YMEYM.LowerPairTables20261008.externalTableMap he hh k (totalZeroTableMap _ q))
          (YMEYM.LowerPairTables20261008.internalTableMap he hh k (totalZeroTableMap _ q))
          (fixedExternalOrder he hh k Q lo hi hlohi hmem)
          (fixedInternalOrder he hh k Q lo hi hlohi hmem)) :=
  ⟨fun hno => bg_nonconsecutive_channel_zero he hh k q hq hr Q hno w,
    fun lo hi hlohi hmem => bg_channel_convolution_of_all_subset_regular he hh k q hq hr Q lo hi hlohi hmem w⟩

end YMEYM.BGActualNonconsecutiveChannel20261008
