import YMEYM.BGActualCutWords20261008
import YMEYM.BGInteriorFactorization20261008

/-! Instantiate the proved recursive interior cut on the same original endpoint. -/
noncomputable section
namespace YMEYM.BGActualCutSpecPair20261008
set_option autoImplicit false
set_option maxHeartbeats 4000000
open YMEYM.ActualPeriodTransport20261007 YMEYM.BGCommonPairDictionary20261008
open YMEYM.BGLowerCollapsedDictionary20261008 YMEYM.BGRecursiveLowerDictionary20261008
open YMEYM.LowerPairTables20261008 YMEYM.LowerAtlasOrders20261008
open YMEYM.LowerCompatibleChannels20261008 YMEYM.HamiltonBlockDecomposition20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.FinitePairQuotient20261008
open YMEYM.BGRawPhase20261008 YMEYM.BGActualReference20261008
open YMEYM.DiskPeriodBG YMEYM.BGRightCut140 YMEYM.ChiralSoftRegular
open YMEYM.BGAffineTransverse20261008 YMEYM.BGPolynomialCutSpecialization20261008
open YMEYM.BGActualCutWords20261008 YMEYM.BGInteriorFactorization20261008

def lowerInternalNumer {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) : ℂ × ℂ :=
  numer (bgTable (internalTableMap he hh k q)) (domainWord (h-1))
    (integrandWord (fixedInternalOrder he hh k Q lo hi hlohi hmem))

def lowerExternalNumer {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) : ℂ × ℂ :=
  numer (bgTable (externalTableMap he hh k q)) (domainWord (e-1))
    (integrandWord (fixedExternalOrder he hh k Q lo hi hlohi hmem))

theorem lowerInternalNumer_exact {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    lowerInternalNumer he hh k q Q lo hi hlohi hmem =
      numer (bgTable q) (firstCut (h:=h) k) ((intervalBlock Q lo hi hlohi).map finiteLabel) := by
  unfold lowerInternalNumer
  rw [← domainWord_finite_map,internal_numer_word,internal_first_word,internal_second_word]

theorem lowerExternalNumer_exact {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    lowerExternalNumer he hh k q Q lo hi hlohi hmem =
      numer (collapsedTable (bgTable q) (firstCut (h:=h) k) (freshNodeLabel e h))
        (firstPrefix k ++ [freshNodeLabel e h] ++ firstPostfix (h:=h) k)
        ((intervalPrefix Q lo).map finiteLabel ++ [freshNodeLabel e h] ++
          (intervalPostfix Q hi).map finiteLabel) := by
  unfold lowerExternalNumer
  rw [← domainWord_finite_map,external_numer_word,external_first_word,external_second_word,
    collapsedTable_perm _ _ _ _ (clusterBGWord_perm_firstCut he hh k)]

/-- The genuine SpecPair is derived from the full recursive interior cut;
the two endpoint factors are the exact original lower arrays and orders. -/
theorem actual_contiguous_cut_SpecPair {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (q : FreeParameter (e+h-1))
    (hq : MvPolynomial.eval q (YMEYM.FinitePairChannelDivisors20261008.freeClusterSigma
      (fixedProperCluster he hh k))=0)
    (hr : otherSubsetRegular (fixedProperCluster he hh k) q)
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    SpecPair
      (scaledPair (sA (laurentTable (transverseTable (fixedProperCluster he hh k) q))
          (firstCut (h:=h) k))
        (numer (laurentTable (transverseTable (fixedProperCluster he hh k) q))
          (domainWord (e+h-1)) (integrandWord Q)))
      (truncatedProduct
        (lowerInternalNumer he hh k (totalZeroTableMap (e+h-1) q) Q lo hi hlohi hmem)
        (lowerExternalNumer he hh k (totalZeroTableMap (e+h-1) q) Q lo hi hlohi hmem)) := by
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
  have hf := freshNode_not_parent he hh
  rw [hd] at hn hf hother
  have hs := numer_pair_interior_cut s (firstCut (h:=h) k)
    ((intervalBlock Q lo hi hlohi).map finiteLabel) (freshNodeLabel e h)
    (firstCut_two_le hh k) (secondCut_perm_firstCut he hh k Q lo hi hlohi hmem)
    (1 : PowerSeries ℂ) (by simp) hc (firstPrefix k) (firstPostfix (h:=h) k) hn hf hother
    ((intervalPrefix Q lo).map finiteLabel) ((intervalPostfix Q hi).map finiteLabel)
  rw [← hd,← second_domain_decomposition Q lo hi hlohi] at hs
  change SpecPair (scaledPair _ (numer _ _ _)) _ at hs
  rw [transverseTable_endpoint] at hs
  rw [lowerInternalNumer_exact he hh k _ Q lo hi hlohi hmem,
    lowerExternalNumer_exact he hh k _ Q lo hi hlohi hmem]
  exact hs

end YMEYM.BGActualCutSpecPair20261008
