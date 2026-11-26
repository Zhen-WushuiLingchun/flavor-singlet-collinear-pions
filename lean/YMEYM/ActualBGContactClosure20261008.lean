import YMEYM.ConditionalActualBGInduction20261008
import YMEYM.BGActualNonconsecutiveChannel20261008

/-! Bind the independent literal BG convolution/support proofs to the frozen
contact and strong-induction sources. The final comparisons have no channel,
contact, seed or desired equality premise. Only the original finite total-pair
sum zero and actual proper-interval denominator regularity remain. -/
noncomputable section
namespace YMEYM.ActualBGContactClosure20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open MvPolynomial Set
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.FinitePairActualCoefficients20261008 YMEYM.ChannelOpenRemainder20261008
open YMEYM.ActualBGContactUniqueness20261008 YMEYM.ActualBGChannelComparison20261008
open YMEYM.BGCommonDenominator20261008 YMEYM.BGRawPhase20261008
open YMEYM.LowerAtlasOrders20261008 YMEYM.LowerPairTables20261008
open YMEYM.LowerCompatibleChannels20261008 YMEYM.CutPositiveDomain20261008
open YMEYM.CutSubsetRegularity20261008 YMEYM.SubsetCliqueLinear20261008
open YMEYM.BGAffineTransverse20261008 YMEYM.BGActualCutConvolution20261008
open YMEYM.BGActualNonconsecutiveChannel20261008
open YMEYM.ActualNonconsecutiveChartCoefficients20261008
open YMEYM.HamiltonIntervalCriterion20261005 YMEYM.ProperClusterInduction20261008
open YMEYM.ConditionalActualBGInduction20261008
open YMEYM.ActualPeriodRightCoefficients20261007 YMEYM.CornerDirectionalCoefficients20261005
open YMEYM.ActualPeriodPoleRemoval20261008 YMEYM.WorldsheetPeanoIdentities20261005

theorem subset_regular_domain_BG_dictionary {m : ℕ} (I : ProperCluster m)
    (x : CutParameter I) (hx : x ∈ subsetRegularCutDomain I) : otherSubsetRegular I x.val := by
  intro T hT2 hT hTI
  rw [freeSubsetSigma_eval]
  exact (subsetRegularityProduct_eval_iff I x.val).mp hx T hT2 hT hTI

theorem literal_lower_BG_dictionary {e h : ℕ} (w : Fin 3)
    (sE : CommonParameter (e-1)) (sT : CommonParameter (h-1))
    (QE : Equiv.Perm (CommonPoint (e-1))) (QT : Equiv.Perm (CommonPoint (h-1))) :
    literalLowerBGConvolution w sE sT QE QT = lowerBGConvolution w sE sT QE QT := rfl

/-- The original BG nonconsecutive channel zero on the proved nonempty
relative-open domain yields its exact polynomial remainder, for every weight. -/
theorem fixed_BG_nonconsecutive_remainder {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (hno : ¬ clusterConsecutive Q (fixedProperCluster he hh k)) (w : Fin 3) :
    freeClusterRemainder (fixedProperCluster he hh k) (freeBGNumerator Q w) = 0 := by
  let I := fixedProperCluster he hh k
  let U := regularCompatiblePositiveDomain I ∩ subsetRegularCutDomain I
  have hU := positiveCut_inter_subset_regular_open_nonempty I
  apply remainder_zero_of_relative_open _ (freeClusterAnchor I)
    (by rw [freeClusterIndicator_anchor]; exact one_ne_zero) _ U hU.1 hU.2
  intro x hx
  have hno' : ¬ occupiesInterval Q (fixedCluster he hh k) := by
    simpa only [clusterConsecutive, fixedProperCluster_points] using hno
  have hz := bg_nonconsecutive_channel_zero he hh k x.val x.property
    (subset_regular_domain_BG_dictionary I x hx.2) Q hno' w
  change eval x.val (freeBGNumerator Q w) / eval x.val (freeChannelComplement I) = 0 at hz
  exact (div_eq_zero_iff.mp hz).resolve_right hx.1.2

theorem all_BG_nonconsecutive_remainders {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m)
    (hno : ¬ clusterConsecutive Q I) : freeClusterRemainder I (freeBGNumerator Q w) = 0 := by
  obtain ⟨e,h,he,hh,k,hm,heq,_helt,_hhlt⟩ := proper_cluster_fixed_cut_parameters I
  subst m
  change fixedProperCluster he hh k = I at heq
  subst I
  exact fixed_BG_nonconsecutive_remainder he hh k Q hno w

/-- The last pure BG input is now a theorem from the independent frozen
recursive factorization/support package, with precisely the same tables/order. -/
theorem literal_BG_local_cut_input_proved : LiteralBGLocalCutInput := by
  constructor
  · intro m w Q I hno
    exact all_BG_nonconsecutive_remainders w Q I hno
  · intro e h he hh k w Q lo hi hlohi hmem x hx
    rw [literal_lower_BG_dictionary]
    exact bg_channel_convolution_of_all_subset_regular he hh k x.val x.property
      (subset_regular_domain_BG_dictionary _ x hx) Q lo hi hlohi hmem w

/-- Uniform complex polynomial identity for every dimension, order and
weight 0/1/2, in the sole total-pair-zero coordinate ring. -/
theorem actual_BG_difference_zero (m : ℕ) (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) :
    actualBGDifference w Q = 0 :=
  actual_BG_all_dimensions_difference_zero literal_BG_local_cut_input_proved m Q w

theorem actual_BG_regular_free (m : ℕ) (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3)
    (x : FreeParameter m) (hD : eval x (freeDenominator m) ≠ 0) :
    actualCoefficient w (totalZeroTableMap m x) Q = rawBGCoefficient (totalZeroTableMap m x) Q w := by
  apply sub_eq_zero.mp
  rw [YMEYM.ActualBGContactUniqueness20261008.actual_BG_difference_quotient w Q x hD,
    actual_BG_difference_zero, map_zero, zero_div]

/-- The actual original atlas coefficient equals the literal signed BG
coefficient, allowing root mass zero. No positivity or other-subset condition
is retained, and no seed, contact or channel-matching premise remains. -/
theorem actual_BG_regular_original (m : ℕ) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3)
    (htotal : (∑ ab : CommonPair m, s ab) = 0)
    (hD : eval s (commonDenominator m) ≠ 0) : actualCoefficient w s Q = rawBGCoefficient s Q w :=
  actual_BG_all_dimensions_regular_original literal_BG_local_cut_input_proved m s Q w htotal hD

/-- Explicit requested five-point closure: all 24 genuine Hamilton orders,
all three original weights, with only total-zero and the actual Delta regular. -/
theorem actual_five_BG_regular_original (s : CommonParameter 2)
    (Q : Equiv.Perm (CommonPoint 2)) (w : Fin 3)
    (htotal : (∑ ab : CommonPair 2, s ab) = 0)
    (hD : eval s (commonDenominator 2) ≠ 0) : actualCoefficient w s Q = rawBGCoefficient s Q w :=
  actual_BG_regular_original 2 s Q w htotal hD

theorem actual_five_BG_coefficients (s : CommonParameter 2)
    (Q : Equiv.Perm (CommonPoint 2)) (htotal : (∑ ab : CommonPair 2, s ab) = 0)
    (hD : eval s (commonDenominator 2) ≠ 0) :
    actualC0 s Q = rawBGCoefficient s Q 0 ∧ actualC1 s Q = rawBGCoefficient s Q 1 ∧
      actualC2 s Q = rawBGCoefficient s Q 2 :=
  ⟨actual_five_BG_regular_original s Q 0 htotal hD,
    actual_five_BG_regular_original s Q 1 htotal hD,
    actual_five_BG_regular_original s Q 2 htotal hD⟩

/-- Reattach the proved comparison to the genuine normalized positive-alpha
ray of the original period, preserving alpha^m and the raw BG zeta factors. -/
theorem actual_normalized_period_BG_right_coefficients (m : ℕ) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (htotal : (∑ ab : CommonPair m, s ab) = 0)
    (hD : eval s (commonDenominator m) ≠ 0) (hcone : s ∈ convergenceCone m) :
    HasRightCoefficients2 (fun a : ℝ => (a : ℂ)^m * actualPeriod ((a : ℂ) • s) Q)
      (rawBGCoefficient s Q 0) 0 (rawBGCoefficient s Q 2) := by
  have h0 : actualC0 s Q = rawBGCoefficient s Q 0 := actual_BG_regular_original m s Q 0 htotal hD
  have h1 : actualC1 s Q = 0 :=
    (actual_BG_regular_original m s Q 1 htotal hD).trans (rawBGCoefficient_one s Q)
  have h2 : actualC2 s Q = rawBGCoefficient s Q 2 := actual_BG_regular_original m s Q 2 htotal hD
  simpa only [h0,h1,h2] using actualPeriod_hasRightCoefficients2 s Q hcone

end YMEYM.ActualBGContactClosure20261008
end
