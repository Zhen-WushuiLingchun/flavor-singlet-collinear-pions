import YMEYM.ActualBGLowPointEquality20261008
import YMEYM.ActualBGChannelComparison20261008
import YMEYM.ActualFivePointSeed20261008

/-! A bounded five-point consequence of the closed lower seeds and the accepted
actual cut convolution. All five proper channels have zero weight-one remainder,
so negative-degree uniqueness gives the actual C1 for every Hamilton order.
The separately proved literal finite 2413 seed closes all three weights of that
one genuine order. No all-order five-point contact comparison is assumed. -/
noncomputable section
namespace YMEYM.ActualFivePointLowWeight20261008
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MvPolynomial Set
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007 YMEYM.ActualPeriodPoleRemoval20261008
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.FinitePairActualCoefficients20261008 YMEYM.ChannelOpenRemainder20261008
open YMEYM.ActualNonconsecutiveChartCoefficients20261008
open YMEYM.HamiltonIntervalCriterion20261005 YMEYM.LowerAtlasOrders20261008
open YMEYM.LowerPairTables20261008 YMEYM.LowerCompatibleChannels20261008
open YMEYM.CutPositiveDomain20261008 YMEYM.ActualRationalCutConvolution20261008
open YMEYM.ActualChannelFaceAlgebra20261008
open YMEYM.BGCommonPairDictionary20261008 YMEYM.BGRawPhase20261008
open YMEYM.ActualBGLowPointEquality20261008 YMEYM.ActualBGOpenExtension20261008
open YMEYM.ActualBGContactUniqueness20261008
open YMEYM.ActualFivePointGeometry20261008 YMEYM.ActualFivePointSeed20261008

theorem actual_low_weight_one_zero {m : ℕ} (hm : m ≤ 1)
    (q : CommonParameter m) (Q : Equiv.Perm (CommonPoint m))
    (htotal : (∑ ab : CommonPair m, q ab) = 0)
    (hD : eval q (commonDenominator m) ≠ 0) : actualC1 q Q = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact (YMEYM.LowPointCoefficientSeeds20261008.actual_three_coefficients q Q).2.1
  · exact (actual_four_BG_regular_original q Q 1 htotal hD).trans (rawBGCoefficient_one q Q)

/-- Each literal cut with both lower dimensions at most one has zero actual
weight-one remainder, using the true lower tables and their derived regularity. -/
theorem low_lower_weight_one_channel {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (he2 : e ≤ 2) (hh2 : h ≤ 2) (k : Fin (e+1))
    (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (hc : clusterConsecutive Q (fixedProperCluster he hh k)) :
    freeClusterRemainder (fixedProperCluster he hh k) (freeClearedCoefficient 1 Q) = 0 := by
  obtain ⟨lo, hi, hlohi, hmem⟩ := hc
  have hmem' : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi := by
    simpa only [fixedProperCluster_points] using hmem
  let I := fixedProperCluster he hh k
  let U := regularCompatiblePositiveDomain I
  have hU := regularCompatiblePositiveDomain_open_nonempty I
  have hR := actualChannel_sameDenominator_remainder_of_open 1 Q I 0 U hU.1 hU.2
    (fun _x hx => hx.2) (by
      intro x hx
      have hd := regularPositive_free_dictionary he hh k x hx
      have htE : (∑ ab, externalTableMap he hh k (totalZeroTableMap (e+h-1) x.val) ab) = 0 := by
        rw [externalTable_total, totalZeroTableMap_sum, hd.1, sub_self]
      have htT : (∑ ab, internalTableMap he hh k (totalZeroTableMap (e+h-1) x.val) ab) = 0 := by
        rw [internalTable_sum, hd.1]
      have hE := actual_low_weight_one_zero (by omega)
        (externalTableMap he hh k (totalZeroTableMap (e+h-1) x.val))
        (fixedExternalOrder he hh k Q lo hi hlohi hmem') htE hd.2.2.2.1
      have hT := actual_low_weight_one_zero (by omega)
        (internalTableMap he hh k (totalZeroTableMap (e+h-1) x.val))
        (fixedInternalOrder he hh k Q lo hi hlohi hmem') htT hd.2.2.2.2
      have hv := actual_channel_fraction_lower_convolution_all_regular he hh k Q lo hi hlohi hmem'
        x.val x.property hx.2
      simpa only [hE, hT, mul_zero, zero_mul, add_zero, map_zero, zero_div] using hv.2.1)
  simpa only [sub_zero] using hR

/-- These are exactly the five proper first-word intervals at five points. -/
theorem five_cluster_cases (I : ProperCluster 2) :
    I = fixedProperCluster (e:=2) (h:=1) (by decide) (by decide) 0 ∨
    I = fixedProperCluster (e:=2) (h:=1) (by decide) (by decide) 1 ∨
    I = fixedProperCluster (e:=2) (h:=1) (by decide) (by decide) 2 ∨
    I = fixedProperCluster (e:=1) (h:=2) (by decide) (by decide) 0 ∨
    I = fixedProperCluster (e:=1) (h:=2) (by decide) (by decide) 1 := by
  revert I
  decide

theorem actual_five_weight_one_remainders (Q : Equiv.Perm (CommonPoint 2))
    (I : ProperCluster 2) : freeClusterRemainder I (freeClearedCoefficient 1 Q) = 0 := by
  classical
  by_cases hc : clusterConsecutive Q I
  · rcases five_cluster_cases I with rfl | rfl | rfl | rfl | rfl
    · exact low_lower_weight_one_channel (e:=2) (h:=1) (by decide) (by decide)
        (by decide) (by decide) 0 Q hc
    · exact low_lower_weight_one_channel (e:=2) (h:=1) (by decide) (by decide)
        (by decide) (by decide) 1 Q hc
    · exact low_lower_weight_one_channel (e:=2) (h:=1) (by decide) (by decide)
        (by decide) (by decide) 2 Q hc
    · exact low_lower_weight_one_channel (e:=1) (h:=2) (by decide) (by decide)
        (by decide) (by decide) 0 Q hc
    · exact low_lower_weight_one_channel (e:=1) (h:=2) (by decide) (by decide)
        (by decide) (by decide) 1 Q hc
  · exact free_actual_nonconsecutive_remainder_zero 1 Q I hc

theorem actual_five_weight_one_polynomial_zero (Q : Equiv.Perm (CommonPoint 2)) :
    freeClearedCoefficient 1 Q = 0 :=
  free_negative_weight_zero_of_remainders_zero _ (freeClearedCoefficient_homogeneous 1 Q)
    (by decide) (actual_five_weight_one_remainders Q)

/-- All 24 genuine five-point Hamilton orders: actual weight one equals the
literal zero BG component on every regular total-zero complex table. -/
theorem actual_five_weight_one_regular_free (Q : Equiv.Perm (CommonPoint 2))
    (q : FreeParameter 2) (hD : eval q (freeDenominator 2) ≠ 0) :
    actualC1 (totalZeroTableMap 2 q) Q = rawBGCoefficient (totalZeroTableMap 2 q) Q 1 := by
  rw [show actualC1 (totalZeroTableMap 2 q) Q = actualCoefficient 1 (totalZeroTableMap 2 q) Q from rfl,
    actualCoefficient_totalZeroTable 1 Q q hD, actual_five_weight_one_polynomial_zero,
    map_zero, zero_div, rawBGCoefficient_one]

theorem actual_five_weight_one_regular_original (q : CommonParameter 2)
    (Q : Equiv.Perm (CommonPoint 2)) (htotal : (∑ ab : CommonPair 2, q ab) = 0)
    (hD : eval q (commonDenominator 2) ≠ 0) : actualC1 q Q = rawBGCoefficient q Q 1 := by
  let x : FreeParameter 2 := fun ab => q ab.val
  have he : totalZeroTableMap 2 x = q := totalZeroTableMap_exhausts q htotal
  have hx : eval x (freeDenominator 2) ≠ 0 := by
    rw [← totalSubstitution_commonDenominator, totalSubstitution_eval, he]
    exact hD
  simpa only [he] using actual_five_weight_one_regular_free Q x hx

theorem raw_BG_five_finite_seed (q : CommonParameter 2) :
    rawBGCoefficient q fiveHamilton 0 = 0 ∧ rawBGCoefficient q fiveHamilton 1 = 0 ∧
      rawBGCoefficient q fiveHamilton 2 = riemannZeta 2 := by
  have hw : integrandWord fiveHamilton = [2,4,1,3] := by decide
  have hd : domainWord 2 = [1,2,3,4] := by decide
  simp [rawBGCoefficient, rawBGPair, hw, hd, rawPhase,
    YMEYM.FivePointFiniteBG20261005.numer_2413]
  norm_num

theorem actual_five_finite_BG_cone (q : CommonParameter 2)
    (hq : q ∈ convergenceCone 2) (w : Fin 3) :
    actualCoefficient w q fiveHamilton = rawBGCoefficient q fiveHamilton w := by
  have ha := actual_five_finite_seed q hq
  have hb := raw_BG_five_finite_seed q
  fin_cases w
  · exact ha.1.trans hb.1.symm
  · exact ha.2.1.trans hb.2.1.symm
  · exact ha.2.2.trans hb.2.2.symm

/-- The literal 2413 finite seed also has zero actual-minus-BG polynomial,
including its zeta2 contact coefficient with the precise raw phase -1. -/
theorem actual_five_finite_BG_difference_zero (w : Fin 3) :
    actualBGDifference w fiveHamilton = 0 :=
  actual_BG_polynomial_zero_of_actual_cone w fiveHamilton
    (fun _q hq _ => actual_five_finite_BG_cone _ hq w)

theorem actual_five_finite_BG_regular_free (w : Fin 3) (q : FreeParameter 2)
    (hD : eval q (freeDenominator 2) ≠ 0) :
    actualCoefficient w (totalZeroTableMap 2 q) fiveHamilton =
      rawBGCoefficient (totalZeroTableMap 2 q) fiveHamilton w := by
  apply sub_eq_zero.mp
  rw [actual_BG_difference_quotient w fiveHamilton q hD,
    actual_five_finite_BG_difference_zero w, map_zero, zero_div]

theorem actual_five_finite_BG_regular_original (q : CommonParameter 2) (w : Fin 3)
    (htotal : (∑ ab : CommonPair 2, q ab) = 0)
    (hD : eval q (commonDenominator 2) ≠ 0) :
    actualCoefficient w q fiveHamilton = rawBGCoefficient q fiveHamilton w := by
  let x : FreeParameter 2 := fun ab => q ab.val
  have he : totalZeroTableMap 2 x = q := totalZeroTableMap_exhausts q htotal
  have hx : eval x (freeDenominator 2) ≠ 0 := by
    rw [← totalSubstitution_commonDenominator, totalSubstitution_eval, he]
    exact hD
  simpa only [he] using actual_five_finite_BG_regular_free w x hx

end YMEYM.ActualFivePointLowWeight20261008
end
