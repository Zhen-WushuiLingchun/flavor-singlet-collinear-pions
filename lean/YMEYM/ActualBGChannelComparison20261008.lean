import YMEYM.ActualBGContactUniqueness20261008
import YMEYM.ActualRationalCutConvolution20261008

/-! Direct first-difference channel interfaces. Actual convolution is already
derived from the original integral. The remaining BG comparison is displayed as
a finite polynomial remainder, or as equality on a nonempty regular relative
open cut set. No arbitrary-interior BG factorization is assumed proved here. -/
noncomputable section
namespace YMEYM.ActualBGChannelComparison20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open MvPolynomial Set
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.FinitePairActualCoefficients20261008 YMEYM.ChannelOpenRemainder20261008
open YMEYM.ActualNonconsecutiveChartCoefficients20261008
open YMEYM.LowerAtlasOrders20261008 YMEYM.LowerCompatibleChannels20261008
open YMEYM.LowerPairTables20261008 YMEYM.CutPositiveDomain20261008
open YMEYM.ActualLowerPolynomialPullback20261008 YMEYM.ActualRationalCutConvolution20261008
open YMEYM.BGCommonDenominator20261008 YMEYM.ActualBGContactUniqueness20261008

/-- Literal BG numerator over the actual upper channel complement. This is an
algebraic channel fraction; no separate analytic-residue identification is asserted. -/
def bgChannelFraction {m : ℕ} (w : Fin 3) (Q : Equiv.Perm (CommonPoint m))
    (I : ProperCluster m) (q : FreeParameter m) : ℂ :=
  eval q (freeBGNumerator Q w) / eval q (freeChannelComplement I)

theorem actual_BG_channel_first_difference {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m) (q : FreeParameter m) :
    actualChannelFraction w Q I q - bgChannelFraction w Q I q =
      eval q (actualBGDifference w Q) / eval q (freeChannelComplement I) := by
  rw [actualChannelFraction, bgChannelFraction, actualBGDifference, map_sub, sub_div]

/-- True lower denominators and true lower actual coefficients, preserving
all weights and the full first-order cross term of the frozen convolution. -/
def bgActualLowerFirstDifference {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (w : Fin 3) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (QE : Equiv.Perm (CommonPoint (e-1))) (QT : Equiv.Perm (CommonPoint (h-1))) :
    FreePolynomial (e+h-1) :=
  freeBGNumerator Q w * lowerDenominator he hh k -
    lowerClearedConvolution he hh k w QE QT * freeChannelComplement (fixedProperCluster he hh k)

/-- Actual regular positive cut points prove that the TRUE lower denominator
has no upper channel factor. This regularity is derived, not an added hypothesis. -/
theorem lowerDenominator_not_divisible_channel {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) :
    ¬ freeClusterSigma (fixedProperCluster he hh k) ∣ lowerDenominator he hh k := by
  obtain ⟨x, hx⟩ := (regularCompatiblePositiveDomain_open_nonempty (fixedProperCluster he hh k)).2
  have hd := regularPositive_free_dictionary he hh k x hx
  have hn : eval x.val (lowerDenominator he hh k) ≠ 0 := by
    rw [lowerDenominator_eval]
    exact mul_ne_zero hd.2.2.2.1 hd.2.2.2.2
  rintro ⟨R, hR⟩
  apply hn
  rw [hR, map_mul]
  have hz : eval x.val (freeClusterSigma (fixedProperCluster he hh k)) = 0 := x.property
  rw [hz, zero_mul]

/-- The sole missing local BG input is the displayed first-difference remainder.
Subtracting the already proved actual convolution and cancelling the derived
regular lower product gives the upper actual-minus-BG remainder. -/
theorem actual_BG_remainder_of_lower_first_difference {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint (e+h-1))) (lo hi : CommonPoint (e+h-1))
    (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (hBG : freeClusterRemainder (fixedProperCluster he hh k)
      (bgActualLowerFirstDifference he hh k w Q
        (fixedExternalOrder he hh k Q lo hi hlohi hmem)
        (fixedInternalOrder he hh k Q lo hi hlohi hmem)) = 0) :
    freeClusterRemainder (fixedProperCluster he hh k) (actualBGDifference w Q) = 0 := by
  have ha := actual_channel_convolution_divisible he hh k w Q lo hi hlohi hmem
  have hb := (freeClusterSigma_dvd_iff_remainder_zero _ _).mpr hBG
  have hf := dvd_sub ha hb
  have hid : actualCutDifference he hh k w Q
      (fixedExternalOrder he hh k Q lo hi hlohi hmem)
      (fixedInternalOrder he hh k Q lo hi hlohi hmem) -
      bgActualLowerFirstDifference he hh k w Q
        (fixedExternalOrder he hh k Q lo hi hlohi hmem)
        (fixedInternalOrder he hh k Q lo hi hlohi hmem) =
      actualBGDifference w Q * lowerDenominator he hh k := by
    rw [actualCutDifference, bgActualLowerFirstDifference, actualBGDifference,
      sub_sub_sub_cancel_right, sub_mul]
  rw [hid] at hf
  apply (freeClusterSigma_dvd_iff_remainder_zero _ _).mp
  exact ((freeClusterSigma_prime _).dvd_or_dvd hf).resolve_right
    (lowerDenominator_not_divisible_channel he hh k)

/-- Equality with the already integral-derived actual lower convolution on any
nonempty regular relative open cut set supplies exactly the missing BG factor. -/
theorem bg_lower_first_difference_of_relative_open {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (QE : Equiv.Perm (CommonPoint (e-1))) (QT : Equiv.Perm (CommonPoint (h-1)))
    (U : Set (CutPoint (freeClusterIndicator (fixedProperCluster he hh k))))
    (hU : IsOpen U) (hne : U.Nonempty)
    (hreg : ∀ x ∈ U, eval x.val (freeChannelComplement (fixedProperCluster he hh k)) ≠ 0 ∧
      eval (externalTableMap he hh k (totalZeroTableMap (e+h-1) x.val))
        (YMEYM.ActualClusterDivisors20261008.commonDenominator (e-1)) ≠ 0 ∧
      eval (internalTableMap he hh k (totalZeroTableMap (e+h-1) x.val))
        (YMEYM.ActualClusterDivisors20261008.commonDenominator (h-1)) ≠ 0)
    (hBG : ∀ x ∈ U, bgChannelFraction w Q (fixedProperCluster he hh k) x.val =
      lowerActualConvolution w (externalTableMap he hh k (totalZeroTableMap (e+h-1) x.val))
        (internalTableMap he hh k (totalZeroTableMap (e+h-1) x.val)) QE QT) :
    freeClusterRemainder (fixedProperCluster he hh k)
      (bgActualLowerFirstDifference he hh k w Q QE QT) = 0 := by
  apply rationalDifference_remainder_zero_of_open _ _
    (by rw [freeClusterIndicator_anchor]; exact one_ne_zero)
    (freeBGNumerator Q w) (freeChannelComplement (fixedProperCluster he hh k))
    (lowerClearedConvolution he hh k w QE QT) (lowerDenominator he hh k) U hU hne
  · intro x hx
    exact ⟨(hreg x hx).1, by rw [lowerDenominator_eval]; exact mul_ne_zero (hreg x hx).2.1 (hreg x hx).2.2⟩
  · intro x hx
    rw [← lowerActualConvolution_quotient he hh k w QE QT x.val (hreg x hx).2.1 (hreg x hx).2.2]
    exact hBG x hx

/-- A direct same-complement local match is also an exact finite remainder input. -/
theorem actual_BG_remainder_of_relative_open {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m)
    (U : Set (CutPoint (freeClusterIndicator I))) (hU : IsOpen U) (hne : U.Nonempty)
    (hreg : ∀ x ∈ U, eval x.val (freeChannelComplement I) ≠ 0)
    (hBG : ∀ x ∈ U, actualChannelFraction w Q I x.val = bgChannelFraction w Q I x.val) :
    freeClusterRemainder I (actualBGDifference w Q) = 0 :=
  actualChannel_sameDenominator_remainder_of_open w Q I (freeBGNumerator Q w) U hU hne hreg hBG

/-- The actual side already vanishes in nonconsecutive channels; only the
literal BG remainder remains to be supplied by its separate support proof. -/
theorem actual_BG_nonconsecutive_remainder {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m) (hn : ¬ clusterConsecutive Q I)
    (hBG : freeClusterRemainder I (freeBGNumerator Q w) = 0) :
    freeClusterRemainder I (actualBGDifference w Q) = 0 := by
  simp only [actualBGDifference, freeClusterRemainder, map_sub]
  change freeClusterRemainder I (freeClearedCoefficient w Q) -
    freeClusterRemainder I (freeBGNumerator Q w) = 0
  rw [free_actual_nonconsecutive_remainder_zero w Q I hn, hBG, sub_zero]

end YMEYM.ActualBGChannelComparison20261008
end
