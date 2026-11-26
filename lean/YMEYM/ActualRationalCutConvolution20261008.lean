import YMEYM.ActualLowerPolynomialPullback20261008
import YMEYM.ActualChannelProductCoefficients20261008
import YMEYM.CutLowerConvergenceBridge20261008

/-! Genuine actual channel sewing extends from the nonempty positive relative
open cut domain to a literal polynomial remainder/divisibility identity in the
sole total-pair-zero ring. Every regular cut point then obeys the same actual
lower coefficient convolution, without a positivity assumption. -/
noncomputable section
namespace YMEYM.ActualRationalCutConvolution20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open MvPolynomial Set
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008 YMEYM.ActualPeriodPoleRemoval20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.FinitePairActualCoefficients20261008 YMEYM.ChannelOpenRemainder20261008
open YMEYM.LowerAtlasOrders20261008 YMEYM.LowerPairTables20261008
open YMEYM.LowerCompatibleChannels20261008 YMEYM.LowerPairDomains20261008
open YMEYM.CutPositiveWitness20261008 YMEYM.CutPositiveDomain20261008
open YMEYM.CutLowerConvergenceBridge20261008
open YMEYM.ActualLowerPolynomialPullback20261008 YMEYM.ActualChannelProductCoefficients20261008
open YMEYM.ActualChannelFaceAlgebra20261008 YMEYM.ActualNonconsecutiveChartCoefficients20261008

/-- Cross-multiplied difference using the genuine full lower denominator product. -/
def actualCutDifference {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (w : Fin 3) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (QE : Equiv.Perm (CommonPoint (e-1))) (QT : Equiv.Perm (CommonPoint (h-1))) :
    FreePolynomial (e+h-1) :=
  freeClearedCoefficient w Q * lowerDenominator he hh k -
    lowerClearedConvolution he hh k w QE QT * freeChannelComplement (fixedProperCluster he hh k)

/-- The accepted relative positive domain supplies the exact actual hypotheses,
including regularity of BOTH true lower common denominators. -/
theorem regularPositive_free_dictionary {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (x : CutParameter (fixedProperCluster he hh k))
    (hx : x ∈ regularCompatiblePositiveDomain (fixedProperCluster he hh k)) :
    fixedSigma he hh k (totalZeroTableMap (e+h-1) x.val) = 0 ∧
      (∀ J : ProperCluster (e+h-1), J ≠ fixedProperCluster he hh k →
        eval x.val (freeClusterSigma J) ≠ 0) ∧
      actualRemainingMellinPositive k (totalZeroTableMap (e+h-1) x.val) ∧
      eval (externalTableMap he hh k (totalZeroTableMap (e+h-1) x.val))
        (commonDenominator (e-1)) ≠ 0 ∧
      eval (internalTableMap he hh k (totalZeroTableMap (e+h-1) x.val))
        (commonDenominator (h-1)) ≠ 0 := by
  have hcut : fixedSigma he hh k (totalZeroTableMap (e+h-1) x.val) = 0 := by
    rw [YMEYM.CutLowerConvergenceBridge20261008.fixedSigma_clusterSigma,
      ← totalSubstitution_eval, totalSubstitution_clusterSigma]
    exact x.property
  have hreg := (complement_regular_iff_all_other (fixedProperCluster he hh k) x.val).mp hx.2
  have hreg' : ∀ J : ProperCluster (e+h-1), J ≠ fixedProperCluster he hh k →
      eval (totalZeroTableMap (e+h-1) x.val) (clusterSigma J) ≠ 0 := by
    intro J hJ
    rw [← totalSubstitution_eval, totalSubstitution_clusterSigma]
    exact hreg J hJ
  have hpos : ∀ J : ProperCluster (e+h-1), J ≠ fixedProperCluster he hh k →
      CutCompatible (fixedProperCluster he hh k) J →
      0 < (eval (totalZeroTableMap (e+h-1) x.val) (clusterSigma J)).re := by
    intro J hJ hc
    rw [← totalSubstitution_eval, totalSubstitution_clusterSigma]
    exact hx.1 J hJ hc
  have hl := lowerCommonDenominators_regular_on_cut he hh k _ hcut hreg'
  exact ⟨hcut, hreg, (remainingPositive_actual he hh k _).mp
    (strongerPositive_implies_actualRemaining he hh k _ hpos), hl⟩

/-- Actual integral-derived positive-cut equality forces the explicit remainder
for every weight. No rational sewing identity is an input. -/
theorem actual_channel_convolution_remainder {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (w : Fin 3) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    freeClusterRemainder (fixedProperCluster he hh k)
      (actualCutDifference he hh k w Q (fixedExternalOrder he hh k Q lo hi hlohi hmem)
        (fixedInternalOrder he hh k Q lo hi hlohi hmem)) = 0 := by
  let I := fixedProperCluster he hh k
  let U := regularCompatiblePositiveDomain I
  have hU := regularCompatiblePositiveDomain_open_nonempty I
  unfold actualCutDifference
  apply actualChannel_crossDifference_remainder_of_open w Q I
    (lowerClearedConvolution he hh k w (fixedExternalOrder he hh k Q lo hi hlohi hmem)
      (fixedInternalOrder he hh k Q lo hi hlohi hmem)) (lowerDenominator he hh k)
    U hU.1 hU.2
  · intro x hx
    have hd := regularPositive_free_dictionary he hh k x hx
    exact ⟨hx.2, by rw [lowerDenominator_eval]; exact mul_ne_zero hd.2.2.2.1 hd.2.2.2.2⟩
  · intro x hx
    have hd := regularPositive_free_dictionary he hh k x hx
    have hconv := actual_channel_fraction_lower_convolution he hh k Q lo hi hlohi hmem
      x.val x.property hd.2.1 hd.2.2.1
    rw [← lowerActualConvolution_quotient he hh k w _ _ x.val hd.2.2.2.1 hd.2.2.2.2]
    fin_cases w
    · exact hconv.1
    · exact hconv.2.1
    · exact hconv.2.2

/-- Rational-function cut equality is recorded as exact sigma_I divisibility in
the accepted free ring isomorphic to the sole total-pair-zero coordinate ring. -/
theorem actual_channel_convolution_divisible {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (w : Fin 3) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi) :
    freeClusterSigma (fixedProperCluster he hh k) ∣
      actualCutDifference he hh k w Q (fixedExternalOrder he hh k Q lo hi hlohi hmem)
        (fixedInternalOrder he hh k Q lo hi hlohi hmem) :=
  (freeClusterSigma_dvd_iff_remainder_zero _ _).mpr
    (actual_channel_convolution_remainder he hh k w Q lo hi hlohi hmem)

/-- Every regular cut point: only the actual cut and the displayed three
nonvanishing denominators remain. Positivity is absent from this conclusion. -/
theorem actual_channel_convolution_regular_cut {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (w : Fin 3) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : FreeParameter (e+h-1))
    (hcut : eval q (freeClusterSigma (fixedProperCluster he hh k)) = 0)
    (hupper : eval q (freeChannelComplement (fixedProperCluster he hh k)) ≠ 0)
    (hE : eval (externalTableMap he hh k (totalZeroTableMap (e+h-1) q))
      (commonDenominator (e-1)) ≠ 0)
    (hT : eval (internalTableMap he hh k (totalZeroTableMap (e+h-1) q))
      (commonDenominator (h-1)) ≠ 0) :
    actualChannelFraction w Q (fixedProperCluster he hh k) q =
      lowerActualConvolution w (externalTableMap he hh k (totalZeroTableMap (e+h-1) q))
        (internalTableMap he hh k (totalZeroTableMap (e+h-1) q))
        (fixedExternalOrder he hh k Q lo hi hlohi hmem) (fixedInternalOrder he hh k Q lo hi hlohi hmem) := by
  obtain ⟨R, hR⟩ := actual_channel_convolution_divisible he hh k w Q lo hi hlohi hmem
  have hz : eval q (actualCutDifference he hh k w Q
      (fixedExternalOrder he hh k Q lo hi hlohi hmem)
      (fixedInternalOrder he hh k Q lo hi hlohi hmem)) = 0 := by
    rw [hR, map_mul, hcut, zero_mul]
  rw [lowerActualConvolution_quotient he hh k w _ _ q hE hT]
  unfold actualChannelFraction
  apply (div_eq_div_iff hupper (by rw [lowerDenominator_eval]; exact mul_ne_zero hE hT)).mpr
  exact sub_eq_zero.mp (by simpa only [actualCutDifference, map_sub, map_mul] using hz)

/-- Upper complement regularity automatically implies both TRUE lower products
regular, via actual interval lifts. This adds no hidden positivity condition. -/
theorem actual_channel_convolution_of_upper_regular {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (w : Fin 3) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : FreeParameter (e+h-1))
    (hcut : eval q (freeClusterSigma (fixedProperCluster he hh k)) = 0)
    (hupper : eval q (freeChannelComplement (fixedProperCluster he hh k)) ≠ 0) :
    actualChannelFraction w Q (fixedProperCluster he hh k) q =
      lowerActualConvolution w (externalTableMap he hh k (totalZeroTableMap (e+h-1) q))
        (internalTableMap he hh k (totalZeroTableMap (e+h-1) q))
        (fixedExternalOrder he hh k Q lo hi hlohi hmem) (fixedInternalOrder he hh k Q lo hi hlohi hmem) := by
  have hcut' : fixedSigma he hh k (totalZeroTableMap (e+h-1) q) = 0 := by
    rw [YMEYM.CutLowerConvergenceBridge20261008.fixedSigma_clusterSigma,
      ← totalSubstitution_eval, totalSubstitution_clusterSigma]
    exact hcut
  have hreg : ∀ J : ProperCluster (e+h-1), J ≠ fixedProperCluster he hh k →
      eval (totalZeroTableMap (e+h-1) q) (clusterSigma J) ≠ 0 := by
    intro J hJ
    rw [← totalSubstitution_eval, totalSubstitution_clusterSigma]
    exact (complement_regular_iff_all_other _ q).mp hupper J hJ
  have hl := lowerCommonDenominators_regular_on_cut he hh k _ hcut' hreg
  exact actual_channel_convolution_regular_cut he hh k w Q lo hi hlohi hmem q hcut hupper hl.1 hl.2

/-- The three literal coefficients, including the full C1E*C1T contribution. -/
theorem actual_channel_fraction_lower_convolution_all_regular {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (q : FreeParameter (e+h-1))
    (hcut : eval q (freeClusterSigma (fixedProperCluster he hh k)) = 0)
    (hupper : eval q (freeChannelComplement (fixedProperCluster he hh k)) ≠ 0) :
    let sE := externalTableMap he hh k (totalZeroTableMap (e+h-1) q)
    let sT := internalTableMap he hh k (totalZeroTableMap (e+h-1) q)
    let QE := fixedExternalOrder he hh k Q lo hi hlohi hmem
    let QT := fixedInternalOrder he hh k Q lo hi hlohi hmem
    actualChannelFraction (0 : Fin 3) Q (fixedProperCluster he hh k) q = actualC0 sE QE * actualC0 sT QT ∧
    actualChannelFraction (1 : Fin 3) Q (fixedProperCluster he hh k) q =
      actualC0 sE QE * actualC1 sT QT + actualC1 sE QE * actualC0 sT QT ∧
    actualChannelFraction (2 : Fin 3) Q (fixedProperCluster he hh k) q =
      actualC0 sE QE * actualC2 sT QT + actualC1 sE QE * actualC1 sT QT + actualC2 sE QE * actualC0 sT QT :=
  ⟨actual_channel_convolution_of_upper_regular he hh k 0 Q lo hi hlohi hmem q hcut hupper,
    actual_channel_convolution_of_upper_regular he hh k 1 Q lo hi hlohi hmem q hcut hupper,
    actual_channel_convolution_of_upper_regular he hh k 2 Q lo hi hlohi hmem q hcut hupper⟩

/-- Free coordinates encode the identical ambient original-table channel fraction. -/
theorem actualChannelFraction_totalZeroTable {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m) (q : FreeParameter m) :
    actualChannelFraction w Q I q = ambientChannelFraction w Q I (totalZeroTableMap m q) := by
  unfold actualChannelFraction ambientChannelFraction
  rw [freeClearedCoefficient, totalSubstitution_eval,
    ← originalChannelComplement_substitution I, totalSubstitution_eval]
  rfl

/-- The same regular cut identity stated on the ORIGINAL finite pair table,
with exactly its total-pair-zero relation and unchanged genuine lower tables. -/
theorem ambient_channel_convolution_original_regular {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (w : Fin 3) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (s : CommonParameter (e+h-1)) (htotal : (∑ ab : CommonPair (e+h-1), s ab) = 0)
    (hcut : fixedSigma he hh k s = 0)
    (hupper : eval s (channelComplement (fixedProperCluster he hh k)) ≠ 0) :
    ambientChannelFraction w Q (fixedProperCluster he hh k) s =
      lowerActualConvolution w (externalTableMap he hh k s) (internalTableMap he hh k s)
        (fixedExternalOrder he hh k Q lo hi hlohi hmem) (fixedInternalOrder he hh k Q lo hi hlohi hmem) := by
  let q : FreeParameter (e+h-1) := fun ab => s ab.val
  have hs : totalZeroTableMap (e+h-1) q = s := totalZeroTableMap_exhausts s htotal
  have hcut' : eval q (freeClusterSigma (fixedProperCluster he hh k)) = 0 := by
    rw [← totalSubstitution_clusterSigma, totalSubstitution_eval, hs,
      ← YMEYM.CutLowerConvergenceBridge20261008.fixedSigma_clusterSigma]
    exact hcut
  have hD : eval q (freeChannelComplement (fixedProperCluster he hh k)) =
      eval s (channelComplement (fixedProperCluster he hh k)) := by
    rw [← originalChannelComplement_substitution, totalSubstitution_eval, hs]
    rfl
  have hc := actual_channel_convolution_of_upper_regular he hh k w Q lo hi hlohi hmem q hcut'
    (by rw [hD]; exact hupper)
  rwa [actualChannelFraction_totalZeroTable, hs] at hc

/-- Direct accepted nonconsecutive numerator divisibility gives zero on every
regular cut, with no remaining positivity hypothesis. -/
theorem actual_channel_fraction_nonconsecutive_regular {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m) (hn : ¬ clusterConsecutive Q I)
    (q : FreeParameter m) (hcut : eval q (freeClusterSigma I) = 0)
    (hupper : eval q (freeChannelComplement I) ≠ 0) : actualChannelFraction w Q I q = 0 := by
  obtain ⟨R, hR⟩ := (freeClusterSigma_dvd_iff_remainder_zero I _).mpr
    (free_actual_nonconsecutive_remainder_zero w Q I hn)
  unfold actualChannelFraction
  apply (div_eq_iff hupper).mpr
  rw [hR, map_mul, hcut, zero_mul, zero_mul]
end YMEYM.ActualRationalCutConvolution20261008
end