import YMEYM.ProperClusterInduction20261008
import YMEYM.CutSubsetRegularity20261008

/-! Strong induction for the literal actual coefficient/BG comparison. The
only external mathematical input is the displayed literal BG cut convolution
and nonconsecutive support. They are deliberately conditional until the
parallel BG cut sources are frozen and bound to this interface. No actual
all-n comparison, contact shape or physics sewing is an interface premise. -/
noncomputable section
namespace YMEYM.ConditionalActualBGInduction20261008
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
open YMEYM.ActualBGContactUniqueness20261008 YMEYM.ActualBGChannelComparison20261008
open YMEYM.ActualBGOpenExtension20261008 YMEYM.BGCommonDenominator20261008
open YMEYM.BGRawPhase20261008 YMEYM.HamiltonIntervalCriterion20261005
open YMEYM.LowerPairTables20261008 YMEYM.LowerCompatibleChannels20261008
open YMEYM.LowerAtlasOrders20261008 YMEYM.CutPositiveDomain20261008
open YMEYM.CutSubsetRegularity20261008 YMEYM.ActualLowerPolynomialPullback20261008
open YMEYM.ActualRationalCutConvolution20261008 YMEYM.ActualBGLowPointEquality20261008
open YMEYM.ActualNonconsecutiveChartCoefficients20261008
open YMEYM.ActualFivePointBGEquality20261008 YMEYM.FivePointFamilyContact20261008
open YMEYM.ProperClusterInduction20261008

/-- Literal lower root-amputated BG values in the original q convention;
the first-order cross term is retained exactly. -/
def literalLowerBGConvolution {e h : ℕ} (w : Fin 3) (sE : CommonParameter (e-1))
    (sT : CommonParameter (h-1)) (QE : Equiv.Perm (CommonPoint (e-1)))
    (QT : Equiv.Perm (CommonPoint (h-1))) : ℂ :=
  match w.val with
  | 0 => rawBGCoefficient sE QE 0 * rawBGCoefficient sT QT 0
  | 1 => rawBGCoefficient sE QE 0 * rawBGCoefficient sT QT 1 +
      rawBGCoefficient sE QE 1 * rawBGCoefficient sT QT 0
  | _ => rawBGCoefficient sE QE 0 * rawBGCoefficient sT QT 2 +
      rawBGCoefficient sE QE 1 * rawBGCoefficient sT QT 1 +
      rawBGCoefficient sE QE 2 * rawBGCoefficient sT QT 0

/-- Pure BG input. The regular domain is the proved nonempty relative-open
all-other-subset domain, not a physical kinematic assumption. -/
def LiteralBGLocalCutInput : Prop :=
  (∀ (m : ℕ) (w : Fin 3) (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m),
    ¬ clusterConsecutive Q I → freeClusterRemainder I (freeBGNumerator Q w) = 0) ∧
  (∀ (e h : ℕ) (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) (w : Fin 3)
      (Q : Equiv.Perm (CommonPoint (e+h-1))) (lo hi : CommonPoint (e+h-1))
      (hlohi : lo ≤ hi)
      (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
      (x : CutParameter (fixedProperCluster he hh k)),
    x ∈ subsetRegularCutDomain (fixedProperCluster he hh k) →
    bgChannelFraction w Q (fixedProperCluster he hh k) x.val =
      literalLowerBGConvolution w
        (externalTableMap he hh k (totalZeroTableMap (e+h-1) x.val))
        (internalTableMap he hh k (totalZeroTableMap (e+h-1) x.val))
        (fixedExternalOrder he hh k Q lo hi hlohi hmem)
        (fixedInternalOrder he hh k Q lo hi hlohi hmem))

def RegularActualBGComparison (m : ℕ) : Prop :=
  ∀ (s : CommonParameter m) (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3),
    (∑ ab : CommonPair m, s ab) = 0 → eval s (commonDenominator m) ≠ 0 →
      actualCoefficient w s Q = rawBGCoefficient s Q w

theorem regular_comparison_of_difference_zero {m : ℕ}
    (hz : ∀ (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3), actualBGDifference w Q = 0) :
    RegularActualBGComparison m := by
  intro s Q w htotal hD
  let x : FreeParameter m := fun ab => s ab.val
  have he : totalZeroTableMap m x = s := totalZeroTableMap_exhausts s htotal
  have hx : eval x (freeDenominator m) ≠ 0 := by
    rw [← totalSubstitution_commonDenominator, totalSubstitution_eval, he]
    exact hD
  apply sub_eq_zero.mp
  rw [← he, actual_BG_difference_quotient w Q x hx, hz Q w, map_zero, zero_div]

theorem lowerActualConvolution_eq_literal_BG {e h : ℕ} (w : Fin 3)
    (sE : CommonParameter (e-1)) (sT : CommonParameter (h-1))
    (QE : Equiv.Perm (CommonPoint (e-1))) (QT : Equiv.Perm (CommonPoint (h-1)))
    (hE : ∀ w : Fin 3, actualCoefficient w sE QE = rawBGCoefficient sE QE w)
    (hT : ∀ w : Fin 3, actualCoefficient w sT QT = rawBGCoefficient sT QT w) :
    lowerActualConvolution w sE sT QE QT = literalLowerBGConvolution w sE sT QE QT := by
  have e0 : actualC0 sE QE = rawBGCoefficient sE QE 0 := hE 0
  have e1 : actualC1 sE QE = rawBGCoefficient sE QE 1 := hE 1
  have e2 : actualC2 sE QE = rawBGCoefficient sE QE 2 := hE 2
  have t0 : actualC0 sT QT = rawBGCoefficient sT QT 0 := hT 0
  have t1 : actualC1 sT QT = rawBGCoefficient sT QT 1 := hT 1
  have t2 : actualC2 sT QT = rawBGCoefficient sT QT 2 := hT 2
  fin_cases w
  · change actualC0 sE QE * actualC0 sT QT = _
    rw [e0,t0]
    rfl
  · change actualC0 sE QE * actualC1 sT QT + actualC1 sE QE * actualC0 sT QT = _
    rw [e0,t1,e1,t0]
    rfl
  · change actualC0 sE QE * actualC2 sT QT + actualC1 sE QE * actualC1 sT QT +
      actualC2 sE QE * actualC0 sT QT = _
    rw [e0,t2,e1,t1,e2,t0]
    rfl

/-- Actual integral convolution plus lower comparisons turn the literal BG
cut input into a proved original actual-minus-BG polynomial remainder. -/
theorem fixed_cut_difference_remainder_of_lower_comparisons
    (hBG : LiteralBGLocalCutInput) {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (w : Fin 3) (Q : Equiv.Perm (CommonPoint (e+h-1)))
    (lo hi : CommonPoint (e+h-1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (hE : RegularActualBGComparison (e-1)) (hT : RegularActualBGComparison (h-1)) :
    freeClusterRemainder (fixedProperCluster he hh k) (actualBGDifference w Q) = 0 := by
  let I := fixedProperCluster he hh k
  let U := regularCompatiblePositiveDomain I ∩ subsetRegularCutDomain I
  have hU := positiveCut_inter_subset_regular_open_nonempty I
  apply actual_BG_remainder_of_relative_open w Q I U hU.1 hU.2
    (fun _x hx => hx.1.2)
  intro x hx
  have hd := regularPositive_free_dictionary he hh k x hx.1
  have htE : (∑ ab, externalTableMap he hh k (totalZeroTableMap (e+h-1) x.val) ab) = 0 := by
    rw [externalTable_total, totalZeroTableMap_sum, hd.1, sub_self]
  have htT : (∑ ab, internalTableMap he hh k (totalZeroTableMap (e+h-1) x.val) ab) = 0 := by
    rw [internalTable_sum, hd.1]
  have hl := lowerActualConvolution_eq_literal_BG w
    (externalTableMap he hh k (totalZeroTableMap (e+h-1) x.val))
    (internalTableMap he hh k (totalZeroTableMap (e+h-1) x.val))
    (fixedExternalOrder he hh k Q lo hi hlohi hmem)
    (fixedInternalOrder he hh k Q lo hi hlohi hmem)
    (fun w => hE _ _ w htE hd.2.2.2.1) (fun w => hT _ _ w htT hd.2.2.2.2)
  exact (actual_channel_convolution_of_upper_regular he hh k w Q lo hi hlohi hmem
    x.val x.property hx.1.2).trans (hl.trans (hBG.2 e h he hh k w Q lo hi hlohi hmem x hx.2).symm)

theorem all_cut_difference_remainders_of_lower_comparisons
    (hBG : LiteralBGLocalCutInput) {m : ℕ}
    (hIH : ∀ l < m, RegularActualBGComparison l)
    (w : Fin 3) (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m) :
    freeClusterRemainder I (actualBGDifference w Q) = 0 := by
  classical
  by_cases hc : clusterConsecutive Q I
  · obtain ⟨e,h,he,hh,k,hm,heq,helt,hhlt⟩ := proper_cluster_fixed_cut_parameters I
    subst m
    change fixedProperCluster he hh k = I at heq
    subst I
    obtain ⟨lo,hi,hlohi,hmem⟩ := hc
    have hmem' : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi := by
      simpa only [fixedProperCluster_points] using hmem
    exact fixed_cut_difference_remainder_of_lower_comparisons hBG he hh k w Q lo hi hlohi
      hmem' (hIH (e-1) helt) (hIH (h-1) hhlt)
  · exact actual_BG_nonconsecutive_remainder w Q I hc (hBG.1 m w Q I hc)

/-- Conditional all-n polynomial comparison. The only input is the precise
literal BG local cut statement above; all actual lower seeds, m2 contact
independence/BCJ/U1 and every m>=3 negative-degree argument are proved. -/
theorem actual_BG_all_dimensions_difference_zero (hBG : LiteralBGLocalCutInput)
    (m : ℕ) (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) : actualBGDifference w Q = 0 := by
  induction m using Nat.strong_induction_on generalizing w with
  | h m ih =>
    by_cases hm0 : m=0
    · subst m
      exact actual_BG_polynomial_zero_of_actual_cone w Q
        (fun x _hcone _hD => actual_three_BG_equality (totalZeroTableMap 0 x) Q w)
    by_cases hm1 : m=1
    · subst m
      exact actual_four_BG_difference_zero Q w
    have hIH : ∀ l < m, RegularActualBGComparison l := fun l hl =>
      regular_comparison_of_difference_zero (fun Q w => ih l hl Q w)
    have hrem : ∀ (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) (I : ProperCluster m),
        freeClusterRemainder I (actualBGDifference w Q) = 0 :=
      fun Q w I => all_cut_difference_remainders_of_lower_comparisons hBG hIH w Q I
    by_cases hm2 : m=2
    · subst m
      fin_cases w
      · exact actual_BG_negative_weight_polynomial 0 Q (by decide) (hrem Q 0)
      · exact actual_BG_negative_weight_polynomial 1 Q (by decide) (hrem Q 1)
      · exact actual_five_weight_two_difference_zero (fun Q I => hrem Q 2 I) Q
    · exact actual_BG_negative_weight_polynomial w Q
        (higher_dimension_weights_negative (by omega) w) (hrem Q w)

theorem actual_BG_all_dimensions_regular_original (hBG : LiteralBGLocalCutInput)
    (m : ℕ) : RegularActualBGComparison m :=
  regular_comparison_of_difference_zero (actual_BG_all_dimensions_difference_zero hBG m)

end YMEYM.ConditionalActualBGInduction20261008
end
