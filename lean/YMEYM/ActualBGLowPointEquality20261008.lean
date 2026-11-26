import YMEYM.BGLowPointLiteralEvaluation20261008
import YMEYM.ActualBGOpenExtension20261008

/-! Closed original-period/BG seeds. Actual three- and four-point coefficients
are matched to literal finite BG evaluations for every genuine Hamilton order,
then the proved complex polynomial extension removes the original cone restriction
at every regular total-pair-zero table. No seed equality is a theorem hypothesis. -/
noncomputable section
namespace YMEYM.ActualBGLowPointEquality20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007 YMEYM.ActualPeriodPoleRemoval20261008
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.BGCommonPairDictionary20261008 YMEYM.BGRawPhase20261008
open YMEYM.BGLowPointLiteralEvaluation20261008
open YMEYM.LowPointIntegralDictionary20261008 YMEYM.LowPointCoefficientSeeds20261008
open YMEYM.ActualBGContactUniqueness20261008 YMEYM.ActualBGOpenExtension20261008

theorem integrandWord_three_values (Q : Equiv.Perm (CommonPoint 0)) :
    integrandWord Q = [(Q 0).val+1, (Q 1).val+1] := by
  simp [integrandWord, finiteLabel, List.ofFn_succ]

/-- No regularity or total-zero input is needed for the literal two-letter root. -/
theorem raw_BG_three (q : CommonParameter 0) (Q : Equiv.Perm (CommonPoint 0)) :
    rawBGCoefficient q Q 0 = threeOrientation Q ∧
      rawBGCoefficient q Q 1 = 0 ∧ rawBGCoefficient q Q 2 = 0 := by
  have hw := integrandWord_three_values Q
  have hn : Q 0 ≠ Q 1 := Q.injective.ne (by decide)
  generalize he0 : Q 0 = i at *
  generalize he1 : Q 1 = j at *
  fin_cases i <;> fin_cases j <;>
    simp_all [threeOrientation, rawBGCoefficient, rawBGPair, domainWord_three,
      rawPhase_three, literal_numer_three_forward, literal_numer_three_reverse]

/-- All three literal coefficient weights and both three-point orders, on EVERY table. -/
theorem actual_three_BG_equality (q : CommonParameter 0)
    (Q : Equiv.Perm (CommonPoint 0)) (w : Fin 3) :
    actualCoefficient w q Q = rawBGCoefficient q Q w := by
  have ha := actual_three_coefficients q Q
  have hb := raw_BG_three q Q
  fin_cases w
  · exact ha.1.trans hb.1.symm
  · exact ha.2.1.trans hb.2.1.symm
  · exact ha.2.2.trans hb.2.2.symm

/-- Genuine beta-integral seeds plus direct BG recursion evaluations, all six
Hamilton words. This proves, rather than assumes, the cone seed equality. -/
theorem actual_four_BG_cone_equality (q : CommonParameter 1)
    (Q : Equiv.Perm (CommonPoint 1)) (hq : q ∈ convergenceCone 1) (w : Fin 3) :
    actualCoefficient w q Q = rawBGCoefficient q Q w := by
  rcases fourWord_classes Q with hQ | hQ | hQ
  · have ha := actual_four_same_seed q Q hq hQ
    have hb := raw_BG_four_same q Q hQ
    fin_cases w
    · exact ha.1.trans hb.1.symm
    · exact ha.2.1.trans hb.2.1.symm
    · exact ha.2.2.trans hb.2.2.symm
  · have ha := actual_four_s_seed q Q hq hQ
    have hb := raw_BG_four_s q Q hQ
    fin_cases w
    · exact ha.1.trans hb.1.symm
    · exact ha.2.1.trans hb.2.1.symm
    · exact ha.2.2.trans hb.2.2.symm
  · have ha := actual_four_t_seed q Q hq hQ
    have hb := raw_BG_four_t q Q hQ
    fin_cases w
    · exact ha.1.trans hb.1.symm
    · exact ha.2.1.trans hb.2.1.symm
    · exact ha.2.2.trans hb.2.2.symm

/-- The actual four-point difference polynomial is exactly zero in the sole
total-pair-zero ring, uniformly for each Hamilton order and each weight. -/
theorem actual_four_BG_difference_zero (Q : Equiv.Perm (CommonPoint 1)) (w : Fin 3) :
    actualBGDifference w Q = 0 :=
  actual_BG_polynomial_zero_of_actual_cone w Q
    (fun _q hq _ => actual_four_BG_cone_equality _ Q hq w)

/-- Unconditional seed equality on EVERY regular complex total-zero table.
Only the true proper-channel denominator is excluded; the root mass is zero. -/
theorem actual_four_BG_regular_free (Q : Equiv.Perm (CommonPoint 1)) (w : Fin 3)
    (q : FreeParameter 1) (hq : eval q (freeDenominator 1) ≠ 0) :
    actualCoefficient w (totalZeroTableMap 1 q) Q = rawBGCoefficient (totalZeroTableMap 1 q) Q w := by
  apply sub_eq_zero.mp
  rw [actual_BG_difference_quotient w Q q hq, actual_four_BG_difference_zero Q w, map_zero, zero_div]

/-- The original actual objects, with only the specified total-pair-zero relation. -/
theorem actual_four_BG_regular_original (q : CommonParameter 1)
    (Q : Equiv.Perm (CommonPoint 1)) (w : Fin 3)
    (htotal : (∑ ab : CommonPair 1, q ab) = 0)
    (hq : eval q (commonDenominator 1) ≠ 0) : actualCoefficient w q Q = rawBGCoefficient q Q w := by
  let x : FreeParameter 1 := fun ab => q ab.val
  have he : totalZeroTableMap 1 x = q := totalZeroTableMap_exhausts q htotal
  have hx : eval x (freeDenominator 1) ≠ 0 := by
    rw [← totalSubstitution_commonDenominator, totalSubstitution_eval, he]
    exact hq
  simpa only [he] using actual_four_BG_regular_free Q w x hx

/-- All literal weights of the actual three-point seed, in original coefficient names. -/
theorem actual_three_BG_coefficients (q : CommonParameter 0)
    (Q : Equiv.Perm (CommonPoint 0)) :
    actualC0 q Q = rawBGCoefficient q Q 0 ∧ actualC1 q Q = rawBGCoefficient q Q 1 ∧
      actualC2 q Q = rawBGCoefficient q Q 2 :=
  ⟨actual_three_BG_equality q Q 0, actual_three_BG_equality q Q 1, actual_three_BG_equality q Q 2⟩

theorem actual_four_BG_coefficients (q : CommonParameter 1)
    (Q : Equiv.Perm (CommonPoint 1)) (htotal : (∑ ab : CommonPair 1, q ab) = 0)
    (hq : eval q (commonDenominator 1) ≠ 0) :
    actualC0 q Q = rawBGCoefficient q Q 0 ∧ actualC1 q Q = rawBGCoefficient q Q 1 ∧
      actualC2 q Q = rawBGCoefficient q Q 2 :=
  ⟨actual_four_BG_regular_original q Q 0 htotal hq,
    actual_four_BG_regular_original q Q 1 htotal hq,
    actual_four_BG_regular_original q Q 2 htotal hq⟩

end YMEYM.ActualBGLowPointEquality20261008
end
