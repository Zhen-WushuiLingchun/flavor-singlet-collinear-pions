import YMEYM.RealSlicePolynomialExtension20261008
import YMEYM.FivePointFamilyContact20261008

/-! All 24 actual five-point orders. The critical contact constants are removed
on the real family by its true BCJ/U1 relations, then the literal difference
polynomial is extended from that real open set. This intermediate source keeps
the not-yet-supplied finite channel matches explicit. -/
noncomputable section
namespace YMEYM.ActualFivePointBGEquality20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008 YMEYM.ActualPeriodPoleRemoval20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.FinitePairActualCoefficients20261008 YMEYM.ActualBGContactUniqueness20261008
open YMEYM.BGRawPhase20261008 YMEYM.ActualFivePointLowWeight20261008
open YMEYM.FivePointTableDomain20261008 YMEYM.FivePointFamilyIntegral20261008
open YMEYM.FivePointFamilyContact20261008 YMEYM.ActualFivePointGeometry20261008
open YMEYM.WorldsheetFiveFubini20261005 YMEYM.WorldsheetFiveKinematics20261005
open YMEYM.RealSlicePolynomialExtension20261008

/-- Exactly the five independent real coordinates of the sole total-zero
quotient, with the extreme pair (0,3) eliminated. -/
def fiveFreePair (i : Fin 5) : FreePair 2 :=
  ![⟨p01, by decide⟩, ⟨p02, by decide⟩, ⟨p12, by decide⟩,
    ⟨p13, by decide⟩, ⟨p23, by decide⟩] i

theorem fiveFreePair_bijective : Function.Bijective fiveFreePair := by decide

def fiveFreePairEquiv : Fin 5 ≃ FreePair 2 := Equiv.ofBijective fiveFreePair fiveFreePair_bijective

theorem family_free_coordinates (q : Kinematics) (ab : FreePair 2) :
    (q (fiveFreePairEquiv.symm ab) : ℂ) = commonTable q ab.val := by
  obtain ⟨i, rfl⟩ := fiveFreePairEquiv.surjective ab
  rw [Equiv.symm_apply_apply]
  fin_cases i <;> rfl

theorem family_free_polynomial_eval (P : FreePolynomial 2) (q : Kinematics) :
    eval (fun i : Fin 5 => (q i : ℂ)) (rename fiveFreePairEquiv.symm P) =
      eval (fun ab : FreePair 2 => commonTable q ab.val) P := by
  rw [eval_rename]
  apply congrArg (fun f : FreeParameter 2 => eval f P)
  funext ab
  exact family_free_coordinates q ab

/-- The genuine real GenericCone is used as a real open uniqueness set.
The conclusion is a complex polynomial identity in the original free ring. -/
theorem free_polynomial_zero_of_five_real_family (P : FreePolynomial 2)
    (hz : ∀ q : Kinematics, GenericCone q →
      eval (fun ab : FreePair 2 => commonTable q ab.val) P = 0) : P = 0 := by
  have hr : rename fiveFreePairEquiv.symm P = 0 := by
    apply polynomial_zero_of_nonempty_real_open _ _ genericCone_isOpen genericCone_nonempty
    intro q hq
    rw [family_free_polynomial_eval]
    exact hz q hq
  exact (rename_injective _ fiveFreePairEquiv.symm.injective) (by simpa only [map_zero] using hr)

theorem actual_five_weight_two_difference_zero (hc : fiveWeightTwoChannelMatches)
    (Q : Equiv.Perm (CommonPoint 2)) : actualBGDifference 2 Q = 0 := by
  apply free_polynomial_zero_of_five_real_family
  intro q hq
  let x : FreeParameter 2 := fun ab => commonTable q ab.val
  have he : totalZeroTableMap 2 x = commonTable q :=
    totalZeroTableMap_exhausts _ (commonTable_total_zero q)
  have hD : eval x (freeDenominator 2) ≠ 0 := by
    rw [← totalSubstitution_commonDenominator, totalSubstitution_eval, he]
    exact genericCone_commonDenominator_regular q hq
  have hz : eval x (actualBGDifference 2 Q) / eval x (freeDenominator 2) = 0 := by
    rw [← actual_BG_difference_quotient 2 Q x hD, he,
      show actualCoefficient 2 (commonTable q) Q = actualC2 (commonTable q) Q from rfl,
      actual_five_family_regular_BG hc q hq Q, sub_self]
  exact (div_eq_zero_iff.mp hz).resolve_right hD

/-- Weight zero has negative degree after division by the same squarefree
denominator, so its concrete channel matches leave no contact term. -/
def fiveWeightZeroChannelMatches : Prop :=
  ∀ (Q : Equiv.Perm (CommonPoint 2)) (I : ProperCluster 2),
    freeClusterRemainder I (actualBGDifference (0 : Fin 3) Q) = 0

theorem actual_five_weight_zero_difference_zero (hc : fiveWeightZeroChannelMatches)
    (Q : Equiv.Perm (CommonPoint 2)) : actualBGDifference 0 Q = 0 :=
  actual_BG_negative_weight_polynomial 0 Q (by decide) (hc Q)

theorem actual_five_weight_two_regular_free (hc : fiveWeightTwoChannelMatches)
    (Q : Equiv.Perm (CommonPoint 2)) (x : FreeParameter 2)
    (hD : eval x (freeDenominator 2) ≠ 0) :
    actualC2 (totalZeroTableMap 2 x) Q = rawBGCoefficient (totalZeroTableMap 2 x) Q 2 := by
  apply sub_eq_zero.mp
  rw [show actualC2 (totalZeroTableMap 2 x) Q = actualCoefficient 2 (totalZeroTableMap 2 x) Q from rfl,
    actual_BG_difference_quotient 2 Q x hD, actual_five_weight_two_difference_zero hc,
    map_zero, zero_div]

/-- Intermediate all-weight result, retaining only the finite local BG channel
matching inputs. No `hd`, seed equality or final comparison is assumed. -/
theorem actual_five_BG_regular_free_of_channel_matches
    (hc0 : fiveWeightZeroChannelMatches) (hc2 : fiveWeightTwoChannelMatches)
    (Q : Equiv.Perm (CommonPoint 2)) (w : Fin 3) (x : FreeParameter 2)
    (hD : eval x (freeDenominator 2) ≠ 0) :
    actualCoefficient w (totalZeroTableMap 2 x) Q = rawBGCoefficient (totalZeroTableMap 2 x) Q w := by
  fin_cases w
  · exact actual_BG_negative_weight_unique 0 Q (by decide) (hc0 Q) x hD
  · exact actual_five_weight_one_regular_free Q x hD
  · exact actual_five_weight_two_regular_free hc2 Q x hD

theorem actual_five_BG_regular_original_of_channel_matches
    (hc0 : fiveWeightZeroChannelMatches) (hc2 : fiveWeightTwoChannelMatches)
    (s : CommonParameter 2) (Q : Equiv.Perm (CommonPoint 2)) (w : Fin 3)
    (htotal : (∑ ab : CommonPair 2, s ab) = 0)
    (hD : eval s (commonDenominator 2) ≠ 0) :
    actualCoefficient w s Q = rawBGCoefficient s Q w := by
  let x : FreeParameter 2 := fun ab => s ab.val
  have he : totalZeroTableMap 2 x = s := totalZeroTableMap_exhausts s htotal
  have hx : eval x (freeDenominator 2) ≠ 0 := by
    rw [← totalSubstitution_commonDenominator, totalSubstitution_eval, he]
    exact hD
  simpa only [he] using actual_five_BG_regular_free_of_channel_matches hc0 hc2 Q w x hx

end YMEYM.ActualFivePointBGEquality20261008
end
