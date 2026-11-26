import YMEYM.BGCommonDenominator20261008
import YMEYM.ChannelOpenRemainder20261008

/-! Conditional comparison of the literal original atlas coefficients with the
literal root-amputated BG reference in the sole total-pair-zero ring. The finite
per-channel remainder hypotheses are explicit OPEN obligations. Root mass may
vanish; only the same proper-interval denominator is required to be regular. -/
noncomputable section
namespace YMEYM.ActualBGContactUniqueness20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008 YMEYM.ActualPeriodPoleRemoval20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.FinitePairActualCoefficients20261008 YMEYM.ChannelOpenRemainder20261008
open YMEYM.BGActualReference20261008 YMEYM.BGRawPhase20261008
open YMEYM.BGCommonDenominator20261008

/-- One fixed polynomial, built from the actual coefficient and actual BG recursion. -/
def actualBGDifference {m : ℕ} (w : Fin 3) (Q : Equiv.Perm (CommonPoint m)) :
    FreePolynomial m := freeClearedCoefficient w Q - freeBGNumerator Q w

theorem actualBGDifference_homogeneous {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) :
    (actualBGDifference w Q).IsHomogeneous (w.val + (Fintype.card (ProperCluster m)-m)) :=
  (freeClearedCoefficient_homogeneous w Q).sub (freeBGNumerator_homogeneous Q w)

/-- The same regular proper-channel product clears the two literal values. -/
theorem actual_BG_difference_quotient {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (q : FreeParameter m)
    (hq : eval q (freeDenominator m) ≠ 0) :
    actualCoefficient w (totalZeroTableMap m q) Q - rawBGCoefficient (totalZeroTableMap m q) Q w =
      eval q (actualBGDifference w Q) / eval q (freeDenominator m) := by
  rw [actualCoefficient_totalZeroTable w Q q hq,
    actual_BG_total_zero_common_denominator Q w q hq, actualBGDifference, map_sub, sub_div]

/-- All finite first-difference remainders imply a polynomial contact term.
This theorem asserts the implication, not the open BG channel matches. -/
theorem actual_BG_difference_divisible {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m))
    (hchannels : ∀ I : ProperCluster m, freeClusterRemainder I (actualBGDifference w Q) = 0) :
    freeDenominator m ∣ actualBGDifference w Q :=
  freeDenominator_dvd_of_remainders_zero _ hchannels

theorem actual_BG_negative_weight_polynomial {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (hw : w.val < m)
    (hchannels : ∀ I : ProperCluster m, freeClusterRemainder I (actualBGDifference w Q) = 0) :
    actualBGDifference w Q = 0 :=
  free_negative_weight_zero_of_remainders_zero _ (actualBGDifference_homogeneous w Q) hw hchannels

/-- Exact equality of the genuine coefficients on every regular total-zero table. -/
theorem actual_BG_negative_weight_unique {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (hw : w.val < m)
    (hchannels : ∀ I : ProperCluster m, freeClusterRemainder I (actualBGDifference w Q) = 0)
    (q : FreeParameter m) (hq : eval q (freeDenominator m) ≠ 0) :
    actualCoefficient w (totalZeroTableMap m q) Q = rawBGCoefficient (totalZeroTableMap m q) Q w := by
  apply sub_eq_zero.mp
  rw [actual_BG_difference_quotient w Q q hq, actual_BG_negative_weight_polynomial w Q hw hchannels,
    map_zero, zero_div]

/-- Equal homogeneous numerator and denominator degrees leave only a constant. -/
theorem homogeneous_equal_degree_quotient_constant {m : ℕ} (N : FreePolynomial m)
    (hN : N.IsHomogeneous (Fintype.card (ProperCluster m))) (hd : freeDenominator m ∣ N) :
    ∃ c : ℂ, N = C c * freeDenominator m := by
  by_cases hz : N = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨R, hR⟩ := hd
  have hr : R ≠ 0 := by
    intro hr
    simp [hr] at hR
    exact hz hR
  have hdeg := totalDegree_mul_of_isDomain (freeDenominator_ne_zero m) hr
  rw [← hR, hN.totalDegree hz, freeDenominator_totalDegree] at hdeg
  have hc : R.totalDegree = 0 := by omega
  have hconst := totalDegree_eq_zero_iff_eq_C.mp hc
  refine ⟨R.coeff 0, ?_⟩
  calc
    N = freeDenominator m * R := hR
    _ = freeDenominator m * C (R.coeff 0) := congrArg (fun P => freeDenominator m * P) hconst
    _ = C (R.coeff 0) * freeDenominator m := mul_comm _ _

/-- The degree-zero contact is uniform in the parameter, not a pointwise choice. -/
theorem actual_BG_contact_polynomial {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (hw : w.val = m)
    (hchannels : ∀ I : ProperCluster m, freeClusterRemainder I (actualBGDifference w Q) = 0) :
    ∃ c : ℂ, actualBGDifference w Q = C c * freeDenominator m := by
  apply homogeneous_equal_degree_quotient_constant _ _ (actual_BG_difference_divisible w Q hchannels)
  have hm := dimension_le_all_cluster_card m
  have hdeg : w.val + (Fintype.card (ProperCluster m)-m) = Fintype.card (ProperCluster m) := by omega
  rw [← hdeg]
  exact actualBGDifference_homogeneous w Q

/-- A single c works for every regular original table satisfying ONLY total sum zero. -/
theorem actual_BG_contact_constant {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (hw : w.val = m)
    (hchannels : ∀ I : ProperCluster m, freeClusterRemainder I (actualBGDifference w Q) = 0) :
    ∃ c : ℂ, ∀ q : FreeParameter m, eval q (freeDenominator m) ≠ 0 →
      actualCoefficient w (totalZeroTableMap m q) Q - rawBGCoefficient (totalZeroTableMap m q) Q w = c := by
  obtain ⟨c, hc⟩ := actual_BG_contact_polynomial w Q hw hchannels
  refine ⟨c, fun q hq => ?_⟩
  rw [actual_BG_difference_quotient w Q q hq, hc, map_mul, eval_C, mul_div_cancel_right₀ c hq]

/-- Contact independence is exact for any two regular parameters. -/
theorem actual_BG_contact_independent {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (hw : w.val = m)
    (hchannels : ∀ I : ProperCluster m, freeClusterRemainder I (actualBGDifference w Q) = 0)
    (q0 q : FreeParameter m) (h0 : eval q0 (freeDenominator m) ≠ 0)
    (hq : eval q (freeDenominator m) ≠ 0) :
    actualCoefficient w (totalZeroTableMap m q) Q - rawBGCoefficient (totalZeroTableMap m q) Q w =
      actualCoefficient w (totalZeroTableMap m q0) Q - rawBGCoefficient (totalZeroTableMap m q0) Q w := by
  obtain ⟨c, hc⟩ := actual_BG_contact_constant w Q hw hchannels
  exact (hc q hq).trans (hc q0 h0).symm

/-- One true regular anchor fixes the possible constant contact term. -/
theorem actual_BG_contact_unique_of_anchor {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (hw : w.val = m)
    (hchannels : ∀ I : ProperCluster m, freeClusterRemainder I (actualBGDifference w Q) = 0)
    (q0 : FreeParameter m) (h0 : eval q0 (freeDenominator m) ≠ 0)
    (hseed : actualCoefficient w (totalZeroTableMap m q0) Q = rawBGCoefficient (totalZeroTableMap m q0) Q w)
    (q : FreeParameter m) (hq : eval q (freeDenominator m) ≠ 0) :
    actualCoefficient w (totalZeroTableMap m q) Q = rawBGCoefficient (totalZeroTableMap m q) Q w := by
  obtain ⟨c, hc⟩ := actual_BG_contact_constant w Q hw hchannels
  have hz : c = 0 := by simpa [hseed] using (hc q0 h0).symm
  exact sub_eq_zero.mp (by rw [hc q hq, hz])

/-- The critical five-point weight-two obligation is a single uniform contact. -/
theorem actual_five_point_weight_two_contact (Q : Equiv.Perm (CommonPoint 2))
    (hchannels : ∀ I : ProperCluster 2, freeClusterRemainder I (actualBGDifference (2 : Fin 3) Q) = 0) :
    ∃ c : ℂ, ∀ q : FreeParameter 2, eval q (freeDenominator 2) ≠ 0 →
      actualC2 (totalZeroTableMap 2 q) Q - rawBGCoefficient (totalZeroTableMap 2 q) Q (2 : Fin 3) = c :=
  actual_BG_contact_constant 2 Q rfl hchannels

/-- The original finite table formulation makes the sole quotient relation explicit. -/
theorem actual_BG_negative_weight_original_table {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (hw : w.val < m)
    (hchannels : ∀ I : ProperCluster m, freeClusterRemainder I (actualBGDifference w Q) = 0)
    (s : CommonParameter m) (htotal : (∑ ab : CommonPair m, s ab) = 0)
    (hs : eval s (commonDenominator m) ≠ 0) : actualCoefficient w s Q = rawBGCoefficient s Q w := by
  let q : FreeParameter m := fun ab => s ab.val
  have he : totalZeroTableMap m q = s := totalZeroTableMap_exhausts s htotal
  have hq : eval q (freeDenominator m) ≠ 0 := by
    rw [← totalSubstitution_commonDenominator, totalSubstitution_eval, he]
    exact hs
  simpa only [he] using actual_BG_negative_weight_unique w Q hw hchannels q hq

/-- The same single contact c applies directly to every original total-zero
finite table; no complete-root nonzero condition is added. -/
theorem actual_BG_contact_original_tables {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (hw : w.val = m)
    (hchannels : ∀ I : ProperCluster m, freeClusterRemainder I (actualBGDifference w Q) = 0) :
    ∃ c : ℂ, ∀ s : CommonParameter m, (∑ ab : CommonPair m, s ab) = 0 →
      eval s (commonDenominator m) ≠ 0 → actualCoefficient w s Q - rawBGCoefficient s Q w = c := by
  obtain ⟨c, hc⟩ := actual_BG_contact_constant w Q hw hchannels
  refine ⟨c, fun s htotal hs => ?_⟩
  let q : FreeParameter m := fun ab => s ab.val
  have he : totalZeroTableMap m q = s := totalZeroTableMap_exhausts s htotal
  have hq : eval q (freeDenominator m) ≠ 0 := by
    rw [← totalSubstitution_commonDenominator, totalSubstitution_eval, he]
    exact hs
  simpa only [he] using hc q hq

end YMEYM.ActualBGContactUniqueness20261008
end
