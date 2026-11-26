import YMEYM.ActualPeriodCommonDenominator20261008
import YMEYM.ActualPeriodRightCoefficients20261007
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A usable conditional pole-removal interface for the genuine C0,C1,C2.
The explicit hyperplane remainders are mathematical obligations, not results of
this package. Reference numerators below are arbitrary ambient polynomials;
no BG target, physical quotient or residue identity is installed as a definition. -/
noncomputable section
namespace YMEYM.ActualPeriodPoleRemoval20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualPeriodAssembly20261007 YMEYM.ActualPeriodRightCoefficients20261007
open YMEYM.WorldsheetPeanoIdentities20261005
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008

/-- This is exactly the previously accepted triple of actual finite atlas coefficients. -/
def actualCoefficient {m : ℕ} (w : Fin 3) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) : ℂ :=
  match w.val with
  | 0 => actualC0 s Q
  | 1 => actualC1 s Q
  | _ => actualC2 s Q

def clearedCoefficient {m : ℕ} (w : Fin 3) (Q : Equiv.Perm (CommonPoint m)) : PairPolynomial m :=
  match w.val with
  | 0 => clearedC0 Q
  | 1 => clearedC1 Q
  | _ => clearedC2 Q

theorem actualCoefficient_commonDenominator {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (s : CommonParameter m)
    (hs : eval s (commonDenominator m) ≠ 0) :
    actualCoefficient w s Q = eval s (clearedCoefficient w Q) / eval s (commonDenominator m) := by
  fin_cases w
  · exact actualC0_commonDenominator Q s hs
  · exact actualC1_commonDenominator Q s hs
  · exact actualC2_commonDenominator Q s hs

theorem clearedCoefficient_homogeneous {m : ℕ} (w : Fin 3) (Q : Equiv.Perm (CommonPoint m)) :
    (clearedCoefficient w Q).IsHomogeneous (w.val + (Fintype.card (ProperCluster m) - m)) := by
  fin_cases w
  · simpa only [clearedCoefficient, Nat.zero_add] using clearedC0_homogeneous Q
  · exact clearedC1_homogeneous Q
  · exact clearedC2_homogeneous Q

theorem actualCoefficient_scaling {m : ℕ} (w : Fin 3) (Q : Equiv.Perm (CommonPoint m))
    (s : CommonParameter m) (a : ℂ) (ha : a ≠ 0) :
    actualCoefficient w (a • s) Q = a ^ ((w.val : ℤ) - m) * actualCoefficient w s Q := by
  fin_cases w
  · exact (actualCoefficients_scaling s Q a ha).1
  · exact (actualCoefficients_scaling s Q a ha).2.1
  · exact (actualCoefficients_scaling s Q a ha).2.2

/-- Reuses the accepted linear-form product-division criterion after actual channel separation. -/
theorem polynomial_of_remainders_zero {m d : ℕ} (N : PairPolynomial m)
    (hdegree : N.totalDegree ≤ Fintype.card (ProperCluster m) + d)
    (hrem : ∀ I : ProperCluster m, clusterRemainder I N = 0) :
    ∃ p : PairPolynomial m, N = commonDenominator m * p ∧ p.totalDegree ≤ d ∧
      ∀ s : CommonParameter m, eval s (commonDenominator m) ≠ 0 →
        eval s N / eval s (commonDenominator m) = eval s p := by
  by_cases hn : N = 0
  · refine ⟨0, by simp [hn], by simp, ?_⟩
    intro s _
    simp [hn]
  · obtain ⟨p, hp⟩ := commonDenominator_dvd_of_remainders_zero N hrem
    have hpn : p ≠ 0 := by
      intro hz
      apply hn
      rw [hp, hz, mul_zero]
    have he := congrArg MvPolynomial.totalDegree hp
    rw [totalDegree_mul_of_isDomain (commonDenominator_ne_zero m) hpn,
      commonDenominator_totalDegree] at he
    refine ⟨p, hp, by omega, ?_⟩
    intro s hs
    rw [hp, map_mul]
    exact mul_div_cancel_left₀ _ hs

/-- Negative actual weight leaves no polynomial part once all explicit channel remainders vanish. -/
theorem negative_weight_zero_of_remainders_zero {m w : ℕ} (N : PairPolynomial m)
    (hN : N.IsHomogeneous (w + (Fintype.card (ProperCluster m) - m))) (hw : w < m)
    (hrem : ∀ I : ProperCluster m, clusterRemainder I N = 0) : N = 0 := by
  by_contra hn
  have hdiv := commonDenominator_dvd_of_remainders_zero N hrem
  have hd := totalDegree_le_of_dvd_of_isDomain hdiv hn
  rw [commonDenominator_totalDegree] at hd
  have hbound := hN.totalDegree_le
  have hm := dimension_le_all_cluster_card m
  omega

/-- OPEN INPUT: prove these displayed channel remainders for any proposed reference R. -/
theorem actualDifference_polynomial_of_remainders_zero {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (R : PairPolynomial m)
    (hR : R.IsHomogeneous (w.val + (Fintype.card (ProperCluster m) - m)))
    (hrem : ∀ I : ProperCluster m, clusterRemainder I (clearedCoefficient w Q - R) = 0) :
    ∃ p : PairPolynomial m, clearedCoefficient w Q - R = commonDenominator m * p ∧
      p.totalDegree ≤ w.val - m ∧
      ∀ s : CommonParameter m, eval s (commonDenominator m) ≠ 0 →
        actualCoefficient w s Q - eval s R / eval s (commonDenominator m) = eval s p := by
  have hd := ((clearedCoefficient_homogeneous w Q).sub hR).totalDegree_le
  have hm := dimension_le_all_cluster_card m
  have hd' : (clearedCoefficient w Q - R).totalDegree ≤
      Fintype.card (ProperCluster m) + (w.val - m) := by omega
  obtain ⟨p, hp, hpdegree, hpeval⟩ := polynomial_of_remainders_zero _ hd' hrem
  refine ⟨p, hp, hpdegree, ?_⟩
  intro s hs
  rw [actualCoefficient_commonDenominator w Q s hs, ← sub_div, ← map_sub]
  exact hpeval s hs

/-- Conditional ambient comparison only; remainder vanishing and the reference are unproved inputs. -/
theorem actualDifference_zero_of_negative_weight {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (R : PairPolynomial m)
    (hR : R.IsHomogeneous (w.val + (Fintype.card (ProperCluster m) - m))) (hw : w.val < m)
    (hrem : ∀ I : ProperCluster m, clusterRemainder I (clearedCoefficient w Q - R) = 0) :
    clearedCoefficient w Q = R ∧
      ∀ s : CommonParameter m, eval s (commonDenominator m) ≠ 0 →
        actualCoefficient w s Q = eval s R / eval s (commonDenominator m) := by
  have hz := negative_weight_zero_of_remainders_zero (clearedCoefficient w Q - R)
    ((clearedCoefficient_homogeneous w Q).sub hR) hw hrem
  have he := sub_eq_zero.mp hz
  refine ⟨he, ?_⟩
  intro s hs
  rw [actualCoefficient_commonDenominator w Q s hs, he]

/-- The common-denominator expressions are the genuine right coefficients of the original integral. -/
theorem actualPeriod_commonDenominator_rightCoefficients2 {m : ℕ}
    (s : CommonParameter m) (Q : Equiv.Perm (CommonPoint m))
    (hs : s ∈ convergenceCone m) (hregular : eval s (commonDenominator m) ≠ 0) :
    HasRightCoefficients2 (fun a : ℝ => (a : ℂ) ^ m * actualPeriod ((a : ℂ) • s) Q)
      (eval s (clearedC0 Q) / eval s (commonDenominator m))
      (eval s (clearedC1 Q) / eval s (commonDenominator m))
      (eval s (clearedC2 Q) / eval s (commonDenominator m)) := by
  have h := actualPeriod_hasRightCoefficients2 s Q hs
  rw [actualC0_commonDenominator Q s hregular, actualC1_commonDenominator Q s hregular,
    actualC2_commonDenominator Q s hregular] at h
  exact h

end YMEYM.ActualPeriodPoleRemoval20261008
