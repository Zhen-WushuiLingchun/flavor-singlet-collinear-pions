import YMEYM.ActualNonconsecutiveChartCoefficients20261008
import YMEYM.ActualPeriodPoleRemoval20261008

/-! Every actual nonconsecutive channel divides each cleared coefficient.
Charts containing the channel use actual face zero; charts omitting it provide
the literal complement factor. Only consecutive ambient channels remain after
cancelling their complementary product. Physical quotients are not identified. -/
noncomputable section
namespace YMEYM.ActualNonconsecutivePoleRemoval20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008 YMEYM.ActualPeriodPoleRemoval20261008
open YMEYM.ActualNonconsecutiveChartCoefficients20261008
open YMEYM.CartesianPartition20261005 YMEYM.WorldsheetPeanoIdentities20261005

/-- Exactly the renamed actual chart triple. -/
def pairCoefficient {m : ℕ} (w : Fin 3) (S : AtlasShape m)
    (Q : Equiv.Perm (CommonPoint m)) : PairPolynomial m :=
  match w.val with
  | 0 => pairP0 S Q
  | 1 => pairP1 S Q
  | _ => pairP2 S Q

theorem clearedCoefficient_eq_sum {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) :
    clearedCoefficient w Q = ∑ S : AtlasShape m, pairCoefficient w S Q * chartComplement S := by
  fin_cases w <;> rfl

theorem nonconsecutive_actual_chart_divisibility {m : ℕ} (w : Fin 3) (S : AtlasShape m)
    (Q : Equiv.Perm (CommonPoint m)) (v : Fin (S.val.size - 1))
    (hn : ¬ clusterConsecutive Q (atlasCluster S v)) :
    clusterSigma (atlasCluster S v) ∣ pairCoefficient w S Q := by
  have hd := nonconsecutive_chart_channels_divide_blocks S Q v hn
  fin_cases w
  · exact hd.1
  · exact hd.2.1
  · exact hd.2.2

theorem nonconsecutive_actual_chart_remainder_zero {m : ℕ} (w : Fin 3)
    (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) (v : Fin (S.val.size - 1))
    (hn : ¬ clusterConsecutive Q (atlasCluster S v)) :
    clusterRemainder (atlasCluster S v) (pairCoefficient w S Q) = 0 :=
  (clusterSigma_dvd_iff_remainder_zero _ _).mp
    (nonconsecutive_actual_chart_divisibility w S Q v hn)

/-- No chart-channel membership is assumed for the original proper cluster. -/
theorem nonconsecutive_cleared_term_divisibility {m : ℕ} (w : Fin 3)
    (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m)
    (hn : ¬ clusterConsecutive Q I) :
    clusterSigma I ∣ pairCoefficient w S Q * chartComplement S := by
  classical
  by_cases hi : I ∈ chartClusters S
  · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hi
    subst I
    exact (nonconsecutive_actual_chart_divisibility w S Q v hn).mul_right _
  · apply dvd_mul_of_dvd_right
    exact Finset.dvd_prod_of_mem clusterSigma (Finset.mem_sdiff.mpr ⟨Finset.mem_univ I, hi⟩)

/-- Unconditional actual cleared-numerator division at every nonconsecutive channel. -/
theorem nonconsecutive_clearedCoefficient_divisibility {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m)
    (hn : ¬ clusterConsecutive Q I) : clusterSigma I ∣ clearedCoefficient w Q := by
  rw [clearedCoefficient_eq_sum]
  exact Finset.dvd_sum (fun S _ => nonconsecutive_cleared_term_divisibility w S Q I hn)

/-- The literal accepted hyperplane remainder is zero, without a residue input. -/
theorem nonconsecutive_clearedCoefficient_remainder_zero {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m)
    (hn : ¬ clusterConsecutive Q I) : clusterRemainder I (clearedCoefficient w Q) = 0 :=
  (clusterSigma_dvd_iff_remainder_zero _ _).mp
    (nonconsecutive_clearedCoefficient_divisibility w Q I hn)

/-- Allowed channels remain defined by the literal common Hamilton word. -/
def consecutiveClusters {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) : Finset (ProperCluster m) := by
  classical
  exact Finset.univ.filter (clusterConsecutive Q)

def nonconsecutiveClusters {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) : Finset (ProperCluster m) :=
  Finset.univ \ consecutiveClusters Q

theorem mem_consecutiveClusters {m : ℕ} (Q : Equiv.Perm (CommonPoint m))
    (I : ProperCluster m) : I ∈ consecutiveClusters Q ↔ clusterConsecutive Q I := by
  classical
  simp [consecutiveClusters]

theorem mem_nonconsecutiveClusters {m : ℕ} (Q : Equiv.Perm (CommonPoint m))
    (I : ProperCluster m) : I ∈ nonconsecutiveClusters Q ↔ ¬ clusterConsecutive Q I := by
  classical
  simp [nonconsecutiveClusters, mem_consecutiveClusters]

def consecutiveDenominator {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) : PairPolynomial m :=
  ∏ I ∈ consecutiveClusters Q, clusterSigma I

def nonconsecutiveDenominator {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) : PairPolynomial m :=
  ∏ I ∈ nonconsecutiveClusters Q, clusterSigma I

theorem commonDenominator_consecutive_factorization {m : ℕ}
    (Q : Equiv.Perm (CommonPoint m)) :
    commonDenominator m = nonconsecutiveDenominator Q * consecutiveDenominator Q := by
  rw [nonconsecutiveDenominator, consecutiveDenominator, nonconsecutiveClusters, commonDenominator]
  exact (Finset.prod_sdiff (Finset.subset_univ (consecutiveClusters Q))).symm

theorem nonconsecutiveDenominator_ne_zero {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) :
    nonconsecutiveDenominator Q ≠ 0 := by
  have h := commonDenominator_ne_zero m
  rw [commonDenominator_consecutive_factorization Q] at h
  exact left_ne_zero_of_mul h

theorem consecutiveDenominator_ne_zero {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) :
    consecutiveDenominator Q ≠ 0 := by
  have h := commonDenominator_ne_zero m
  rw [commonDenominator_consecutive_factorization Q] at h
  exact right_ne_zero_of_mul h

theorem nonconsecutiveDenominator_homogeneous {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) :
    (nonconsecutiveDenominator Q).IsHomogeneous (nonconsecutiveClusters Q).card := by
  simpa only [nonconsecutiveDenominator, Finset.sum_const, smul_eq_mul, mul_one] using
    IsHomogeneous.prod (nonconsecutiveClusters Q) clusterSigma (fun _ => 1)
      (fun I _ => clusterSigma_homogeneous I)

theorem nonconsecutiveDenominator_totalDegree {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) :
    (nonconsecutiveDenominator Q).totalDegree = (nonconsecutiveClusters Q).card :=
  (nonconsecutiveDenominator_homogeneous Q).totalDegree (nonconsecutiveDenominator_ne_zero Q)

theorem consecutiveDenominator_squarefree {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) :
    Squarefree (consecutiveDenominator Q) := by
  apply (commonDenominator_squarefree m).squarefree_of_dvd
  exact ⟨nonconsecutiveDenominator Q, by rw [commonDenominator_consecutive_factorization, mul_comm]⟩

/-- Nonconsecutive channels are absent from the remaining literal denominator. -/
theorem nonconsecutive_channel_not_dvd_consecutiveDenominator {m : ℕ}
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m)
    (hn : ¬ clusterConsecutive Q I) : ¬ clusterSigma I ∣ consecutiveDenominator Q := by
  classical
  apply (clusterSigma_prime I).not_dvd_finsetProd
  intro J hJ
  apply clusterSigma_not_dvd I J
  intro he
  subst J
  exact hn ((mem_consecutiveClusters Q I).mp hJ)

/-- Cancellation uses the proved independent ambient-channel separation. -/
theorem nonconsecutiveDenominator_divides_clearedCoefficient {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) : nonconsecutiveDenominator Q ∣ clearedCoefficient w Q := by
  have h := YMEYM.LinearDivisorCriterion255.prod_pow_dvd (nonconsecutiveClusters Q)
    clusterSigma (fun _ => 1) (clearedCoefficient w Q)
    (fun I _ => (clusterSigma_totalDegree I).le)
    (fun I _ => clusterSigma_constantCoeff I)
    (fun I _ => clusterSigma_ne_zero I)
    (fun I _ J _ hIJ a => clusterSigma_not_proportional I J hIJ a)
    (fun I hi => by simpa only [pow_one] using
      nonconsecutive_clearedCoefficient_divisibility w Q I ((mem_nonconsecutiveClusters Q I).mp hi))
  simpa only [nonconsecutiveDenominator, pow_one] using h

/-- Actual coefficient expression after simultaneous nonconsecutive-factor cancellation. -/
theorem actualCoefficient_consecutiveDenominator {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) :
    ∃ P : PairPolynomial m,
      clearedCoefficient w Q = nonconsecutiveDenominator Q * P ∧
      P.totalDegree ≤ w.val + (consecutiveClusters Q).card - m ∧
      ∀ s : CommonParameter m, eval s (commonDenominator m) ≠ 0 →
        actualCoefficient w s Q = eval s P / eval s (consecutiveDenominator Q) := by
  classical
  obtain ⟨P, hP⟩ := nonconsecutiveDenominator_divides_clearedCoefficient w Q
  have hcard : (nonconsecutiveClusters Q).card + (consecutiveClusters Q).card =
      Fintype.card (ProperCluster m) := by
    rw [nonconsecutiveClusters, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have h := Finset.card_le_univ (consecutiveClusters Q)
    omega
  have hdegree : P.totalDegree ≤ w.val + (consecutiveClusters Q).card - m := by
    by_cases hp : P = 0
    · simp [hp]
    · have he := congrArg MvPolynomial.totalDegree hP
      rw [totalDegree_mul_of_isDomain (nonconsecutiveDenominator_ne_zero Q) hp,
        nonconsecutiveDenominator_totalDegree] at he
      have hb := (clearedCoefficient_homogeneous w Q).totalDegree_le
      have hm := dimension_le_all_cluster_card m
      omega
  refine ⟨P, hP, hdegree, ?_⟩
  intro s hs
  have hs' := hs
  rw [commonDenominator_consecutive_factorization Q, map_mul] at hs'
  rw [actualCoefficient_commonDenominator w Q s hs, hP,
    commonDenominator_consecutive_factorization Q, map_mul, map_mul]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hs')

/-- These are coefficients of the original period on the explicitly proved domain. -/
theorem actualPeriod_consecutiveDenominator_rightCoefficients2 {m : ℕ}
    (Q : Equiv.Perm (CommonPoint m)) :
    ∃ P0 P1 P2 : PairPolynomial m,
      (∀ w : Fin 3, clearedCoefficient w Q = nonconsecutiveDenominator Q *
        (match w.val with | 0 => P0 | 1 => P1 | _ => P2)) ∧
      ∀ s : CommonParameter m, s ∈ convergenceCone m → eval s (commonDenominator m) ≠ 0 →
        HasRightCoefficients2 (fun a : ℝ => (a : ℂ) ^ m * actualPeriod ((a : ℂ) • s) Q)
          (eval s P0 / eval s (consecutiveDenominator Q))
          (eval s P1 / eval s (consecutiveDenominator Q))
          (eval s P2 / eval s (consecutiveDenominator Q)) := by
  obtain ⟨P0, h0, _, hv0⟩ := actualCoefficient_consecutiveDenominator (0 : Fin 3) Q
  obtain ⟨P1, h1, _, hv1⟩ := actualCoefficient_consecutiveDenominator (1 : Fin 3) Q
  obtain ⟨P2, h2, _, hv2⟩ := actualCoefficient_consecutiveDenominator (2 : Fin 3) Q
  refine ⟨P0, P1, P2, ?_, ?_⟩
  · intro w
    fin_cases w
    · exact h0
    · exact h1
    · exact h2
  · intro s hs hreg
    have hc := actualPeriod_commonDenominator_rightCoefficients2 s Q hs hreg
    have e0 := hv0 s hreg
    have e1 := hv1 s hreg
    have e2 := hv2 s hreg
    rw [actualCoefficient_commonDenominator (0 : Fin 3) Q s hreg] at e0
    rw [actualCoefficient_commonDenominator (1 : Fin 3) Q s hreg] at e1
    rw [actualCoefficient_commonDenominator (2 : Fin 3) Q s hreg] at e2
    change eval s (clearedC0 Q) / eval s (commonDenominator m) = _ at e0
    change eval s (clearedC1 Q) / eval s (commonDenominator m) = _ at e1
    change eval s (clearedC2 Q) / eval s (commonDenominator m) = _ at e2
    rw [e0, e1, e2] at hc
    exact hc

end YMEYM.ActualNonconsecutivePoleRemoval20261008
