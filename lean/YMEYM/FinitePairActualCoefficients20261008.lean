import YMEYM.FinitePairChannelDivisors20261008
import YMEYM.ActualNonconsecutivePoleRemoval20261008

/-! The sole finite total-pair-zero specialization is applied to the actual
chart pullbacks and coefficients. The real normalizer absorption becomes the
identity because the transported total pair sum is proved zero. No physical
identity or extra quotient relation is an input. -/
noncomputable section
namespace YMEYM.FinitePairActualCoefficients20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualPeriodCommonDenominator20261008 YMEYM.ActualPeriodPoleRemoval20261008
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualNonconsecutiveChartCoefficients20261008 YMEYM.ActualNonconsecutivePoleRemoval20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.CartesianPartition20261005 YMEYM.CartesianDensityControls20261005
open YMEYM.PhysicalKNParameters20261005 YMEYM.CornerPolynomialBlocks20261005
open YMEYM.WorldsheetPeanoIdentities20261005

theorem tableTransport_sum {m : ℕ} (S : AtlasShape m) (s : CommonParameter m) :
    (∑ a, tableTransport (atlasDimension S) s a) = ∑ ab : CommonPair m, s ab := by
  simp only [tableTransport_apply]
  calc
    (∑ a, s (pairEquiv (atlasDimension S) (pairEnumeration S.val a))) =
        ∑ ab : PairIndex S.val, s (pairEquiv (atlasDimension S) ab) :=
      (pairEnumeration S.val).sum_comp (fun ab => s (pairEquiv (atlasDimension S) ab))
    _ = ∑ ab : CommonPair m, s ab := (pairEquiv (atlasDimension S)).sum_comp s

/-- Actual normalizer absorption is the identity on every total-zero free table. -/
theorem actual_absorption_totalZeroTable {m : ℕ} (S : AtlasShape m) (q : FreeParameter m) :
    normalizerAbsorption S.val (tableTransport (atlasDimension S) (totalZeroTableMap m q)) =
      tableTransport (atlasDimension S) (totalZeroTableMap m q) := by
  apply normalizerAbsorption_eq_self_of_total_zero
  rw [tableTransport_sum, totalZeroTableMap_sum]

theorem chartParameterMap_totalZeroTable {m : ℕ} (S : AtlasShape m) (q : FreeParameter m) :
    chartParameterMap S (totalZeroTableMap m q) = tableTransport (atlasDimension S) (totalZeroTableMap m q) :=
  actual_absorption_totalZeroTable S q

/-- Pull back any actual chart polynomial using the original table transport alone. -/
def unabsorbedPairPullback {m : ℕ} (S : AtlasShape m)
    (P : MvPolynomial (Fin (Fintype.card (PairIndex S.val))) ℂ) : PairPolynomial m :=
  pairRename m (linearPullback ((tableTransport (atlasDimension S)).comp (commonFromCoordinates m)) P)

theorem totalSubstitution_actual_pullback {m : ℕ} (S : AtlasShape m)
    (P : MvPolynomial (Fin (Fintype.card (PairIndex S.val))) ℂ) :
    totalSubstitution m (pairRename m (linearPullback (atlasParameterPullback S) P)) =
      totalSubstitution m (unabsorbedPairPullback S P) := by
  apply MvPolynomial.funext
  intro q
  rw [totalSubstitution_eval, totalSubstitution_eval, pairRename_eval, unabsorbedPairPullback,
    pairRename_eval, eval_linearPullback, eval_linearPullback,
    atlasParameterPullback_coordinates, chartParameterMap_totalZeroTable,
    ContinuousLinearMap.comp_apply, commonFromCoordinates_coordinates]

/-- The actual D,P0,P1,P2 retain exactly the same block polynomials after removing absorption. -/
theorem totalSubstitution_actual_chart_blocks {m : ℕ} (S : AtlasShape m)
    (Q : Equiv.Perm (CommonPoint m)) :
    totalSubstitution m (pairD S) = totalSubstitution m
      (unabsorbedPairPullback S (exponentDenominator (atlasExponent S))) ∧
    totalSubstitution m (pairP0 S Q) = totalSubstitution m
      (unabsorbedPairPullback S (block0 (atlasNumerator S Q))) ∧
    totalSubstitution m (pairP1 S Q) = totalSubstitution m
      (unabsorbedPairPullback S (block1 (atlasExponent S) (atlasNumerator S Q) 0)) ∧
    totalSubstitution m (pairP2 S Q) = totalSubstitution m
      (unabsorbedPairPullback S (block2 (atlasExponent S) (atlasNumerator S Q) (atlasAxisDerivative S Q) 0)) :=
  ⟨totalSubstitution_actual_pullback S _, totalSubstitution_actual_pullback S _,
    totalSubstitution_actual_pullback S _, totalSubstitution_actual_pullback S _⟩

theorem free_chart_denominator_actual_channels {m : ℕ} (S : AtlasShape m) :
    totalSubstitution m (pairD S) = ∏ v, freeClusterSigma (atlasCluster S v) := by
  rw [pairD_actual_channels, map_prod]
  exact Finset.prod_congr rfl (fun v _ => totalSubstitution_clusterSigma (atlasCluster S v))

theorem free_chart_denominator_ne_zero {m : ℕ} (S : AtlasShape m) :
    totalSubstitution m (pairD S) ≠ 0 := by
  rw [free_chart_denominator_actual_channels]
  exact Finset.prod_ne_zero_iff.mpr (fun v _ => freeClusterSigma_ne_zero (atlasCluster S v))

def freeClearedCoefficient {m : ℕ} (w : Fin 3) (Q : Equiv.Perm (CommonPoint m)) : FreePolynomial m :=
  totalSubstitution m (clearedCoefficient w Q)

theorem freeClearedCoefficient_homogeneous {m : ℕ} (w : Fin 3) (Q : Equiv.Perm (CommonPoint m)) :
    (freeClearedCoefficient w Q).IsHomogeneous (w.val + (Fintype.card (ProperCluster m) - m)) :=
  totalSubstitution_homogeneous _ (clearedCoefficient_homogeneous w Q)

theorem actualCoefficient_totalZeroTable {m : ℕ} (w : Fin 3) (Q : Equiv.Perm (CommonPoint m))
    (q : FreeParameter m) (hq : eval q (freeDenominator m) ≠ 0) :
    actualCoefficient w (totalZeroTableMap m q) Q =
      eval q (freeClearedCoefficient w Q) / eval q (freeDenominator m) := by
  have hreg : eval (totalZeroTableMap m q) (commonDenominator m) ≠ 0 := by
    rw [← totalSubstitution_eval, totalSubstitution_commonDenominator]
    exact hq
  rw [actualCoefficient_commonDenominator w Q _ hreg, ← totalSubstitution_eval,
    ← totalSubstitution_eval, totalSubstitution_commonDenominator]
  rfl

theorem freeClusterSigma_ones_eval {m : ℕ} (I : ProperCluster m) :
    eval (fun _ : FreePair m => (1 : ℂ)) (freeClusterSigma I) = eval (onesParameter m) (clusterSigma I) := by
  have h := congrArg (eval (onesParameter m)) (freeSection_clusterSigma I)
  simpa only [freeSection, eval_rename, onesParameter, Function.comp_def] using h

theorem freeDenominator_ones_ne_zero (m : ℕ) :
    eval (fun _ : FreePair m => (1 : ℂ)) (freeDenominator m) ≠ 0 := by
  rw [freeDenominator, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro I _ hz
  rw [freeClusterSigma_ones_eval] at hz
  have hp := clusterSigma_ones_positive I
  rw [hz, Complex.zero_re] at hp
  exact lt_irrefl 0 hp

theorem totalZeroTable_ones_convergenceCone (m : ℕ) :
    totalZeroTableMap m (fun _ => 1) ∈ convergenceCone m := by
  intro S v
  rw [← atlasCluster_sigma_eval, ← totalSubstitution_eval,
    totalSubstitution_clusterSigma, freeClusterSigma_ones_eval]
  exact clusterSigma_ones_positive (atlasCluster S v)

theorem totalZeroTable_regular_cone_nonempty (m : ℕ) :
    ∃ q : FreeParameter m, totalZeroTableMap m q ∈ convergenceCone m ∧
      eval q (freeDenominator m) ≠ 0 :=
  ⟨fun _ => 1, totalZeroTable_ones_convergenceCone m, freeDenominator_ones_ne_zero m⟩

/-- Genuine original-integral right coefficients on a proved nonempty total-zero domain. -/
theorem actualPeriod_totalZeroTable_rightCoefficients2 {m : ℕ}
    (q : FreeParameter m) (Q : Equiv.Perm (CommonPoint m))
    (hq : totalZeroTableMap m q ∈ convergenceCone m) (hreg : eval q (freeDenominator m) ≠ 0) :
    HasRightCoefficients2
      (fun a : ℝ => (a : ℂ) ^ m * actualPeriod ((a : ℂ) • totalZeroTableMap m q) Q)
      (eval q (freeClearedCoefficient (0 : Fin 3) Q) / eval q (freeDenominator m))
      (eval q (freeClearedCoefficient (1 : Fin 3) Q) / eval q (freeDenominator m))
      (eval q (freeClearedCoefficient (2 : Fin 3) Q) / eval q (freeDenominator m)) := by
  have hd : eval (totalZeroTableMap m q) (commonDenominator m) ≠ 0 := by
    rw [← totalSubstitution_eval, totalSubstitution_commonDenominator]
    exact hreg
  have hc := actualPeriod_commonDenominator_rightCoefficients2 (totalZeroTableMap m q) Q hq hd
  simp_rw [← totalSubstitution_eval, totalSubstitution_commonDenominator] at hc
  exact hc

/-- The previous actual nonconsecutive divisibility survives this precise quotient. -/
theorem free_actual_nonconsecutive_remainder_zero {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m) (hn : ¬ clusterConsecutive Q I) :
    freeClusterRemainder I (freeClearedCoefficient w Q) = 0 := by
  apply (freeClusterSigma_dvd_iff_remainder_zero I _).mp
  have hd := (totalSubstitution m).map_dvd (nonconsecutive_clearedCoefficient_divisibility w Q I hn)
  change totalSubstitution m (clusterSigma I) ∣ totalSubstitution m (clearedCoefficient w Q) at hd
  rw [totalSubstitution_clusterSigma] at hd
  exact hd

/-- OPEN comparison input: all explicitly displayed free-ring difference remainders. -/
theorem free_actualDifference_zero_of_negative_weight {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (R : FreePolynomial m)
    (hR : R.IsHomogeneous (w.val + (Fintype.card (ProperCluster m) - m))) (hw : w.val < m)
    (hrem : ∀ I : ProperCluster m, freeClusterRemainder I (freeClearedCoefficient w Q - R) = 0) :
    freeClearedCoefficient w Q = R :=
  sub_eq_zero.mp (free_negative_weight_zero_of_remainders_zero _
    ((freeClearedCoefficient_homogeneous w Q).sub hR) hw hrem)

end YMEYM.FinitePairActualCoefficients20261008
