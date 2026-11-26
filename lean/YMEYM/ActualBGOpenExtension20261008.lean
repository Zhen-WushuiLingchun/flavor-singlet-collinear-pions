import YMEYM.ActualBGContactUniqueness20261008

/-! Genuine nonempty complex open regular domain, contained in the original
convergence cone after ONLY total-pair-zero substitution. An equality proved on
that cone extends to the literal polynomial, hence all regular complex tables.
No low-point integral/BG seed equality is introduced as a proved fact here. -/
noncomputable section
namespace YMEYM.ActualBGOpenExtension20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open MvPolynomial Set
open scoped Topology BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008 YMEYM.ActualPeriodPoleRemoval20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.FinitePairActualCoefficients20261008 YMEYM.ChannelOpenRemainder20261008
open YMEYM.BGRawPhase20261008 YMEYM.ActualBGContactUniqueness20261008

/-- All actual proper interval channels positive in the sole total-zero free ring. -/
def positiveFreeDomain (m : ℕ) : Set (FreeParameter m) :=
  {q | ∀ I : ProperCluster m, 0 < (eval q (freeClusterSigma I)).re}

theorem positiveFreeDomain_isOpen (m : ℕ) : IsOpen (positiveFreeDomain m) := by
  rw [positiveFreeDomain, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro I
  exact isOpen_lt continuous_const (Complex.continuous_re.comp (polynomial_evaluation_continuous _))

theorem positiveFreeDomain_nonempty (m : ℕ) : (positiveFreeDomain m).Nonempty := by
  refine ⟨fun _ => 1, fun I => ?_⟩
  rw [freeClusterSigma_ones_eval]
  exact clusterSigma_ones_positive I

theorem positiveFreeDomain_regular {m : ℕ} (q : FreeParameter m)
    (hq : q ∈ positiveFreeDomain m) : eval q (freeDenominator m) ≠ 0 := by
  rw [freeDenominator, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro I _ hz
  have hp := hq I
  rw [hz, Complex.zero_re] at hp
  exact lt_irrefl 0 hp

/-- Positivity is verified against every original atlas Mellin channel. -/
theorem positiveFreeDomain_subset_actual_cone {m : ℕ} (q : FreeParameter m)
    (hq : q ∈ positiveFreeDomain m) : totalZeroTableMap m q ∈ convergenceCone m := by
  intro S v
  rw [← atlasCluster_sigma_eval, ← totalSubstitution_eval, totalSubstitution_clusterSigma]
  exact hq (atlasCluster S v)

/-- Any genuine coefficient equality on a nonempty open regular domain yields
the literal actual-minus-BG polynomial identity; no per-channel inputs are needed. -/
theorem actual_BG_polynomial_zero_of_open {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (U : Set (FreeParameter m))
    (hU : IsOpen U) (hne : U.Nonempty)
    (hreg : ∀ q ∈ U, eval q (freeDenominator m) ≠ 0)
    (heq : ∀ q ∈ U, actualCoefficient w (totalZeroTableMap m q) Q =
      rawBGCoefficient (totalZeroTableMap m q) Q w) : actualBGDifference w Q = 0 := by
  apply polynomial_zero_of_nonempty_open _ U hU hne
  intro q hq
  have hz : eval q (actualBGDifference w Q) / eval q (freeDenominator m) = 0 := by
    rw [← actual_BG_difference_quotient w Q q (hreg q hq), heq q hq, sub_self]
  exact (div_eq_zero_iff).mp hz |>.resolve_right (hreg q hq)

/-- The original convergence-cone seed, when separately proved, extends to all
complex regular total-zero tables. The actual phase and zeta normalization are unchanged. -/
theorem actual_BG_polynomial_zero_of_actual_cone {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m))
    (hseed : ∀ q : FreeParameter m, totalZeroTableMap m q ∈ convergenceCone m →
      eval q (freeDenominator m) ≠ 0 → actualCoefficient w (totalZeroTableMap m q) Q =
        rawBGCoefficient (totalZeroTableMap m q) Q w) : actualBGDifference w Q = 0 := by
  apply actual_BG_polynomial_zero_of_open w Q (positiveFreeDomain m)
    (positiveFreeDomain_isOpen m) (positiveFreeDomain_nonempty m)
    (fun q hq => positiveFreeDomain_regular q hq)
  intro q hq
  exact hseed q (positiveFreeDomain_subset_actual_cone q hq) (positiveFreeDomain_regular q hq)

theorem actual_BG_regular_equality_of_actual_cone {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m))
    (hseed : ∀ q : FreeParameter m, totalZeroTableMap m q ∈ convergenceCone m →
      eval q (freeDenominator m) ≠ 0 → actualCoefficient w (totalZeroTableMap m q) Q =
        rawBGCoefficient (totalZeroTableMap m q) Q w)
    (q : FreeParameter m) (hq : eval q (freeDenominator m) ≠ 0) :
    actualCoefficient w (totalZeroTableMap m q) Q = rawBGCoefficient (totalZeroTableMap m q) Q w := by
  apply sub_eq_zero.mp
  rw [actual_BG_difference_quotient w Q q hq, actual_BG_polynomial_zero_of_actual_cone w Q hseed,
    map_zero, zero_div]

/-- A proved cone anchor at the explicit regular all-free-ones table removes
the degree-zero contact; no hidden five-point contact assumption remains. -/
theorem actual_BG_contact_unique_of_positive_anchor {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (hw : w.val = m)
    (hchannels : ∀ I : ProperCluster m, freeClusterRemainder I (actualBGDifference w Q) = 0)
    (hseed : actualCoefficient w (totalZeroTableMap m (fun _ => 1)) Q =
      rawBGCoefficient (totalZeroTableMap m (fun _ => 1)) Q w)
    (q : FreeParameter m) (hq : eval q (freeDenominator m) ≠ 0) :
    actualCoefficient w (totalZeroTableMap m q) Q = rawBGCoefficient (totalZeroTableMap m q) Q w :=
  actual_BG_contact_unique_of_anchor w Q hw hchannels _ (freeDenominator_ones_ne_zero m) hseed q hq

/-- Explicit critical five-point weight-two adapter, retaining actualC2 itself. -/
theorem actual_five_point_weight_two_unique_of_positive_anchor
    (Q : Equiv.Perm (CommonPoint 2))
    (hchannels : ∀ I : ProperCluster 2, freeClusterRemainder I (actualBGDifference (2 : Fin 3) Q) = 0)
    (hseed : actualC2 (totalZeroTableMap 2 (fun _ => 1)) Q =
      rawBGCoefficient (totalZeroTableMap 2 (fun _ => 1)) Q (2 : Fin 3))
    (q : FreeParameter 2) (hq : eval q (freeDenominator 2) ≠ 0) :
    actualC2 (totalZeroTableMap 2 q) Q = rawBGCoefficient (totalZeroTableMap 2 q) Q (2 : Fin 3) :=
  actual_BG_contact_unique_of_positive_anchor 2 Q rfl hchannels hseed q hq

end YMEYM.ActualBGOpenExtension20261008
end
