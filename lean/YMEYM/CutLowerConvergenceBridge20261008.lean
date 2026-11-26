import YMEYM.CutPositiveDomain20261008
import YMEYM.LowerPairDomains20261008

/-! The stronger explicit cut-positive domain implies the ACTUAL remaining
facet Mellin positivity and the two ACTUAL lower convergence cones. Exact actual
compatibility is the accepted nesting/strict-disjoint definition; the stronger
relation is only sufficient. All tables and exponents retain the original pair
dictionary. No upper/lower integral or residue identity is asserted. -/
noncomputable section
namespace YMEYM.CutLowerConvergenceBridge20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008
open YMEYM.CutPositiveWitness20261008 YMEYM.CutPositiveDomain20261008
open YMEYM.LowerPairTables20261008 YMEYM.LowerCompatibleChannels20261008
open YMEYM.LowerFacetMellin20261008 YMEYM.LowerPairDomains20261008

/-- Literal named bridge from the frozen ACTUAL compatibility definition. -/
theorem actualCompatible_implies_CutCompatible {m : ℕ} (I J : ProperCluster m)
    (h : Compatible I J) : CutCompatible I J := cutCompatible_of_actual_bounds I J h

/-- Reuse the accepted original-pair clusterSigma_eval dictionary. -/
theorem fixedSigma_clusterSigma {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) :
    fixedSigma he hh k q = eval q (clusterSigma (fixedProperCluster he hh k)) := by
  rw [clusterSigma_eval, fixedProperCluster_points]
  rfl

/-- Every genuine nonradial facet channel is among the stronger positive
channels, by the accepted actual facet_remaining_compatible theorem. -/
theorem strongerPositive_implies_actualRemaining {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (q : CommonParameter (e + h - 1))
    (hp : ∀ J : ProperCluster (e + h - 1), J ≠ fixedProperCluster he hh k →
      CutCompatible (fixedProperCluster he hh k) J → 0 < (eval q (clusterSigma J)).re) :
    remainingPositive he hh k q := by
  intro d v hv
  obtain ⟨hc, hn⟩ := facet_remaining_compatible he hh k d v hv
  have hhigher := hp _ hn (actualCompatible_implies_CutCompatible _ _ hc)
  rwa [atlasCluster_sigma_eval] at hhigher

theorem originalPositive_lower_cones {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : ActualCutParameter (fixedProperCluster he hh k))
    (hp : q ∈ originalPositiveDomain (fixedProperCluster he hh k)) :
    externalTableMap he hh k q.val ∈ convergenceCone (e - 1) ∧
      internalTableMap he hh k q.val ∈ convergenceCone (h - 1) := by
  have hcut : fixedSigma he hh k q.val = 0 := by rw [fixedSigma_clusterSigma]; exact q.property.2
  exact (remainingPositive_iff_lower_cones he hh k q.val hcut).mp
    (strongerPositive_implies_actualRemaining he hh k q.val hp)

/-- Both lower actual tables have their full finite pair sums zero, from the
original total-zero and cut-zero conditions and the accepted table totals. -/
theorem originalPositive_lower_total_zero {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : ActualCutParameter (fixedProperCluster he hh k)) :
    (∑ ab : CommonPair (e - 1), externalTableMap he hh k q.val ab) = 0 ∧
      (∑ ab : CommonPair (h - 1), internalTableMap he hh k q.val ab) = 0 := by
  have hcut : fixedSigma he hh k q.val = 0 := by rw [fixedSigma_clusterSigma]; exact q.property.2
  rw [externalTable_total, internalTable_sum, q.property.1, hcut, sub_zero]
  exact ⟨rfl, rfl⟩

/-- The explicitly nonempty relatively open original cut domain is contained
in the precise actual remaining domain, with both genuine lower cones. -/
theorem originalRegularPositive_lower_dictionary {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (q : ActualCutParameter (fixedProperCluster he hh k))
    (hq : q ∈ originalRegularPositiveDomain (fixedProperCluster he hh k)) :
    actualRemainingMellinPositive k q.val ∧
      externalTableMap he hh k q.val ∈ convergenceCone (e - 1) ∧
      internalTableMap he hh k q.val ∈ convergenceCone (h - 1) := by
  have hp := strongerPositive_implies_actualRemaining he hh k q.val hq.1
  exact ⟨(remainingPositive_actual he hh k q.val).mp hp, originalPositive_lower_cones he hh k q hq.1⟩

/-- Nonempty OPEN domain supporting all future actual lower-period coefficient
applications, with its explicit original-table cut, total and regular constraints. -/
theorem lower_regular_cut_domain_nonempty {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) :
    ∃ q : CommonParameter (e + h - 1),
      (∑ ab : CommonPair (e + h - 1), q ab) = 0 ∧ fixedSigma he hh k q = 0 ∧
      actualRemainingMellinPositive k q ∧
      externalTableMap he hh k q ∈ convergenceCone (e - 1) ∧
      internalTableMap he hh k q ∈ convergenceCone (h - 1) ∧
      eval q (originalChannelComplement (fixedProperCluster he hh k)) ≠ 0 := by
  let q := originalCutWitnessPoint (fixedProperCluster he hh k)
  have hq := originalCutWitness_mem_regularPositive (fixedProperCluster he hh k)
  have hl := originalRegularPositive_lower_dictionary he hh k q hq
  refine ⟨q.val, q.property.1, ?_, hl.1, hl.2.1, hl.2.2, hq.2⟩
  rw [fixedSigma_clusterSigma]
  exact q.property.2

end YMEYM.CutLowerConvergenceBridge20261008
