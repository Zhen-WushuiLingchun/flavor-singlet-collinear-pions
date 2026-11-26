import YMEYM.CutPositiveWitness20261008

/-! A nonempty relatively open positive domain on the actual total-zero channel
hyperplane, excluding its own radial exponent. All other channel zero loci may
be removed while preserving nonemptiness. No full parent convergence cone,
additional physical quotient, or amplitude identity is asserted. -/
noncomputable section
namespace YMEYM.CutPositiveDomain20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial Set
open scoped Topology BigOperators
open YMEYM.LinearDivisorCriterion255 YMEYM.ActualPeriodTransport20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.FinitePairActualCoefficients20261008 YMEYM.ChannelOpenRemainder20261008
open YMEYM.CutPositiveWitness20261008

abbrev CutParameter {m : ℕ} (I : ProperCluster m) := CutPoint (freeClusterIndicator I)

def cutWitnessPoint {m : ℕ} (I : ProperCluster m) : CutParameter I :=
  ⟨cutWitness I, cutWitness_cut I⟩

/-- A stronger domain requiring every OTHER proper channel positive. The cut
itself is omitted by J!=I and remains identically zero. -/
def allOtherPositiveDomain {m : ℕ} (I : ProperCluster m) : Set (CutParameter I) :=
  {q | ∀ J : ProperCluster m, J ≠ I → 0 < (eval q.val (freeClusterSigma J)).re}

/-- Sufficient positivity for the stronger compatibility relation. Exact
actual nesting/strict-disjoint compatibility is covered by the bound lemma. -/
def compatiblePositiveDomain {m : ℕ} (I : ProperCluster m) : Set (CutParameter I) :=
  {q | ∀ J : ProperCluster m, J ≠ I → CutCompatible I J →
    0 < (eval q.val (freeClusterSigma J)).re}

theorem positive_channel_open {m : ℕ} (I J : ProperCluster m) :
    IsOpen {q : CutParameter I | 0 < (eval q.val (freeClusterSigma J)).re} :=
  isOpen_lt continuous_const
    (Complex.continuous_re.comp ((polynomial_evaluation_continuous _).comp continuous_subtype_val))

theorem allOtherPositiveDomain_isOpen {m : ℕ} (I : ProperCluster m) :
    IsOpen (allOtherPositiveDomain I) := by
  rw [allOtherPositiveDomain, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro J
  by_cases hne : J ≠ I
  · simpa [hne] using positive_channel_open I J
  · simp [hne]

theorem compatiblePositiveDomain_isOpen {m : ℕ} (I : ProperCluster m) :
    IsOpen (compatiblePositiveDomain I) := by
  rw [compatiblePositiveDomain, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro J
  by_cases hne : J ≠ I
  · by_cases hc : CutCompatible I J
    · simpa [hne, hc] using positive_channel_open I J
    · simp [hc]
  · simp [hne]

theorem allOtherPositiveDomain_subset_compatible {m : ℕ} (I : ProperCluster m) :
    allOtherPositiveDomain I ⊆ compatiblePositiveDomain I := fun _ hq J hJ _ => hq J hJ

theorem cutWitness_mem_allOtherPositive {m : ℕ} (I : ProperCluster m) :
    cutWitnessPoint I ∈ allOtherPositiveDomain I :=
  fun J hJ => cutWitness_other_channels_positive I J hJ

theorem compatiblePositiveDomain_nonempty {m : ℕ} (I : ProperCluster m) :
    (compatiblePositiveDomain I).Nonempty :=
  ⟨cutWitnessPoint I, allOtherPositiveDomain_subset_compatible I (cutWitness_mem_allOtherPositive I)⟩

/-- Literal nonvanishing of the full complement equals avoidance of every
other proper channel; the I factor has been removed exactly once. -/
theorem complement_regular_iff_all_other {m : ℕ} (I : ProperCluster m) (q : FreeParameter m) :
    eval q (freeChannelComplement I) ≠ 0 ↔
      ∀ J : ProperCluster m, J ≠ I → eval q (freeClusterSigma J) ≠ 0 := by
  rw [freeChannelComplement, map_prod, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- Every nonempty relative open domain on this channel has regular points;
otherwise the earlier open identity theorem contradicts the proved squarefree
complement divisor. No Baire or unproved physical domain claim is needed. -/
theorem cutOpen_inter_regular_nonempty {m : ℕ} (I : ProperCluster m)
    (U : Set (CutParameter I)) (hU : IsOpen U) (hne : U.Nonempty) :
    (U ∩ {q : CutParameter I | eval q.val (freeChannelComplement I) ≠ 0}).Nonempty := by
  by_contra hnot
  have hz : ∀ q ∈ U, eval q.val (freeChannelComplement I) = 0 := by
    intro q hq
    by_contra hn
    exact hnot ⟨q, hq, hn⟩
  apply freeChannelComplement_not_dvd I
  apply (freeClusterSigma_dvd_iff_remainder_zero I _).mpr
  exact remainder_zero_of_relative_open _ (freeClusterAnchor I)
    (by rw [freeClusterIndicator_anchor]; exact one_ne_zero) _ U hU hne hz

def regularCompatiblePositiveDomain {m : ℕ} (I : ProperCluster m) : Set (CutParameter I) :=
  compatiblePositiveDomain I ∩ {q | eval q.val (freeChannelComplement I) ≠ 0}

theorem regularCompatiblePositiveDomain_open_nonempty {m : ℕ} (I : ProperCluster m) :
    IsOpen (regularCompatiblePositiveDomain I) ∧ (regularCompatiblePositiveDomain I).Nonempty :=
  ⟨(compatiblePositiveDomain_isOpen I).inter (freeChannel_regular_domain I).1,
    cutOpen_inter_regular_nonempty I _ (compatiblePositiveDomain_isOpen I)
      (compatiblePositiveDomain_nonempty I)⟩

theorem cutWitness_complement_regular {m : ℕ} (I : ProperCluster m) :
    eval (cutWitness I) (freeChannelComplement I) ≠ 0 := by
  apply (complement_regular_iff_all_other I _).mpr
  intro J hJ hz
  have hp := cutWitness_other_channels_positive I J hJ
  rw [hz, Complex.zero_re] at hp
  exact lt_irrefl 0 hp

theorem cutWitness_mem_regularCompatible {m : ℕ} (I : ProperCluster m) :
    cutWitnessPoint I ∈ regularCompatiblePositiveDomain I :=
  ⟨allOtherPositiveDomain_subset_compatible I (cutWitness_mem_allOtherPositive I),
    cutWitness_complement_regular I⟩

/-- Directly consumable original finite pair-table existence. The total-pair
relation and cut zero are proved; no parent full cone is claimed. -/
theorem actual_cut_positive_regular_table {m : ℕ} (I : ProperCluster m) :
    ∃ q : CommonParameter m,
      (∑ ab : CommonPair m, q ab) = 0 ∧ eval q (clusterSigma I) = 0 ∧
      (∀ J : ProperCluster m, J ≠ I → CutCompatible I J → 0 < (eval q (clusterSigma J)).re) ∧
      (∀ J : ProperCluster m, J ≠ I → eval q (clusterSigma J) ≠ 0) := by
  let s := cutWitnessPoint I
  have hs := (cutWitness_mem_regularCompatible I).1
  have hreg := (cutWitness_mem_regularCompatible I).2
  refine ⟨totalZeroTableMap m s.val, totalZeroTableMap_sum _, ?_, ?_, ?_⟩
  · rw [← totalSubstitution_eval, totalSubstitution_clusterSigma]
    exact s.property
  · intro J hJ hc
    rw [← totalSubstitution_eval, totalSubstitution_clusterSigma]
    exact hs J hJ hc
  · intro J hJ
    rw [← totalSubstitution_eval, totalSubstitution_clusterSigma]
    exact (complement_regular_iff_all_other I s.val).mp hreg J hJ


/-- The same domains on the ORIGINAL finite table, imposing exactly total pair
sum zero and this channel zero, with the actual induced subspace topology. -/
abbrev ActualCutParameter {m : ℕ} (I : ProperCluster m) :=
  {q : CommonParameter m // (∑ ab : CommonPair m, q ab) = 0 ∧ eval q (clusterSigma I) = 0}

def originalChannelComplement {m : ℕ} (I : ProperCluster m) : PairPolynomial m :=
  ∏ J ∈ (Finset.univ : Finset (ProperCluster m)).erase I, clusterSigma J

theorem originalChannelComplement_substitution {m : ℕ} (I : ProperCluster m) :
    totalSubstitution m (originalChannelComplement I) = freeChannelComplement I := by
  simp only [originalChannelComplement, freeChannelComplement, map_prod, totalSubstitution_clusterSigma]

def originalPositiveDomain {m : ℕ} (I : ProperCluster m) : Set (ActualCutParameter I) :=
  {q | ∀ J : ProperCluster m, J ≠ I → CutCompatible I J → 0 < (eval q.val (clusterSigma J)).re}

def originalRegularPositiveDomain {m : ℕ} (I : ProperCluster m) : Set (ActualCutParameter I) :=
  originalPositiveDomain I ∩ {q | eval q.val (originalChannelComplement I) ≠ 0}

theorem originalPositiveDomain_isOpen {m : ℕ} (I : ProperCluster m) :
    IsOpen (originalPositiveDomain I) := by
  rw [originalPositiveDomain, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro J
  by_cases hne : J ≠ I
  · by_cases hc : CutCompatible I J
    · simpa [hne, hc] using
        (isOpen_lt continuous_const
          (Complex.continuous_re.comp ((polynomial_evaluation_continuous (clusterSigma J)).comp
            (continuous_subtype_val : Continuous (fun q : ActualCutParameter I => q.val)))))
    · simp [hc]
  · simp [hne]

theorem originalRegularPositiveDomain_isOpen {m : ℕ} (I : ProperCluster m) :
    IsOpen (originalRegularPositiveDomain I) :=
  (originalPositiveDomain_isOpen I).inter
    (isOpen_ne_fun ((polynomial_evaluation_continuous _).comp continuous_subtype_val) continuous_const)

def originalCutWitnessPoint {m : ℕ} (I : ProperCluster m) : ActualCutParameter I :=
  ⟨totalZeroTableMap m (cutWitness I), cutWitness_total_pair_zero I,
    by rw [cutWitness_actual_channels]; exact cutWitness_cut I⟩

theorem originalCutWitness_mem_regularPositive {m : ℕ} (I : ProperCluster m) :
    originalCutWitnessPoint I ∈ originalRegularPositiveDomain I := by
  constructor
  · intro J hJ _hc
    exact (cutWitness_actual_channels I J) ▸ cutWitness_other_channels_positive I J hJ
  · change eval (totalZeroTableMap m (cutWitness I)) (originalChannelComplement I) ≠ 0
    rw [← totalSubstitution_eval, originalChannelComplement_substitution]
    exact cutWitness_complement_regular I

/-- Nonempty relatively open positivity/regularity on the ORIGINAL simultaneous
total-zero and channel-zero hyperplane, certified by the explicit literal table. -/
theorem originalRegularPositiveDomain_open_nonempty {m : ℕ} (I : ProperCluster m) :
    IsOpen (originalRegularPositiveDomain I) ∧ (originalRegularPositiveDomain I).Nonempty :=
  ⟨originalRegularPositiveDomain_isOpen I, originalCutWitnessPoint I,
    originalCutWitness_mem_regularPositive I⟩

end YMEYM.CutPositiveDomain20261008
