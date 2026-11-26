import YMEYM.ChannelOpenRemainder20261008

/-! An explicit literal cut table. Free entries are one except that the actual
cut endpoint pair is reduced by the number of pairs inside the cut interval.
The global extreme is removed only by the accepted totalZeroTableMap. -/
noncomputable section
namespace YMEYM.CutPositiveWitness20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial
open scoped BigOperators
open YMEYM.LinearDivisorCriterion255 YMEYM.ActualPeriodTransport20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.FinitePairActualCoefficients20261008 YMEYM.ChannelOpenRemainder20261008

/-- Literal inclusive interval containment: I is contained in J. -/
def intervalContained {m : ℕ} (I J : ProperCluster m) : Prop :=
  J.val.val.1.val ≤ I.val.val.1.val ∧ I.val.val.2.val ≤ J.val.val.2.val

/-- Stronger sufficient compatibility permits two label intervals to share
one endpoint. It is not identified with exact actual tree compatibility. -/
def CutCompatible {m : ℕ} (I J : ProperCluster m) : Prop :=
  intervalContained I J ∨ intervalContained J I ∨
    I.val.val.2.val ≤ J.val.val.1.val ∨ J.val.val.2.val ≤ I.val.val.1.val

/-- The accepted actual nesting/strict-disjoint geometry is included in the
stronger sufficient relation; no claim of the converse is made. -/
theorem cutCompatible_of_actual_bounds {m : ℕ} (I J : ProperCluster m)
    (hgeom : (I.val.val.1 ≤ J.val.val.1 ∧ J.val.val.2 ≤ I.val.val.2) ∨
      (J.val.val.1 ≤ I.val.val.1 ∧ I.val.val.2 ≤ J.val.val.2) ∨
      I.val.val.2 < J.val.val.1 ∨ J.val.val.2 < I.val.val.1) : CutCompatible I J := by
  simp only [Fin.le_def, Fin.lt_def] at hgeom
  unfold CutCompatible intervalContained
  omega

theorem shared_endpoint_intersection_subsingleton {m : ℕ} (I J : ProperCluster m)
    (hsep : I.val.val.2.val ≤ J.val.val.1.val ∨ J.val.val.2.val ≤ I.val.val.1.val) :
    ∀ a ∈ clusterPoints I ∩ clusterPoints J,
      ∀ b ∈ clusterPoints I ∩ clusterPoints J, a = b := by
  intro a ha b hb
  have haI := (clusterPoints_mem I a).mp (Finset.mem_inter.mp ha).1
  have haJ := (clusterPoints_mem J a).mp (Finset.mem_inter.mp ha).2
  have hbI := (clusterPoints_mem I b).mp (Finset.mem_inter.mp hb).1
  have hbJ := (clusterPoints_mem J b).mp (Finset.mem_inter.mp hb).2
  apply Fin.ext
  omega

/-- Exactly the original free pairs wholly inside this finite interval. -/
def insidePairs {m : ℕ} (I : ProperCluster m) : Finset (FreePair m) :=
  Finset.univ.filter (fun ab => I.val.val.1.val ≤ ab.val.val.1.val ∧
    ab.val.val.2.val ≤ I.val.val.2.val)

theorem mem_insidePairs {m : ℕ} (I : ProperCluster m) (ab : FreePair m) :
    ab ∈ insidePairs I ↔ I.val.val.1.val ≤ ab.val.val.1.val ∧
      ab.val.val.2.val ≤ I.val.val.2.val := by simp [insidePairs]

theorem anchor_mem_insidePairs {m : ℕ} (I : ProperCluster m) :
    freeClusterAnchor I ∈ insidePairs I := by simp [mem_insidePairs, freeClusterAnchor]

theorem insidePairs_subset {m : ℕ} (I J : ProperCluster m) (hsub : intervalContained I J) :
    insidePairs I ⊆ insidePairs J := by
  intro ab hab
  rw [mem_insidePairs] at hab ⊢
  unfold intervalContained at hsub
  omega

theorem outer_anchor_not_inside {m : ℕ} (I J : ProperCluster m)
    (hsub : intervalContained I J) (hne : I ≠ J) : freeClusterAnchor J ∉ insidePairs I := by
  intro hab
  rw [mem_insidePairs] at hab
  unfold intervalContained at hsub
  apply hne
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> dsimp [freeClusterAnchor] at hab <;> omega

theorem insidePairs_card_strict {m : ℕ} (I J : ProperCluster m)
    (hsub : intervalContained I J) (hne : I ≠ J) : (insidePairs I).card < (insidePairs J).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨insidePairs_subset I J hsub, ?_⟩
  intro heq
  have ha := anchor_mem_insidePairs J
  rw [← heq] at ha
  exact outer_anchor_not_inside I J hsub hne ha

def clusterMass {m : ℕ} (I : ProperCluster m) : ℂ :=
  eval (fun _ : FreePair m => 1) (freeClusterSigma I)

/-- The correction is exactly the number of original pairs inside I. -/
theorem clusterMass_card {m : ℕ} (I : ProperCluster m) :
    clusterMass I = ((insidePairs I).card : ℂ) := by
  calc
    clusterMass I = ∑ _ab ∈ insidePairs I, (1 : ℂ) := by
      rw [clusterMass, freeClusterSigma, eval_linForm, insidePairs, Finset.sum_filter]
      simp [freeClusterIndicator, clusterIndicator]
    _ = _ := by simp

/-- The same correction also equals the complete ORIGINAL finite pair sum
inside I; no extreme pair occurs because I is proper. -/
theorem clusterMass_original_pairs_sum {m : ℕ} (I : ProperCluster m) :
    clusterMass I = ∑ ab : CommonPair m, clusterIndicator I ab := by
  rw [clusterMass, freeClusterSigma_ones_eval, clusterSigma, eval_linForm]
  simp [YMEYM.ActualPeriodAssembly20261007.onesParameter]

theorem clusterMass_positive {m : ℕ} (I : ProperCluster m) : 0 < (clusterMass I).re := by
  rw [clusterMass_card]
  simpa using (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, anchor_mem_insidePairs I⟩) :
    (0 : ℝ) < ((insidePairs I).card : ℝ))

theorem clusterMass_difference_positive {m : ℕ} (I J : ProperCluster m)
    (hsub : intervalContained I J) (hne : I ≠ J) : 0 < (clusterMass J - clusterMass I).re := by
  rw [clusterMass_card, clusterMass_card, Complex.sub_re]
  simp only [Complex.natCast_re]
  exact sub_pos.mpr (by exact_mod_cast insidePairs_card_strict I J hsub hne)

/-- All free entries are one, with only I's actual endpoint pair corrected. -/
def cutWitness {m : ℕ} (I : ProperCluster m) : FreeParameter m :=
  fun ab => 1 - if ab = freeClusterAnchor I then clusterMass I else 0

theorem cutWitness_anchor {m : ℕ} (I : ProperCluster m) :
    cutWitness I (freeClusterAnchor I) = 1 - ((insidePairs I).card : ℂ) := by
  simp [cutWitness, clusterMass_card]

theorem cutWitness_other_entry {m : ℕ} (I : ProperCluster m) (ab : FreePair m)
    (hne : ab ≠ freeClusterAnchor I) : cutWitness I ab = 1 := by simp [cutWitness, hne]

theorem cutWitness_channel_eval {m : ℕ} (I J : ProperCluster m) :
    eval (cutWitness I) (freeClusterSigma J) =
      clusterMass J - freeClusterIndicator J (freeClusterAnchor I) * clusterMass I := by
  simp only [freeClusterSigma, eval_linForm, cutWitness, mul_sub, mul_one, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [clusterMass, freeClusterSigma, eval_linForm, mul_one]

theorem cutWitness_cut {m : ℕ} (I : ProperCluster m) :
    eval (cutWitness I) (freeClusterSigma I) = 0 := by
  rw [cutWitness_channel_eval, freeClusterIndicator_anchor]
  ring

/-- This particular witness is stronger: every other proper interval channel
has positive real part, even if it is not an actual tree-compatible channel. -/
theorem cutWitness_other_channels_positive {m : ℕ} (I J : ProperCluster m) (hne : J ≠ I) :
    0 < (eval (cutWitness I) (freeClusterSigma J)).re := by
  rw [cutWitness_channel_eval]
  by_cases hsub : intervalContained I J
  · have hcoeff : freeClusterIndicator J (freeClusterAnchor I) = 1 := by
      simp only [freeClusterIndicator, clusterIndicator, freeClusterAnchor]
      exact ite_eq_left hsub
    rw [hcoeff, one_mul]
    exact clusterMass_difference_positive I J hsub hne.symm
  · have hcoeff : freeClusterIndicator J (freeClusterAnchor I) = 0 := by
      simp only [freeClusterIndicator, clusterIndicator, freeClusterAnchor]
      exact ite_eq_right hsub
    rw [hcoeff, zero_mul, sub_zero]
    exact clusterMass_positive J

theorem cutWitness_total_pair_zero {m : ℕ} (I : ProperCluster m) :
    (∑ ab : CommonPair m, totalZeroTableMap m (cutWitness I) ab) = 0 := totalZeroTableMap_sum _

theorem cutWitness_original_anchor {m : ℕ} (I : ProperCluster m) :
    totalZeroTableMap m (cutWitness I) I.val = 1 - ((insidePairs I).card : ℂ) := by
  have ht := totalZeroTableMap_free (cutWitness I) (freeClusterAnchor I)
  exact ht.trans (cutWitness_anchor I)

theorem cutWitness_actual_channels {m : ℕ} (I J : ProperCluster m) :
    eval (totalZeroTableMap m (cutWitness I)) (clusterSigma J) =
      eval (cutWitness I) (freeClusterSigma J) := by
  rw [← totalSubstitution_eval, totalSubstitution_clusterSigma]

end YMEYM.CutPositiveWitness20261008
