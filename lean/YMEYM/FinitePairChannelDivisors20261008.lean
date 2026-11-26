import YMEYM.FinitePairQuotient20261008

/-! Proper interval channels contain no extreme variable. Their images are
explicit nonzero linear forms in the free coordinate ring. Primeness is proved
there by the accepted linear divisor criterion; association is reflected by
the exact section. No further physical quotient is included. -/
noncomputable section
namespace YMEYM.FinitePairChannelDivisors20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.LinearDivisorCriterion255

def freeClusterAnchor {m : ℕ} (I : ProperCluster m) : FreePair m :=
  ⟨I.val, (properCluster_iff_not_whole I.val).mp I.property⟩

theorem properCluster_extreme_coefficient_zero {m : ℕ} (I : ProperCluster m) :
    clusterIndicator I (wholeFinitePair m) = 0 := by
  unfold clusterIndicator
  apply ite_eq_right
  intro h
  have ha := I.val.val.1.isLt
  have hb := I.val.val.2.isLt
  rcases I.property with hi | hi <;> simp only [wholeFinitePair, Fin.val_zero, Fin.val_last] at h <;> omega

def freeClusterIndicator {m : ℕ} (I : ProperCluster m) (ab : FreePair m) : ℂ :=
  clusterIndicator I ab.val

def freeClusterSigma {m : ℕ} (I : ProperCluster m) : FreePolynomial m :=
  linForm (freeClusterIndicator I)

theorem freeClusterIndicator_anchor {m : ℕ} (I : ProperCluster m) :
    freeClusterIndicator I (freeClusterAnchor I) = 1 := clusterIndicator_anchor I

theorem freeSection_clusterSigma {m : ℕ} (I : ProperCluster m) :
    freeSection m (freeClusterSigma I) = clusterSigma I := by
  rw [freeClusterSigma, linForm, clusterSigma, linForm, sum_pairs_split]
  simp only [map_sum, map_mul, freeSection, rename_C, rename_X,
    freeClusterIndicator, properCluster_extreme_coefficient_zero, C_0, zero_mul, zero_add]

theorem totalSubstitution_clusterSigma {m : ℕ} (I : ProperCluster m) :
    totalSubstitution m (clusterSigma I) = freeClusterSigma I := by
  rw [← freeSection_clusterSigma I, totalSubstitution_freeSection_apply]

/-- Prime is established in the actual free polynomial ring, not transported through a quotient. -/
theorem freeClusterSigma_prime {m : ℕ} (I : ProperCluster m) : Prime (freeClusterSigma I) :=
  linForm_prime _ (freeClusterAnchor I) (by rw [freeClusterIndicator_anchor]; exact one_ne_zero)

theorem freeClusterSigma_ne_zero {m : ℕ} (I : ProperCluster m) : freeClusterSigma I ≠ 0 :=
  (freeClusterSigma_prime I).ne_zero

theorem freeClusterSigma_not_unit {m : ℕ} (I : ProperCluster m) : ¬ IsUnit (freeClusterSigma I) :=
  (freeClusterSigma_prime I).not_isUnit

theorem freeClusterSigma_homogeneous {m : ℕ} (I : ProperCluster m) :
    (freeClusterSigma I).IsHomogeneous 1 :=
  IsHomogeneous.sum Finset.univ _ 1 (fun _ab _ => isHomogeneous_C_mul_X _ _)

theorem freeClusterSigma_totalDegree {m : ℕ} (I : ProperCluster m) :
    (freeClusterSigma I).totalDegree = 1 :=
  (freeClusterSigma_homogeneous I).totalDegree (freeClusterSigma_ne_zero I)

theorem freeClusterSigma_constantCoeff {m : ℕ} (I : ProperCluster m) :
    constantCoeff (freeClusterSigma I) = 0 := constantCoeff_linForm _

theorem freeClusterSigma_proportional_iff {m : ℕ} (I J : ProperCluster m) (a : ℂ) :
    freeClusterSigma I = a • freeClusterSigma J ↔ I = J ∧ a = 1 := by
  constructor
  · intro h
    have he := congrArg (freeSection m) h
    rw [map_smul, freeSection_clusterSigma, freeSection_clusterSigma] at he
    exact (clusterSigma_proportional_iff I J a).mp he
  · rintro ⟨rfl, rfl⟩
    simp

theorem freeClusterSigma_not_proportional {m : ℕ} (I J : ProperCluster m) (hne : I ≠ J)
    (a : ℂ) : freeClusterSigma I ≠ a • freeClusterSigma J :=
  fun h => hne ((freeClusterSigma_proportional_iff I J a).mp h).1

theorem freeClusterSigma_not_dvd {m : ℕ} (I J : ProperCluster m) (hne : I ≠ J) :
    ¬ freeClusterSigma I ∣ freeClusterSigma J := by
  intro hd
  have he := (freeSection m).map_dvd hd
  change freeSection m (freeClusterSigma I) ∣ freeSection m (freeClusterSigma J) at he
  rw [freeSection_clusterSigma, freeSection_clusterSigma] at he
  exact clusterSigma_not_dvd I J hne he

theorem freeClusterSigma_associated_iff {m : ℕ} (I J : ProperCluster m) :
    Associated (freeClusterSigma I) (freeClusterSigma J) ↔ I = J := by
  constructor
  · intro h
    by_contra hn
    exact freeClusterSigma_not_dvd I J hn h.dvd
  · rintro rfl
    exact Associated.refl _

theorem freeClusterSigma_relPrime {m : ℕ} (I J : ProperCluster m) (hne : I ≠ J) :
    IsRelPrime (freeClusterSigma I) (freeClusterSigma J) :=
  (freeClusterSigma_prime I).irreducible.isRelPrime_iff_not_dvd.mpr (freeClusterSigma_not_dvd I J hne)

def freeDenominator (m : ℕ) : FreePolynomial m := ∏ I : ProperCluster m, freeClusterSigma I

theorem totalSubstitution_commonDenominator (m : ℕ) :
    totalSubstitution m (commonDenominator m) = freeDenominator m := by
  simp only [commonDenominator, freeDenominator, map_prod, totalSubstitution_clusterSigma]

theorem freeDenominator_ne_zero (m : ℕ) : freeDenominator m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun I _ => freeClusterSigma_ne_zero I)

theorem freeDenominator_homogeneous (m : ℕ) :
    (freeDenominator m).IsHomogeneous (Fintype.card (ProperCluster m)) := by
  simpa only [freeDenominator, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] using
    IsHomogeneous.prod Finset.univ freeClusterSigma (fun _ => 1)
      (fun I _ => freeClusterSigma_homogeneous I)

theorem freeDenominator_totalDegree (m : ℕ) :
    (freeDenominator m).totalDegree = Fintype.card (ProperCluster m) :=
  (freeDenominator_homogeneous m).totalDegree (freeDenominator_ne_zero m)

theorem freeDenominator_squarefree (m : ℕ) : Squarefree (freeDenominator m) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun I _ J _ hIJ => freeClusterSigma_relPrime I J hIJ)
    (fun I _ => (freeClusterSigma_prime I).squarefree)

theorem freeClusterSigma_sq_not_dvd {m : ℕ} (I : ProperCluster m) :
    ¬ freeClusterSigma I ^ 2 ∣ freeDenominator m := by
  intro h
  exact freeClusterSigma_not_unit I ((freeDenominator_squarefree m) _ (by simpa only [pow_two] using h))

def freeClusterRemainder {m : ℕ} (I : ProperCluster m) (N : FreePolynomial m) : FreePolynomial m :=
  psi (freeClusterIndicator I) (freeClusterAnchor I) N

theorem freeClusterSigma_dvd_iff_remainder_zero {m : ℕ} (I : ProperCluster m)
    (N : FreePolynomial m) : freeClusterSigma I ∣ N ↔ freeClusterRemainder I N = 0 :=
  dvd_iff_psi_eq_zero _ _ (by rw [freeClusterIndicator_anchor]; exact one_ne_zero) _

theorem freeDenominator_dvd_of_remainders_zero {m : ℕ} (N : FreePolynomial m)
    (h : ∀ I : ProperCluster m, freeClusterRemainder I N = 0) : freeDenominator m ∣ N := by
  have hd := prod_pow_dvd Finset.univ freeClusterSigma (fun _ => 1) N
    (fun I _ => (freeClusterSigma_totalDegree I).le)
    (fun I _ => freeClusterSigma_constantCoeff I)
    (fun I _ => freeClusterSigma_ne_zero I)
    (fun I _ J _ hn a => freeClusterSigma_not_proportional I J hn a)
    (fun I _ => by simpa only [pow_one] using (freeClusterSigma_dvd_iff_remainder_zero I N).mpr (h I))
  simpa only [freeDenominator, pow_one] using hd

theorem free_negative_weight_zero_of_remainders_zero {m w : ℕ} (N : FreePolynomial m)
    (hN : N.IsHomogeneous (w + (Fintype.card (ProperCluster m) - m))) (hw : w < m)
    (hrem : ∀ I : ProperCluster m, freeClusterRemainder I N = 0) : N = 0 := by
  by_contra hn
  have hd := totalDegree_le_of_dvd_of_isDomain (freeDenominator_dvd_of_remainders_zero N hrem) hn
  rw [freeDenominator_totalDegree] at hd
  have hb := hN.totalDegree_le
  have hm := dimension_le_all_cluster_card m
  omega

theorem freeDenominator_zero : freeDenominator 0 = 1 := by
  have := properCluster_zero_empty
  exact Finset.prod_empty

end YMEYM.FinitePairChannelDivisors20261008
