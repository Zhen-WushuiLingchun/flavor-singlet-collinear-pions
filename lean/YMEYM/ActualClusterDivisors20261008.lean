import YMEYM.ActualSubtreeClusters20261008
import YMEYM.LinearDivisorCriterion255
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Divisors in the original independent finite pair-table polynomial ring.
No momentum conservation or on-shell ideal is imposed in this file. -/
noncomputable section
namespace YMEYM.ActualClusterDivisors20261008
set_option autoImplicit false
set_option maxHeartbeats 4000000
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualSubtreeClusters20261008
open YMEYM.LinearDivisorCriterion255

abbrev PairPolynomial (m : ℕ) := MvPolynomial (CommonPair m) ℂ

def clusterIndicator {m : ℕ} (I : ProperCluster m) (ab : CommonPair m) : ℂ :=
  if I.val.val.1.val ≤ ab.val.1.val ∧ ab.val.2.val ≤ I.val.val.2.val then 1 else 0

def clusterSigma {m : ℕ} (I : ProperCluster m) : PairPolynomial m :=
  linForm (clusterIndicator I)

theorem clusterIndicator_anchor {m : ℕ} (I : ProperCluster m) :
    clusterIndicator I I.val = 1 := by simp [clusterIndicator]

theorem clusterSigma_coeff {m : ℕ} (I : ProperCluster m) (ab : CommonPair m) :
    (clusterSigma I).coeff (Finsupp.single ab 1) = clusterIndicator I ab :=
  coeff_linForm _ _

theorem clusterSigma_ne_zero {m : ℕ} (I : ProperCluster m) : clusterSigma I ≠ 0 :=
  linForm_ne_zero _ I.val (by rw [clusterIndicator_anchor]; exact one_ne_zero)

theorem clusterSigma_prime {m : ℕ} (I : ProperCluster m) : Prime (clusterSigma I) :=
  linForm_prime _ I.val (by rw [clusterIndicator_anchor]; exact one_ne_zero)

theorem clusterSigma_not_unit {m : ℕ} (I : ProperCluster m) : ¬ IsUnit (clusterSigma I) :=
  (clusterSigma_prime I).not_isUnit

theorem clusterSigma_homogeneous {m : ℕ} (I : ProperCluster m) :
    (clusterSigma I).IsHomogeneous 1 := by
  exact IsHomogeneous.sum Finset.univ _ 1 (fun ab _ => isHomogeneous_C_mul_X _ _)

theorem clusterSigma_totalDegree {m : ℕ} (I : ProperCluster m) :
    (clusterSigma I).totalDegree = 1 :=
  (clusterSigma_homogeneous I).totalDegree (clusterSigma_ne_zero I)

theorem clusterSigma_constantCoeff {m : ℕ} (I : ProperCluster m) :
    constantCoeff (clusterSigma I) = 0 := constantCoeff_linForm _

theorem clusterSigma_proportional_iff {m : ℕ} (I J : ProperCluster m) (a : ℂ) :
    clusterSigma I = a • clusterSigma J ↔ I = J ∧ a = 1 := by
  constructor
  · intro h
    have hi := congrArg (fun p : PairPolynomial m => p.coeff (Finsupp.single I.val 1)) h
    have hj := congrArg (fun p : PairPolynomial m => p.coeff (Finsupp.single J.val 1)) h
    simp only [coeff_smul, clusterSigma_coeff, clusterIndicator_anchor, smul_eq_mul] at hi hj
    have hJI : J.val.val.1.val ≤ I.val.val.1.val ∧ I.val.val.2.val ≤ J.val.val.2.val := by
      by_contra hn
      rw [clusterIndicator, ite_eq_right hn, mul_zero] at hi
      exact one_ne_zero hi
    have ha : a = 1 := by
      rw [clusterIndicator, ite_eq_left hJI, mul_one] at hi
      exact hi.symm
    have hIJ : I.val.val.1.val ≤ J.val.val.1.val ∧ J.val.val.2.val ≤ I.val.val.2.val := by
      by_contra hn
      rw [clusterIndicator, ite_eq_right hn, mul_one, ha] at hj
      exact zero_ne_one hj
    refine ⟨?_, ha⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> omega
  · rintro ⟨rfl, rfl⟩
    simp

theorem clusterSigma_not_proportional {m : ℕ} (I J : ProperCluster m) (hne : I ≠ J)
    (a : ℂ) : clusterSigma I ≠ a • clusterSigma J :=
  fun h => hne ((clusterSigma_proportional_iff I J a).mp h).1

theorem clusterSigma_not_dvd {m : ℕ} (I J : ProperCluster m) (hne : I ≠ J) :
    ¬ clusterSigma I ∣ clusterSigma J := by
  intro h
  obtain ⟨a, ha⟩ := (linForm_dvd_linForm_iff (clusterIndicator I) (clusterIndicator J)
    I.val (by rw [clusterIndicator_anchor]; exact one_ne_zero)).mp h
  exact clusterSigma_not_proportional J I hne.symm a ha

theorem clusterSigma_relPrime {m : ℕ} (I J : ProperCluster m) (hne : I ≠ J) :
    IsRelPrime (clusterSigma I) (clusterSigma J) :=
  (clusterSigma_prime I).irreducible.isRelPrime_iff_not_dvd.mpr (clusterSigma_not_dvd I J hne)

theorem dimension_le_all_cluster_card (m : ℕ) : m ≤ Fintype.card (ProperCluster m) := by
  let f : Fin m → ProperCluster m := fun i =>
    ⟨⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by change i.val < i.val + 1; omega⟩,
      Or.inr (by change i.val + 1 ≠ m + 1; have hi := i.isLt; omega)⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun I : ProperCluster m => I.val.val.1.val) h)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

def commonDenominator (m : ℕ) : PairPolynomial m := ∏ I : ProperCluster m, clusterSigma I

theorem commonDenominator_ne_zero (m : ℕ) : commonDenominator m ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun I _ => clusterSigma_ne_zero I)

theorem commonDenominator_homogeneous (m : ℕ) :
    (commonDenominator m).IsHomogeneous (Fintype.card (ProperCluster m)) := by
  simpa only [commonDenominator, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
    (IsHomogeneous.prod Finset.univ clusterSigma (fun _ => 1)
      (fun I _ => clusterSigma_homogeneous I))

theorem commonDenominator_totalDegree (m : ℕ) :
    (commonDenominator m).totalDegree = Fintype.card (ProperCluster m) :=
  (commonDenominator_homogeneous m).totalDegree (commonDenominator_ne_zero m)

theorem commonDenominator_squarefree (m : ℕ) : Squarefree (commonDenominator m) := by
  exact Finset.squarefree_prod_of_pairwise_isCoprime
    (fun I _ J _ hIJ => clusterSigma_relPrime I J hIJ)
    (fun I _ => (clusterSigma_prime I).squarefree)

theorem clusterSigma_sq_not_dvd {m : ℕ} (I : ProperCluster m) :
    ¬ clusterSigma I ^ 2 ∣ commonDenominator m := by
  intro h
  exact clusterSigma_not_unit I ((commonDenominator_squarefree m) _ (by simpa only [pow_two] using h))

theorem commonDenominator_zero : commonDenominator 0 = 1 := by
  have := properCluster_zero_empty
  exact Finset.prod_empty

/-- Literal hyperplane remainder, with the endpoint pair as a coefficient-one pivot. -/
def clusterRemainder {m : ℕ} (I : ProperCluster m) (N : PairPolynomial m) : PairPolynomial m :=
  psi (clusterIndicator I) I.val N

theorem clusterSigma_dvd_iff_remainder_zero {m : ℕ} (I : ProperCluster m)
    (N : PairPolynomial m) : clusterSigma I ∣ N ↔ clusterRemainder I N = 0 :=
  dvd_iff_psi_eq_zero _ _ (by rw [clusterIndicator_anchor]; exact one_ne_zero) _

/-- This implication does not establish its remainder-vanishing inputs. -/
theorem commonDenominator_dvd_of_remainders_zero {m : ℕ} (N : PairPolynomial m)
    (h : ∀ I : ProperCluster m, clusterRemainder I N = 0) : commonDenominator m ∣ N := by
  have hd := prod_pow_dvd Finset.univ clusterSigma (fun _ => 1) N
    (fun I _ => (clusterSigma_totalDegree I).le)
    (fun I _ => clusterSigma_constantCoeff I)
    (fun I _ => clusterSigma_ne_zero I)
    (fun I _ J _ hn a => clusterSigma_not_proportional I J hn a)
    (fun I _ => by simpa only [pow_one] using (clusterSigma_dvd_iff_remainder_zero I N).mpr (h I))
  simpa only [commonDenominator, pow_one] using hd

end YMEYM.ActualClusterDivisors20261008
