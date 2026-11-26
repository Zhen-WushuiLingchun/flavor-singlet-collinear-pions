import YMEYM.HardAdlerIdentification20261016
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.CyclicPositionDerivation20261014
import YMEYM.HardAdlerJetProlongation20261016
import YMEYM.HardAdlerLowCovariance20261016
import YMEYM.JetFourierEvaluation20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-l6-action-adler-20261019/PureActionVariationWard20261019.lean`.
Original SHA-256 `4fc8d1e6e3c1b183176f4e8f8728d91dfa3e0bf95f6baaca7fded1300ba4595e`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.PureActionVariationWard20261019

open MvPolynomial
open TwoClosedSecondJetNoether20261014 ActionHardAdler20261016
open JetFourierEvaluation20261014 CyclicColorEvaluation20261014
open CyclicPositionDerivation20261014

noncomputable section

open scoped BigOperators Classical

variable {R A ι : Type*} [CommRing R] [Fintype A] [Fintype ι]

local notation "J" => Jet (R := R) (A := A) (ι := ι)

local notation "L" => Low (R := R) (A := A) (ι := ι)

def boundary (half : R) (M : L) (η : A → J) (a : A) (mu : ι) : J :=
  momentum half M a mu * η a + ∑ rho, q half M a mu rho * total rho (η a)

theorem boundary_divergence (half : R) (M : L) (η : A → J) (a : A) :
    (∑ mu, total mu (boundary half M η a mu)) =
      (∑ mu, total mu (momentum half M a mu))*η a +
        (∑ mu, p M a mu*total mu (η a)) +
          ∑ mu, ∑ rho, q half M a mu rho*total mu (total rho (η a)) := by
  simp only [boundary,map_add,map_sum,total_mul,Finset.sum_add_distrib]
  have hreorder : (∑ mu, ∑ rho, total mu (q half M a mu rho)*total rho (η a)) =
      ∑ mu, (∑ rho, total rho (q half M a mu rho))*total mu (η a) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro mu _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro rho _
    rw [q_symmetric half M a rho mu]
  rw [hreorder,←Finset.sum_mul]
  have hp : (∑ mu, momentum half M a mu*total mu (η a)) +
      (∑ mu, (∑ rho, total rho (q half M a mu rho))*total mu (η a)) =
        ∑ mu, p M a mu*total mu (η a) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro mu _
    simp only [momentum]
    ring
  calc
    _ = (∑ mu, total mu (momentum half M a mu))*η a +
        ((∑ mu, momentum half M a mu*total mu (η a)) +
        (∑ mu, (∑ rho, total rho (q half M a mu rho))*total mu (η a))) +
          ∑ mu, ∑ rho, q half M a mu rho*total mu (total rho (η a)) := by abel
    _ = _ := by rw [hp]

theorem first_variation (half : R) (hhalf : 2*half=1) (M : L) (η : A → J) :
    prolong η (embed M) = (∑ a, euler half M a*η a) +
      ∑ a, ∑ mu, total mu (boundary half M η a mu) := by
  have hsym (a : A) :
      (∑ mu, ∑ nu, rawQ M a mu nu*total nu (total mu (η a))) =
        ∑ mu, ∑ nu, q half M a mu nu*total mu (total nu (η a)) := by
    have hh := symmetrized_contraction half hhalf (fun mu nu => rawQ M a mu nu)
      (fun mu nu => total mu (total nu (η a)))
      (fun mu nu => total_commute mu nu (η a))
    change (∑ mu, ∑ nu, q half M a mu nu*total mu (total nu (η a))) =
      ∑ mu, ∑ nu, rawQ M a mu nu*total mu (total nu (η a)) at hh
    rw [hh]
    apply Finset.sum_congr rfl
    intro mu _
    apply Finset.sum_congr rfl
    intro nu _
    rw [total_commute]
  rw [prolong_embed_expand]
  simp only [boundary_divergence,euler,sub_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,hsym]
  ring

variable {n : ℕ}

theorem total_top_zero (ω : ι → Fin n → R) (x : A → Variables R n)
    (hω : ∀ mu, ∑ i, ω mu i = 0) (mu : ι) (F : J) :
    (evaluateJet ω x (total mu F)).coeff (allDegree n) = 0 := by
  rw [evaluateJet_total,coefficient_all_positionDeriv,hω mu,zero_mul]

theorem first_variation_top (half : R) (hhalf : 2*half=1) (M : L) (η : A → J)
    (ω : ι → Fin n → R) (x : A → Variables R n) (hω : ∀ mu, ∑ i, ω mu i = 0) :
    (evaluateJet ω x (prolong η (embed M))).coeff (allDegree n) =
      ∑ a, ((evaluateJet ω x (euler half M a))*(evaluateJet ω x (η a))).coeff (allDegree n) := by
  rw [first_variation half hhalf M η]
  simp only [map_add,map_sum,map_mul,MvPolynomial.coeff_add,MvPolynomial.coeff_sum]
  simp only [total_top_zero ω x hω,Finset.sum_const_zero,add_zero]

end

end YMEYM.PureActionVariationWard20261019

