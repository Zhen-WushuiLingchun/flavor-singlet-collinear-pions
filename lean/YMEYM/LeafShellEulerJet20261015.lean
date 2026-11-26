import YMEYM.PhysicalEulerJet20261015
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.ConcreteOddArcField20261015
import YMEYM.CyclicEulerUniqueness20261015
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.RegularDomainWitness20261015
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/two-chi-physical-euler-20261015/LeafShellEulerJet20261015.lean`.
Original SHA-256 `79938e966f276a68f6cfc237b6358181c1c33bbfa9e7b6d847ba6955e3cae7b0`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.LeafShellEulerJet20261015

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CyclicEulerUniqueness20261015
open YMEYM.PhysicalEulerJet20261015
open YMEYM.ConcreteOddArcField20261015
open YMEYM.RegularDomainWitness20261015
open YMEYM.ActualArcEulerOddSplits20261015 (metricSquare)

noncomputable section

section LowOrders

variable {R c ι P : Type*} [CommRing R] [Fintype c] [Fintype ι] [Fintype P]

theorem zeroConstant_Euler_low_zero (g : ι → ι → R) (hg : ∀ mu nu, g mu nu=g nu mu)
    (ii half third coupling : R) (hhalf : 2*half=1) (cutoff : ℕ) (hcutoff : 2 ≤ cutoff)
    (omega : ι → P → R) (x : (c×c) → MvPolynomial P R)
    (hx : ∀ a, ZeroConstant (x a))
    (hleaf : ∀ i, kineticChannel g omega (Finsupp.single i 1)=0)
    (a : c×c) (d : P →₀ ℕ) (hd : degree d ≤ 1) :
    actualEulerCoefficient half (finiteCayleyAction g ii half third coupling cutoff) omega x a d=0 := by
  have he := actual_paired_Euler_coefficient_decomposition half hhalf g hg Prod.swap transpose_involutive
    (finiteCayleyInteraction g ii half third coupling cutoff) omega x (Prod.swap a) d
  simp only [Prod.swap_swap] at he
  rw [actual_finite_Cayley_decomposition _ _ _ _ _ _ hcutoff,he]
  have hnon : actualEulerCoefficient half (finiteCayleyInteraction g ii half third coupling cutoff)
      omega x a d=0 :=
    nonlinear_no_linear_coefficient (modeJetValue omega x) (modeJetValue_zeroConstant omega x hx)
      (euler half (finiteCayleyInteraction g ii half third coupling cutoff) a)
      (actual_finite_Cayley_Euler_support g ii half third coupling cutoff a) d (by omega)
  rw [hnon,add_zero]
  by_cases hz : degree d=0
  · have hd0 : d=0 := (degree_eq_zero d).mp hz
    subst d
    rw [hx (Prod.swap a),mul_zero]
  · obtain ⟨i,rfl⟩ := degree_one_single d (by omega)
    rw [hleaf,zero_mul]

end LowOrders

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {h : ℕ} [NeZero h]

variable (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v ≠ 0)
  (ii half third : K) (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ)
  (k : ι → Fin h → K) (p : ι → K)
  (hodd : ∀ d, InvertedArc d → metricSquare g (fun mu => ∑ i, (d i : K)*k mu i) ≠ 0)

include hii in
theorem physical_leaf_kinetic_shells (hleaf : ∀ i, metricSquare g (fun mu => k mu i)=0) :
    ∀ i, kineticChannel (fun mu nu => (TrivSqZeroExt.inl (g mu nu) : TrivSqZeroExt K K))
      (fun mu i => TrivSqZeroExt.inl (ii*k mu i)) (Finsupp.single i 1)=0 := by
  intro i
  rw [physical_kineticChannel g ii hii k]
  have hs : (fun mu => ∑ j, ((Finsupp.single i (1:ℕ)) j : K)*k mu j) = fun mu => k mu i := by
    funext mu
    simp [Finsupp.single_apply]
  rw [hs,hleaf]
  rfl

theorem physicalField_full_proper_Euler (hh : 2 ≤ h) (hg : ∀ mu nu, g mu nu=g nu mu)
    (hcutoff : 2 ≤ cutoff) (hleaf : ∀ i, metricSquare g (fun mu => k mu i)=0)
    (a : Fin h×Fin h) (d : Fin h →₀ ℕ) (hproper : degree d<h) (hsq : SquarefreePosition d) :
    actualEulerCoefficient (TrivSqZeroExt.inl half)
      (finiteCayleyAction (fun mu nu => (TrivSqZeroExt.inl (g mu nu) : TrivSqZeroExt K K))
        (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third)
        (TrivSqZeroExt.inr 1) cutoff)
      (fun mu i => TrivSqZeroExt.inl (ii*k mu i))
      (physicalField g v hv ii half third hii hhalf cutoff k p hodd) a d=0 := by
  by_cases hd : degree d ≤ 1
  · have hhf : (2 : TrivSqZeroExt K K)*TrivSqZeroExt.inl half=1 := by
      have he := congrArg (TrivSqZeroExt.inlHom K K) hhalf
      simpa only [map_mul,map_ofNat,map_one,TrivSqZeroExt.inlHom_apply] using he
    exact zeroConstant_Euler_low_zero
      (fun mu nu => (TrivSqZeroExt.inl (g mu nu) : TrivSqZeroExt K K))
      (fun mu nu => congrArg TrivSqZeroExt.inl (hg mu nu))
      (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third)
      (TrivSqZeroExt.inr 1) hhf cutoff hcutoff _ _
      (physicalField_admitted g v hv ii half third hii hhalf cutoff k p hodd hh).zero
      (physical_leaf_kinetic_shells g ii hii k hleaf) a d hd
  · exact physicalField_Euler g v hv ii half third hii hhalf cutoff k p hodd hg hcutoff a d
      ⟨by omega,by simpa only [Fintype.card_fin] using hproper,hsq⟩

end

end YMEYM.LeafShellEulerJet20261015

