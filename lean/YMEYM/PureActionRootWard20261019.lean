import YMEYM.HardAdlerSourceZero20261016
import YMEYM.PureActionVariationWard20261019
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.CayleyContractedDensity20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.ConcreteOddArcField20261015
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.CyclicEulerUniqueness20261015
import YMEYM.HardAdlerEvaluation20261016
import YMEYM.HardAdlerIdentification20261016
import YMEYM.HardAdlerJetProlongation20261016
import YMEYM.HardAdlerSeriesInvariance20261016
import YMEYM.JetFourierEvaluation20261014
import YMEYM.LeafShellEulerJet20261015
import YMEYM.PhysicalEulerJet20261015
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.RegularDomainWitness20261015
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-l6-action-adler-20261019/PureActionRootWard20261019.lean`.
Original SHA-256 `921c2d2e2b300c5cf8a908eb1777e6bb569db708ddb5844108f2e3253a9417aa`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.PureActionRootWard20261019

open MvPolynomial
open TwoClosedSecondJetNoether20261014 JetFourierEvaluation20261014
open ActionHardAdler20261016 JetFactorDegree20261014 PolynomialProperOrder20261014
open CyclicColorEvaluation20261014 ProperEulerCurrentStep20261014
open CyclicEulerUniqueness20261015 CayleyFiniteEulerWard20261014
open PureActionVariationWard20261019 CayleyContractedDensity20261014
open ProperEulerFourierModes20261014 LeafShellEulerJet20261015 PhysicalEulerJet20261015
open ConcreteOddArcField20261015 ActualArcEulerOddSplits20261015 RegularDomainWitness20261015

noncomputable section

open scoped BigOperators Classical

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ}

local notation "Pos" => MvPolynomial (Fin h) R

local notation "J" => Jet (R := R) (A := Fin h × Fin h) (ι := ι)

theorem proper_euler_product_top_zero (E G : Pos)
    (hE : ∀ d, SquarefreePosition d → degree d<h → E.coeff d=0) (hG : G.coeff 0=0) :
    (E*G).coeff (allDegree h) = 0 := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro uv huv
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  by_cases hz : uv.2=0
  · rw [hz,hG,mul_zero]
  · have hle : uv.1 ≤ allDegree h := by
      rw [←hs]
      exact Finsupp.le_def.mpr (fun i => by simp only [Finsupp.add_apply]; omega)
    have hne : uv.1 ≠ allDegree h := by
      intro heq
      have hh : allDegree h+uv.2=allDegree h+0 := by simpa only [heq,add_zero] using hs
      exact hz (add_left_cancel hh)
    obtain ⟨hsq,hlt⟩ := below_top hle hne
    rw [hE uv.1 hsq hlt,zero_mul]

theorem evaluated_shiftQ2_constant_zero (ω : ι → Fin h → R)
    (x : Fin h×Fin h → Pos) (hx : ∀ b, (x b).coeff 0=0) (T : Matrix (Fin h) (Fin h) R)
    (a : Fin h×Fin h) : (evaluateJet ω x (shiftQ2 T a)).coeff 0=0 := by
  simp only [shiftQ2,Matrix.mul_apply,pionMatrix,constMat,Matrix.of_apply,
    phi,map_sum,map_mul,evaluateJet_X,evaluateJet_C,multiFourier_zero]
  rw [←MvPolynomial.constantCoeff_eq]
  simp only [map_sum,map_mul,MvPolynomial.constantCoeff_eq,hx,zero_mul,mul_zero,Finset.sum_const_zero]

theorem finite_cayley_root_pairing (g : ι → ι → R) (ii half third coupling : R)
    (hii : ii*ii = -1) (hhalf : 2*half=1) (cutoff : ℕ) (hcut : h<cutoff)
    (ω : ι → Fin h → R) (htotal : ∀ mu, ∑ i, ω mu i=0)
    (x : Fin h×Fin h → Pos) (hx : AdmittedCyclicJet x)
    (hfull : ∀ a d, SquarefreePosition d → degree d<h →
      actualEulerCoefficient half (finiteCayleyAction g ii half third coupling cutoff) ω x a d=0)
    (T : Matrix (Fin h) (Fin h) R) :
    (∑ a : Fin h×Fin h, T a.1 a.2 * actualEulerCoefficient half
      (finiteCayleyAction g ii half third coupling cutoff) ω x a (allDegree h)) = 0 := by
  let M := finiteCayleyAction (c := Fin h) g ii half third coupling cutoff
  let η := shiftQ0 (ι := ι) T+shiftQ2 T
  have ht : (evaluateJet ω x (prolong η (embed M))).coeff (allDegree h)=0 :=
    evaluateJet_atLeast ω x (fun b => atLeast_one_of_constant (hx.zero b)) _
      (finiteCayley_shift_atLeast g ii half third coupling hii hhalf cutoff T)
      (allDegree h) (by rw [degree_allDegree]; exact hcut)
  rw [first_variation_top half hhalf M η ω x htotal] at ht
  have hterm (a : Fin h×Fin h) :
      ((evaluateJet ω x (euler half M a))*(evaluateJet ω x (η a))).coeff (allDegree h) =
        T a.1 a.2 * actualEulerCoefficient half M ω x a (allDegree h) := by
    have hzero : ((evaluateJet ω x (euler half M a))*(evaluateJet ω x (shiftQ2 T a))).coeff (allDegree h)=0 := by
      apply proper_euler_product_top_zero
      · intro d hsq hlt
        rw [←actualEuler_eq]
        exact hfull a d hsq hlt
      · exact evaluated_shiftQ2_constant_zero ω x hx.zero T a
    simp only [η,Pi.add_apply,shiftQ0,map_add,evaluateJet_C,mul_add,MvPolynomial.coeff_add,
      hzero,add_zero,actualEuler_eq]
    rw [mul_comm _ (C (T a.1 a.2)),MvPolynomial.coeff_C_mul]
  simpa only [hterm] using ht

theorem finite_cayley_root_euler_zero (g : ι → ι → R) (ii half third coupling : R)
    (hii : ii*ii = -1) (hhalf : 2*half=1) (cutoff : ℕ) (hcut : h<cutoff)
    (ω : ι → Fin h → R) (htotal : ∀ mu, ∑ i, ω mu i=0)
    (x : Fin h×Fin h → Pos) (hx : AdmittedCyclicJet x)
    (hfull : ∀ a d, SquarefreePosition d → degree d<h →
      actualEulerCoefficient half (finiteCayleyAction g ii half third coupling cutoff) ω x a d=0)
    (a : Fin h×Fin h) :
    actualEulerCoefficient half (finiteCayleyAction g ii half third coupling cutoff) ω x a (allDegree h)=0 := by
  let T : Matrix (Fin h) (Fin h) R := fun i j => if (i,j)=a then 1 else 0
  have hh := finite_cayley_root_pairing g ii half third coupling hii hhalf cutoff hcut ω htotal x hx hfull T
  simpa only [T,Prod.mk.eta,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] using hh

section Physical

variable {K : Type*} [Field K] [CharZero K] [NeZero h]

theorem physical_root_euler_zero (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu)
    (v : ι → K) (hv : metricSquare g v≠0) (ii half third : K)
    (hii : ii*ii = -1) (hhalf : 2*half=1) (cutoff : ℕ) (hh : 2≤h) (hcut : h<cutoff)
    (k : ι → Fin h → K) (hleaf : ∀ i, metricSquare g (fun mu => k mu i)=0)
    (hcons : ∀ mu, ∑ i, k mu i=0)
    (hodd : ∀ d, InvertedArc d → metricSquare g (fun mu => ∑ i, (d i : K)*k mu i)≠0)
    (a : Fin h×Fin h) :
    actualEulerCoefficient (TrivSqZeroExt.inl half)
      (finiteCayleyAction (fun mu nu => (TrivSqZeroExt.inl (g mu nu) : TrivSqZeroExt K K))
        (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third)
        (TrivSqZeroExt.inr 1) cutoff)
      (fun mu i => TrivSqZeroExt.inl (ii*k mu i))
      (physicalField g v hv ii half third hii hhalf cutoff k (fun _ => 0) hodd) a (allDegree h)=0 := by
  have hiiR : (TrivSqZeroExt.inl ii : TrivSqZeroExt K K)*TrivSqZeroExt.inl ii = -1 := by
    exact (inl_ii ii hii)
  have hhalfR : (2 : TrivSqZeroExt K K)*TrivSqZeroExt.inl half=1 := by
    exact (inl_half half hhalf)
  apply finite_cayley_root_euler_zero _ _ _ _ _ hiiR hhalfR cutoff hcut _ _ _
    (physicalField_admitted g v hv ii half third hii hhalf cutoff k (fun _ => 0) hodd hh) _ a
  · intro mu
    change ∑ i, (TrivSqZeroExt.inlHom K K) (ii*k mu i)=0
    rw [←map_sum,←Finset.mul_sum,hcons mu,mul_zero,map_zero]
  · intro b d hsq hlt
    exact physicalField_full_proper_Euler g v hv ii half third hii hhalf cutoff k (fun _ => 0) hodd
      hh hg (by omega) hleaf b d hlt hsq

end Physical

end

end YMEYM.PureActionRootWard20261019

