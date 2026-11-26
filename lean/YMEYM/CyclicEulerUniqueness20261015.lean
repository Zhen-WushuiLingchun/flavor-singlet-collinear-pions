import YMEYM.EulerCoefficientMap20261015
import YMEYM.CayleyCurrentCharge20261014
import YMEYM.CayleyEulerCharge20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CycleChargePolynomial20261014
import YMEYM.PolynomialOddComposition20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFourierModes20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/two-chi-physical-euler-20261015/CyclicEulerUniqueness20261015.lean`.
Original SHA-256 `0cf8f8b58a2f64a232444e6d170fe2e449979e7520070eea359bbf5a01a96f61`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CyclicEulerUniqueness20261015

open MvPolynomial
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CayleyCurrentCharge20261014
open YMEYM.CayleyEulerCharge20261014
open YMEYM.CycleChargePolynomial20261014
open YMEYM.CycleArcCombinatorics20261014
open YMEYM.PolynomialOddComposition20261014
open YMEYM.RegularDomainWitness20261015
open YMEYM.EulerCoefficientMap20261015

noncomputable section

variable {R : Type*} [CommRing R] {h : ℕ}

structure AdmittedCyclicJet (x : (Fin h × Fin h) → MvPolynomial (Fin h) R) : Prop where
  zero : ∀ a, (x a).coeff 0=0
  odd : ∀ a, OddPolynomial (x a)
  charged : FieldsCharged x
  singleton : ∀ a i, (x a).coeff (Finsupp.single i 1)=cyclicWave i a
  squarefree : ∀ a d, ¬ SquarefreePosition d → (x a).coeff d=0
  bounded : ∀ a d, h ≤ degree d → (x a).coeff d=0

theorem cyclicWave_map {S : Type*} [CommRing S] (f : R →+* S) (i : Fin h) (a : Fin h × Fin h) :
    f (cyclicWave i a)=cyclicWave i a := by
  unfold cyclicWave
  split_ifs <;> simp

theorem AdmittedCyclicJet.map {S : Type*} [CommRing S] (f : R →+* S)
    (x : (Fin h × Fin h) → MvPolynomial (Fin h) R) (hx : AdmittedCyclicJet x) :
    AdmittedCyclicJet (mapModes f x) := by
  constructor
  · intro a; simp only [mapModes,MvPolynomial.coeff_map,hx.zero,map_zero]
  · intro a d hd; simp only [mapModes,MvPolynomial.coeff_map,hx.odd a d hd,map_zero]
  · intro a b d hd; simp only [mapModes,MvPolynomial.coeff_map,hx.charged a b d hd,map_zero]
  · intro a i; simp only [mapModes,MvPolynomial.coeff_map,hx.singleton,cyclicWave_map]
  · intro a d hd; simp only [mapModes,MvPolynomial.coeff_map,hx.squarefree a d hd,map_zero]
  · intro a d hd; simp only [mapModes,MvPolynomial.coeff_map,hx.bounded a d hd,map_zero]

theorem AdmittedCyclicJet.of_map {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (x : (Fin h × Fin h) → MvPolynomial (Fin h) R)
    (hx : AdmittedCyclicJet (mapModes f x)) : AdmittedCyclicJet x := by
  constructor
  · intro a; apply hf; simpa only [mapModes,MvPolynomial.coeff_map,map_zero] using hx.zero a
  · intro a d hd; apply hf; simpa only [mapModes,MvPolynomial.coeff_map,map_zero] using hx.odd a d hd
  · intro a b d hd; apply hf; simpa only [mapModes,MvPolynomial.coeff_map,map_zero] using hx.charged a b d hd
  · intro a i; apply hf; simpa only [mapModes,MvPolynomial.coeff_map,cyclicWave_map] using hx.singleton a i
  · intro a d hd; apply hf; simpa only [mapModes,MvPolynomial.coeff_map,map_zero] using hx.squarefree a d hd
  · intro a d hd; apply hf; simpa only [mapModes,MvPolynomial.coeff_map,map_zero] using hx.bounded a d hd

variable [NeZero h]

variable {ι : Type*} [Fintype ι]

def SolvesProperEuler (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (omega : ι → Fin h → R) (x : (Fin h × Fin h) → MvPolynomial (Fin h) R) : Prop :=
  ∀ a d, ProperPosition d → actualEulerCoefficient half
    (finiteCayleyAction g ii half third coupling cutoff) omega x a d=0

end

end YMEYM.CyclicEulerUniqueness20261015

