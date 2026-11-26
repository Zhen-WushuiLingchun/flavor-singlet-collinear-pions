import YMEYM.CayleyCyclicArcSupport20261014
import YMEYM.ActualKineticEuler20261014
import YMEYM.CycleArcCombinatorics20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFourierModes20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/RegularDomainWitness20261015.lean`.
Original SHA-256 `e5bb2fb2ef52c4420946018c8ed063dba6e2ff7a88001b65d8c5348e7dab544c`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.RegularDomainWitness20261015

open MvPolynomial
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.CycleArcCombinatorics20261014

noncomputable section

section General

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ}

def scaledFrequency (ii : R) (k : Fin h → ι → R) : ι → Fin h → R := fun mu i => ii*k i mu

def positionMomentum (k : Fin h → ι → R) (d : Fin h →₀ ℕ) : ι → R :=
  fun mu => ∑ i, k i mu*(d i : R)

def channelForm (g : ι → ι → R) (K : ι → R) : R := ∑ mu, ∑ nu, g mu nu*K mu*K nu

def InvertedArc [NeZero h] (e : Fin h →₀ ℕ) : Prop :=
  ProperPosition e ∧ ProperCyclicArc e ∧ Odd (degree e)

theorem momentumWeight_scaled (ii : R) (k : Fin h → ι → R) (mu : ι) (d : Fin h →₀ ℕ) :
    momentumWeight (scaledFrequency ii k mu) d=ii*positionMomentum k d mu := by
  simp only [momentumWeight,scaledFrequency,positionMomentum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem kineticChannel_scaled (g : ι → ι → R) (ii : R) (k : Fin h → ι → R) (d : Fin h →₀ ℕ) :
    kineticChannel g (scaledFrequency ii k) d=-(ii*ii)*channelForm g (positionMomentum k d) := by
  have hl : kineticChannel g (scaledFrequency ii k) d=
      ∑ mu, ∑ nu, -(ii*ii)*(g mu nu*positionMomentum k d mu*positionMomentum k d nu) := by
    unfold kineticChannel
    simp only [momentumWeight_scaled]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun mu _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun nu _ => by ring
  rw [hl,channelForm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun mu _ => by rw [Finset.mul_sum]

theorem kineticChannel_scaled_of_ii (g : ι → ι → R) (ii : R) (hii : ii*ii= -1)
    (k : Fin h → ι → R) (d : Fin h →₀ ℕ) :
    kineticChannel g (scaledFrequency ii k) d=channelForm g (positionMomentum k d) := by
  rw [kineticChannel_scaled,hii,neg_neg,one_mul]

end General

section Explicit

end Explicit

section FieldControls

end FieldControls

end

end YMEYM.RegularDomainWitness20261015

