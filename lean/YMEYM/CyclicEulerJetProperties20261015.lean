import YMEYM.CyclicEulerUniqueness20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyCurrentCharge20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CayleyOddProperCurrent20261014
import YMEYM.EulerCoefficientMap20261015
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFiniteCurrent20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.ProperEulerOffShell20261015
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/two-chi-physical-euler-20261015/CyclicEulerJetProperties20261015.lean`.
Original SHA-256 `4ebf6fa7fdd19f2c99585fa49d3dfe195125bae4ebf7bf3f15bd6bc84fb1ee67`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.CyclicEulerJetProperties20261015

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CayleyCurrentCharge20261014
open YMEYM.CayleyEulerCharge20261014
open YMEYM.CayleyOddProperCurrent20261014
open YMEYM.PolynomialOddComposition20261014
open YMEYM.CycleChargePolynomial20261014
open YMEYM.ProperEulerOffShell20261015
open YMEYM.EulerCoefficientMap20261015
open YMEYM.CyclicEulerUniqueness20261015

noncomputable section

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ} [NeZero h]

theorem actual_current_admitted (g : ι → ι → R) (ii half third coupling : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ) (hh : 2 ≤ h)
    (omega : ι → Fin h → R) (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d)) :
    AdmittedCyclicJet (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave) := by
  constructor
  · exact properCurrent_zeroConstant Prod.swap half _ g omega hreg cyclicWave
  · exact actual_Cayley_current_odd g ii half third coupling hii hhalf cutoff omega hreg cyclicWave
  · exact actual_Cayley_current_charged g ii half third coupling hhalf cutoff omega hreg
  · rintro ⟨a,b⟩ i
    rw [actualCayleyCurrent,properCurrent,Fintype.card_fin]
    rw [stage_linear_seed Prod.swap half _ g omega hreg cyclicWave (h-2) (a,b)
      (Finsupp.single i 1) (by simp [degree_single]),literal_cycle_seed]
    by_cases hai : a=i
    · subst i
      by_cases hb : b=finRotate h a
      · rw [ite_eq_left hb]
        simp only [coeff_X,ite_true,cyclicWave,true_and,ite_eq_left hb]
      · rw [ite_eq_right hb]
        change (0:R)=cyclicWave a (a,b)
        simp only [cyclicWave,true_and,ite_eq_right hb]
    · have hsi : Finsupp.single a 1 ≠ Finsupp.single i (1 : ℕ) := by
        intro he
        exact hai ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp he)
      by_cases hb : b=finRotate h a
      · rw [ite_eq_left hb]
        simp only [coeff_X,ite_eq_right hsi,cyclicWave,hai,false_and,ite_false]
      · rw [ite_eq_right hb]
        simp [cyclicWave,hai]
  · intro a d hd
    simpa only [actualCayleyCurrent,properCurrent,Fintype.card_fin] using
      stage_nonsquarefree_zero Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff)
        g omega hreg cyclicWave (h-2) a d hd
  · intro a d hd
    simpa only [actualCayleyCurrent,properCurrent,Fintype.card_fin] using
      currentAtStage_no_hard_coefficient Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff)
        g omega hreg cyclicWave (h-2) a d (by simpa only [Fintype.card_fin] using hd) (by omega)

theorem SolvesProperEuler.map {S : Type*} [CommRing S] (f : R →+* S)
    (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ) (hcutoff : 2 ≤ cutoff)
    (omega : ι → Fin h → R) (x : (Fin h × Fin h) → MvPolynomial (Fin h) R)
    (hx : SolvesProperEuler g ii half third coupling cutoff omega x) :
    SolvesProperEuler (fun mu nu => f (g mu nu)) (f ii) (f half) (f third) (f coupling) cutoff
      (fun mu i => f (omega mu i)) (mapModes f x) := by
  intro a d hd
  rw [← finiteAction_map f g ii half third coupling cutoff hcutoff,actualEulerCoefficient_map,hx a d hd,map_zero]

theorem SolvesProperEuler.of_map {S : Type*} [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ) (hcutoff : 2 ≤ cutoff)
    (omega : ι → Fin h → R) (x : (Fin h × Fin h) → MvPolynomial (Fin h) R)
    (hx : SolvesProperEuler (fun mu nu => f (g mu nu)) (f ii) (f half) (f third) (f coupling) cutoff
      (fun mu i => f (omega mu i)) (mapModes f x)) :
    SolvesProperEuler g ii half third coupling cutoff omega x := by
  intro a d hd
  apply hf
  have he := hx a d hd
  rw [← finiteAction_map f g ii half third coupling cutoff hcutoff,actualEulerCoefficient_map] at he
  simpa only [map_zero] using he

end

end YMEYM.CyclicEulerJetProperties20261015

