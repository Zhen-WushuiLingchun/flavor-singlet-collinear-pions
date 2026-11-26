import YMEYM.CoefficientSubring20261015
import YMEYM.RegularDomainWitness20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyCurrentCharge20261014
import YMEYM.CayleyEulerCharge20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CayleyOddProperCurrent20261014
import YMEYM.CycleArcCombinatorics20261014
import YMEYM.CycleChargePolynomial20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.PolynomialOddComposition20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFiniteCurrent20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/OddArcLocalization20261015.lean`.
Original SHA-256 `9e6bc5d217ddbe3444d1a1e2e78018e8e1fdaf99ecaed03302369418e2abc147`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.OddArcLocalization20261015

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.CycleChargePolynomial20261014
open YMEYM.CayleyEulerCharge20261014
open YMEYM.CayleyCurrentCharge20261014
open YMEYM.CycleArcCombinatorics20261014
open YMEYM.PolynomialOddComposition20261014
open YMEYM.CayleyOddProperCurrent20261014
open YMEYM.CoefficientSubring20261015
open YMEYM.RegularDomainWitness20261015

noncomputable section

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ} [NeZero h]

def DownClosed (T : (Fin h →₀ ℕ) → Prop) : Prop := ∀ e e', e ≤ e' → T e' → T e

theorem actual_stage_numerator_zero (g : ι → ι → R) (ii half third coupling : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ) (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d)) (m r : ℕ)
    (ab : Fin h×Fin h) (e : Fin h →₀ ℕ) (hp : ProperPosition e) (harc : ¬InvertedArc e) :
    (nonlinearPolynomial Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff) omega
      (truncatedFields r (currentAtStage Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff)
        g omega hreg cyclicWave m)) ab).coeff e=0 := by
  rcases ab with ⟨a,b⟩
  by_cases hodd : Odd (degree e)
  · have hnotarc : ¬ProperCyclicArc e := fun hc => harc ⟨hp,hc,hodd⟩
    have hch := actual_Cayley_Euler_transpose_charged g ii half third coupling hhalf cutoff omega _
      (truncated_fields_charged r _ (actual_Cayley_stage_charged g ii half third coupling hhalf cutoff
        omega hreg m)) a b
    apply hch e
    intro hq
    have hpos : 0<degree e := by have := hp.1; omega
    have hlt : degree e<h := by have := hp.2.1; rwa [Fintype.card_fin] at this
    obtain ⟨_,hpath,_⟩ := squarefree_proper_charge_is_arc e a b hpos hlt hp.2.2 hq
    exact hnotarc ⟨a,hpos,hlt,hpath⟩
  · have hN := actual_finite_Cayley_nonlinear_Euler_sign (c := Fin h) g ii half third coupling hii hhalf cutoff
    have hx : ∀ x, OddPolynomial (currentAtStage Prod.swap half
        (finiteCayleyInteraction g ii half third coupling cutoff) g omega hreg cyclicWave m x) :=
      fun x => currentAtStage_odd Prod.swap half hhalf _ g omega hreg hN cyclicWave m x
    exact nonlinearPolynomial_odd Prod.swap half hhalf _ omega _ (truncatedFields_odd r _ hx) hN (a,b) e
      (Nat.not_odd_iff_even.mp hodd)

theorem actual_stage_coeff_mem (g : ι → ι → R) (ii half third coupling : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ) (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d)) (A : Subring R)
    (hg : ∀ mu nu, g mu nu ∈ A) (hiiA : ii ∈ A) (hhalfA : half ∈ A) (hthirdA : third ∈ A)
    (hcA : coupling ∈ A) (homega : ∀ mu i, omega mu i ∈ A)
    (T : (Fin h →₀ ℕ) → Prop) (hT : DownClosed T)
    (hinv : ∀ e, T e → InvertedArc e → properInverse g omega hreg e ∈ A) (m : ℕ) :
    ∀ ab e, T e → (currentAtStage Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff)
      g omega hreg cyclicWave m ab).coeff e ∈ A := by
  have hL := finiteCayleyInteraction_mem (h := h) A g hg ii half third coupling hiiA hhalfA hthirdA hcA cutoff
  induction m with
  | zero =>
    rintro ⟨a,b⟩ e _
    change (seedPolynomial cyclicWave (a,b)).coeff e ∈ A
    rw [literal_cycle_seed]
    split_ifs
    · rw [coeff_X]
      split_ifs
      · exact A.one_mem
      · exact A.zero_mem
    · have hz : (0 : MvPolynomial (Fin h) R).coeff e=0 := by simp
      rw [hz]
      exact A.zero_mem
  | succ m ih =>
    intro ab e he
    change (currentStep Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff) g omega hreg (m+2)
      (currentAtStage Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff)
        g omega hreg cyclicWave m) ab).coeff e ∈ A
    rw [coefficient_currentStep]
    refine A.add_mem ?_ ?_
    · split_ifs
      · exact ih ab e he
      · exact A.zero_mem
    · split_ifs with hcase
      · by_cases harc : InvertedArc e
        · refine A.mul_mem (A.neg_mem ?_) (hinv e he harc)
          refine modeEvaluation_coeff_mem A T hT omega homega _ ?_ (euler_mem A half hhalfA hL _) e he
          intro x e' he'
          rw [truncatedFields,coefficient_truncate]
          split_ifs
          · exact ih x e' he'
          · exact A.zero_mem
        · rw [actual_stage_numerator_zero g ii half third coupling hii hhalf cutoff omega hreg m (m+2) ab e
            hcase.2 harc,neg_zero,zero_mul]
          exact A.zero_mem
      · exact A.zero_mem

theorem actual_Cayley_current_coeff_mem (g : ι → ι → R) (ii half third coupling : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ) (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d)) (A : Subring R)
    (hg : ∀ mu nu, g mu nu ∈ A) (hiiA : ii ∈ A) (hhalfA : half ∈ A) (hthirdA : third ∈ A)
    (hcA : coupling ∈ A) (homega : ∀ mu i, omega mu i ∈ A)
    (T : (Fin h →₀ ℕ) → Prop) (hT : DownClosed T)
    (hinv : ∀ e, T e → InvertedArc e → properInverse g omega hreg e ∈ A)
    (ab : Fin h×Fin h) (d : Fin h →₀ ℕ) (hd : T d) :
    (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave ab).coeff d ∈ A :=
  actual_stage_coeff_mem g ii half third coupling hii hhalf cutoff omega hreg A hg hiiA hhalfA hthirdA hcA
    homega T hT hinv _ ab d hd

section PolynomialForm

end PolynomialForm

section Descent

variable {B : Type*} [CommRing B]

theorem kineticChannel_map (ψ : B →+* R) (gB : ι → ι → B) (omegaB : ι → Fin h → B) (d : Fin h →₀ ℕ) :
    kineticChannel (fun mu nu => ψ (gB mu nu)) (fun mu i => ψ (omegaB mu i)) d=
      ψ (kineticChannel gB omegaB d) := by
  simp only [kineticChannel,momentumWeight,map_neg,map_sum,map_mul,map_natCast]

theorem properInverse_map (ψ : B →+* R) (gB : ι → ι → B) (omegaB : ι → Fin h → B)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel (fun mu nu => ψ (gB mu nu))
      (fun mu i => ψ (omegaB mu i)) d))
    (e : Fin h →₀ ℕ) (he : ProperPosition e) (hu : IsUnit (kineticChannel gB omegaB e)) :
    properInverse (fun mu nu => ψ (gB mu nu)) (fun mu i => ψ (omegaB mu i)) hreg e=ψ (↑hu.unit⁻¹) := by
  have h1 := properInverse_channel (fun mu nu => ψ (gB mu nu)) (fun mu i => ψ (omegaB mu i)) hreg e he
  have h2 : kineticChannel (fun mu nu => ψ (gB mu nu)) (fun mu i => ψ (omegaB mu i)) e*ψ (↑hu.unit⁻¹)=1 := by
    rw [kineticChannel_map,← map_mul,IsUnit.mul_val_inv,map_one]
  calc
    _ = properInverse (fun mu nu => ψ (gB mu nu)) (fun mu i => ψ (omegaB mu i)) hreg e*
        (kineticChannel (fun mu nu => ψ (gB mu nu)) (fun mu i => ψ (omegaB mu i)) e*ψ (↑hu.unit⁻¹)) := by
      rw [h2,mul_one]
    _ = (kineticChannel (fun mu nu => ψ (gB mu nu)) (fun mu i => ψ (omegaB mu i)) e*
        properInverse (fun mu nu => ψ (gB mu nu)) (fun mu i => ψ (omegaB mu i)) hreg e)*ψ (↑hu.unit⁻¹) := by
      ring
    _ = _ := by rw [h1,one_mul]

theorem actual_Cayley_current_descends (ψ : B →+* R) (gB : ι → ι → B) (iiB halfB thirdB couplingB : B)
    (hiiB : iiB*iiB= -1) (hhalfB : 2*halfB=1) (cutoff : ℕ) (omegaB : ι → Fin h → B)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel (fun mu nu => ψ (gB mu nu))
      (fun mu i => ψ (omegaB mu i)) d))
    (T : (Fin h →₀ ℕ) → Prop) (hT : DownClosed T)
    (hunit : ∀ e, T e → InvertedArc e → IsUnit (kineticChannel gB omegaB e))
    (ab : Fin h×Fin h) (d : Fin h →₀ ℕ) (hd : T d) :
    (actualCayleyCurrent (fun mu nu => ψ (gB mu nu)) (ψ iiB) (ψ halfB) (ψ thirdB) (ψ couplingB) cutoff
      (fun mu i => ψ (omegaB mu i)) hreg cyclicWave ab).coeff d ∈ ψ.range := by
  refine actual_Cayley_current_coeff_mem _ _ _ _ _ ?_ ?_ cutoff _ hreg ψ.range
    (fun mu nu => ⟨gB mu nu,rfl⟩) ⟨iiB,rfl⟩ ⟨halfB,rfl⟩ ⟨thirdB,rfl⟩ ⟨couplingB,rfl⟩
    (fun mu i => ⟨omegaB mu i,rfl⟩) T hT ?_ ab d hd
  · rw [← map_mul,hiiB,map_neg,map_one]
  · rw [← map_ofNat ψ 2,← map_mul,hhalfB,map_one]
  · intro e he harc
    rw [properInverse_map ψ gB omegaB hreg e harc.1 (hunit e he harc)]
    exact ⟨_,rfl⟩

theorem actual_Cayley_current_descends_unique (ψ : B →+* R) (hψ : Function.Injective ψ)
    (gB : ι → ι → B) (iiB halfB thirdB couplingB : B)
    (hiiB : iiB*iiB= -1) (hhalfB : 2*halfB=1) (cutoff : ℕ) (omegaB : ι → Fin h → B)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel (fun mu nu => ψ (gB mu nu))
      (fun mu i => ψ (omegaB mu i)) d))
    (T : (Fin h →₀ ℕ) → Prop) (hT : DownClosed T)
    (hunit : ∀ e, T e → InvertedArc e → IsUnit (kineticChannel gB omegaB e))
    (ab : Fin h×Fin h) (d : Fin h →₀ ℕ) (hd : T d) :
    ∃! y : B, ψ y=(actualCayleyCurrent (fun mu nu => ψ (gB mu nu)) (ψ iiB) (ψ halfB) (ψ thirdB)
      (ψ couplingB) cutoff (fun mu i => ψ (omegaB mu i)) hreg cyclicWave ab).coeff d := by
  obtain ⟨y,hy⟩ := actual_Cayley_current_descends ψ gB iiB halfB thirdB couplingB hiiB hhalfB cutoff omegaB
    hreg T hT hunit ab d hd
  exact ⟨y,hy,fun z hz => hψ (hz.trans hy.symm)⟩

end Descent

end

end YMEYM.OddArcLocalization20261015

