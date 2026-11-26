import YMEYM.OddArcLocalization20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyCurrentCharge20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.RegularDomainWitness20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/MappedActualCurrent20261015.lean`.
Original SHA-256 `42f5978be390ef54275f67377385ced46ab025730cbf1426b892e0c8910c0cde`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped Classical

namespace YMEYM.MappedActualCurrent20261015

open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.CayleyCurrentCharge20261014
open YMEYM.RegularDomainWitness20261015
open YMEYM.OddArcLocalization20261015

noncomputable section

variable {A R ι : Type*} [CommRing A] [CommRing R] [Fintype ι]
  {h : ℕ} [NeZero h]

def mappedActualCurrent (ψ : A →+* R) (gA : ι → ι → A) (iiA halfA thirdA couplingA : A)
    (cutoff : ℕ) (omegaA : ι → Fin h → A)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel
      (fun mu nu => ψ (gA mu nu)) (fun mu i => ψ (omegaA mu i)) d)) :
    Fin h × Fin h → MvPolynomial (Fin h) R :=
  actualCayleyCurrent (R := R) (c := Fin h) (P := Fin h) (ι := ι)
    (fun mu nu => ψ (gA mu nu)) (ψ iiA) (ψ halfA) (ψ thirdA) (ψ couplingA)
    cutoff (fun mu i => ψ (omegaA mu i)) hreg cyclicWave

theorem mapped_coeff_descends_unique (ψ : A →+* R) (hψ : Function.Injective ψ)
    (gA : ι → ι → A) (iiA halfA thirdA couplingA : A)
    (hiiA : iiA * iiA = -1) (hhalfA : 2 * halfA = 1)
    (cutoff : ℕ) (omegaA : ι → Fin h → A)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel
      (fun mu nu => ψ (gA mu nu)) (fun mu i => ψ (omegaA mu i)) d))
    (hunit : ∀ e : Fin h →₀ ℕ, InvertedArc e → IsUnit (kineticChannel gA omegaA e))
    (ab : Fin h × Fin h) (d : Fin h →₀ ℕ) :
    ∃! y : A, ψ y = (mappedActualCurrent ψ gA iiA halfA thirdA couplingA cutoff omegaA hreg ab).coeff d := by
  exact actual_Cayley_current_descends_unique (R := R) (B := A) (ι := ι) (h := h)
    (ψ := ψ) (hψ := hψ) (gB := gA) (iiB := iiA) (halfB := halfA) (thirdB := thirdA)
    (couplingB := couplingA) (hiiB := hiiA) (hhalfB := hhalfA) (cutoff := cutoff)
    (omegaB := omegaA) (hreg := hreg) (T := fun _ : Fin h →₀ ℕ => True)
    (hT := fun _ _ _ _ => True.intro) (hunit := fun e _ he => hunit e he)
    (ab := ab) (d := d) (hd := True.intro)

end

end YMEYM.MappedActualCurrent20261015

