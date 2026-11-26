import YMEYM.ProperEulerFiniteCurrent20261014
import YMEYM.JetFourierSquarefree20261014

/-! Exact connection of the constructed action current to the frozen proper-
divisor Noether interface.  Actual Euler closure is derived internally. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open MvPolynomial

namespace YMEYM.ProperEulerSquarefreeBridge20261014
noncomputable section
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.CyclicPositionDerivation20261014
open YMEYM.JetFourierNoether20261014

variable {K F ι : Type*} [CommRing K] [Fintype F] [Fintype ι] {n : ℕ}
local notation "L" => Low (R := K) (A := F) (ι := ι)

theorem actual_position_degree (d : Fin n →₀ ℕ) : degree d=positionDegree d := by
  exact Finsupp.sum_fintype d (fun _ m => m) (fun _ => rfl)

theorem actual_position_weight (omega : ι → Fin n → K) (mu : ι) (d : Fin n →₀ ℕ) :
    momentumWeight (omega mu) d=positionWeight (omega mu) d := rfl

theorem actual_jet_multiplier (omega : ι → Fin n → K) (I : ι →₀ ℕ) (d : Fin n →₀ ℕ) :
    ProperEulerFourierModes20261014.jetMultiplier omega I d=
      JetFourierEvaluation20261014.jetMultiplier omega I d := by
  exact Finsupp.prod_fintype I (fun mu r => momentumWeight (omega mu) d^r)
    (fun _ => pow_zero _)

theorem actual_mode_jet (omega : ι → Fin n → K) (x : F → Variables K n) (j : JetVar F ι) :
    modeJetValue omega x j=JetFourierEvaluation20261014.jetValue omega x j := by
  apply MvPolynomial.ext
  intro d
  rw [coefficient_modeJetValue,JetFourierEvaluation20261014.jetValue,
    JetFourierEvaluation20261014.coefficient_multiFourier,actual_jet_multiplier]

theorem actual_mode_evaluation (omega : ι → Fin n → K) (x : F → Variables K n)
    (J : Jet (R := K) (A := F) (ι := ι)) :
    modeEvaluation omega x J=JetFourierEvaluation20261014.evaluateJet omega x J := by
  induction J using MvPolynomial.induction_on with
  | C c => simp [modeEvaluation]
  | add J1 J2 h1 h2 => simp only [map_add,h1,h2]
  | mul_X J j ih =>
    rw [map_mul,map_mul,ih]
    simp only [modeEvaluation,eval₂Hom_X',actual_mode_jet,
      JetFourierEvaluation20261014.evaluateJet,aeval_X]

theorem actual_Euler_coefficient_matches_fourier (half : K) (Laction : L)
    (omega : ι → Fin n → K) (x : F → Variables K n) (a : F) (d : Fin n →₀ ℕ) :
    actualEulerCoefficient half Laction omega x a d=(fourierEuler omega x half Laction a).coeff d := by
  rw [actualEulerCoefficient,fourierEuler,actual_mode_evaluation]

/-- This discharges the previously explicit proper-divisor Euler interface
for the actual finite current constructed from this action. -/
theorem constructed_current_proper_divisor_Euler (swap : F → F) (hinv : Function.Involutive swap)
    (half : K) (hhalf : 2*half=1) (Lint : L)
    (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu) (omega : ι → Fin n → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, ∀ e∈(euler half Lint a).support, 2≤degree e)
    (hleaf : ∀ i, kineticChannel g omega (Finsupp.single i 1)=0)
    (wave : Fin n → F → K) (a : F) (d : Fin n →₀ ℕ)
    (hdiv : d≤allDegree n) (hproper : positionDegree d<n) :
    (fourierEuler omega (properCurrent swap half Lint g omega hreg wave) half
      (pairedKineticLagrangian half g swap+Lint) a).coeff d=0 := by
  rw [← actual_Euler_coefficient_matches_fourier]
  apply actual_proper_Euler_zero_all_species swap hinv half hhalf Lint g hg omega hreg hN hleaf wave a d
  · simpa only [actual_position_degree,Fintype.card_fin] using hproper
  · intro i
    exact le_trans (hdiv i) (by rw [allDegree_apply])

/-- Actual025 squarefree Fourier stress conservation for the action-built
proper current.  No proper Euler-zero or Ward equation is an input. -/
theorem actual_constructed_current_squarefree_Noether
    (swap : F → F) (hinv : Function.Involutive swap)
    (half : K) (hhalf : 2*half=1) (Lint : L)
    (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu) (omega : ι → Fin n → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, ∀ e∈(euler half Lint a).support, 2≤degree e)
    (hleaf : ∀ i, kineticChannel g omega (Finsupp.single i 1)=0)
    (wave : Fin n → F → K) (nu : ι) :
    (∑ mu : ι, (∑ i : Fin n, omega mu i) *
      (fourierStress omega (properCurrent swap half Lint g omega hreg wave) half
        (pairedKineticLagrangian half g swap+Lint) g mu nu).coeff (allDegree n))=0 := by
  exact JetFourierSquarefree20261014.actual_fourier_ward_of_squarefree_proper_degree_euler
    omega (properCurrent swap half Lint g omega hreg wave) half hhalf
    (pairedKineticLagrangian half g swap+Lint) g nu
    (constructed_current_proper_divisor_Euler swap hinv half hhalf Lint g hg omega hreg hN hleaf wave)

end
end YMEYM.ProperEulerSquarefreeBridge20261014
