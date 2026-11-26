import YMEYM.ProperEulerCurrentStep20261014

/-! A finite actual-action perturbiner with squarefree proper Euler closure.
Every current coefficient is computed from the original 025 interaction Euler;
no Euler-zero, Ward identity or equality with a separate BG object is assumed.
The species involution includes the transpose pairing of a trace kinetic term.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators
open MvPolynomial

namespace YMEYM.ProperEulerFiniteCurrent20261014
noncomputable section
attribute [local instance] Classical.propDecidable
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014

variable {K F ι P : Type*} [CommRing K] [Fintype F] [Fintype ι] [Fintype P]
local notation "Pos" => MvPolynomial P K
local notation "L" => Low (R := K) (A := F) (ι := ι)

def seedPolynomial (wave : P → F → K) (a : F) : Pos :=
  ∑ i, monomial (Finsupp.single i 1) (wave i a)

theorem seed_zeroConstant (wave : P → F → K) (a : F) :
    ZeroConstant (seedPolynomial wave a) := by
  classical
  change (seedPolynomial wave a).coeff 0=0
  simp [seedPolynomial,coeff_monomial]

theorem seed_only_linear (wave : P → F → K) (a : F) (d : P →₀ ℕ)
    (hd : degree d≠1) : (seedPolynomial wave a).coeff d=0 := by
  classical
  have hne (i : P) : d≠Finsupp.single i 1 := by
    intro h
    apply hd
    rw [h,degree_single]
  simp [seedPolynomial,coeff_monomial,hne,fun i => (hne i).symm]

def currentAtStage (swap : F → F) (half : K) (Lint : L)
    (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → F → K) : ℕ → F → Pos
  | 0 => seedPolynomial wave
  | m+1 => currentStep swap half Lint g omega hreg (m+2)
      (currentAtStage swap half Lint g omega hreg wave m)

theorem currentAtStage_zeroConstant (swap : F → F) (half : K) (Lint : L)
    (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → F → K) (m : ℕ) (a : F) :
    ZeroConstant (currentAtStage swap half Lint g omega hreg wave m a) := by
  induction m generalizing a with
  | zero => exact seed_zeroConstant wave a
  | succ m ih =>
    exact currentStep_zeroConstant swap half Lint g omega hreg (m+2) (by omega)
      _ ih a

/-- The leaf equation uses the actual kinetic channel and a degree bound on
the actual interaction Euler.  It does not require an interaction EOM premise. -/
theorem actual_seed_Euler_zero (swap : F → F) (hinv : Function.Involutive swap)
    (half : K) (hhalf : 2*half=1) (Lint : L)
    (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu) (omega : ι → P → K)
    (hN : ∀ a, ∀ e∈(euler half Lint a).support, 2≤degree e)
    (hleaf : ∀ i, kineticChannel g omega (Finsupp.single i 1)=0)
    (wave : P → F → K) (a : F) (d : P →₀ ℕ) (hd : degree d=1) :
    actualEulerCoefficient half (pairedKineticLagrangian half g swap+Lint)
      omega (seedPolynomial wave) (swap a) d=0 := by
  rw [actual_paired_Euler_coefficient_decomposition half hhalf g hg swap hinv]
  have hnon : actualEulerCoefficient half Lint omega (seedPolynomial wave) (swap a) d=0 :=
    nonlinear_no_linear_coefficient (modeJetValue omega (seedPolynomial wave))
      (modeJetValue_zeroConstant omega (seedPolynomial wave) (seed_zeroConstant wave))
      (euler half Lint (swap a)) (hN (swap a)) d (by omega)
  obtain ⟨i,rfl⟩ := degree_one_single d hd
  rw [hleaf,zero_mul,hnon,zero_add]

/-- At stage m all positive squarefree proper coefficients through m+1 solve
the actual paired Euler equation.  Repeated-position monomials are excluded. -/
theorem actual_stage_Euler_zero (swap : F → F) (hinv : Function.Involutive swap)
    (half : K) (hhalf : 2*half=1) (Lint : L)
    (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, ∀ e∈(euler half Lint a).support, 2≤degree e)
    (hleaf : ∀ i, kineticChannel g omega (Finsupp.single i 1)=0)
    (wave : P → F → K) (m : ℕ) (a : F) (d : P →₀ ℕ)
    (hpositive : 0<degree d) (hproper : degree d<Fintype.card P)
    (hsq : SquarefreePosition d) (hstage : degree d≤m+1) :
    actualEulerCoefficient half (pairedKineticLagrangian half g swap+Lint)
      omega (currentAtStage swap half Lint g omega hreg wave m) (swap a) d=0 := by
  induction m with
  | zero =>
    exact actual_seed_Euler_zero swap hinv half hhalf Lint g hg omega hN hleaf wave a d (by omega)
  | succ m ih =>
    change actualEulerCoefficient half (pairedKineticLagrangian half g swap+Lint)
      omega (currentStep swap half Lint g omega hreg (m+2)
        (currentAtStage swap half Lint g omega hreg wave m)) (swap a) d=0
    by_cases hd : degree d<m+2
    · rw [currentStep_preserves_lower_Euler swap half _ Lint g omega hreg _ _ (swap a) d hd]
      exact ih (by omega)
    · exact actual_current_step_solves_Euler swap hinv half hhalf Lint g hg omega hreg hN
        (m+2) (currentAtStage swap half Lint g omega hreg wave m)
        (currentAtStage_zeroConstant swap half Lint g omega hreg wave m) a d
        ⟨by omega,hproper,hsq⟩ (by omega)

def properCurrent (swap : F → F) (half : K) (Lint : L)
    (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → F → K) : F → Pos :=
  currentAtStage swap half Lint g omega hreg wave (Fintype.card P-2)

theorem properCurrent_zeroConstant (swap : F → F) (half : K) (Lint : L)
    (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → F → K) (a : F) :
    ZeroConstant (properCurrent swap half Lint g omega hreg wave a) :=
  currentAtStage_zeroConstant swap half Lint g omega hreg wave _ a

/-- Finite squarefree proper-current Euler closure, derived from the action.
No inverse or regularity assumption for the total hard channel is present. -/
theorem actual_proper_Euler_zero (swap : F → F) (hinv : Function.Involutive swap)
    (half : K) (hhalf : 2*half=1) (Lint : L)
    (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, ∀ e∈(euler half Lint a).support, 2≤degree e)
    (hleaf : ∀ i, kineticChannel g omega (Finsupp.single i 1)=0)
    (wave : P → F → K) (a : F) (d : P →₀ ℕ)
    (hpositive : 0<degree d) (hproper : degree d<Fintype.card P) (hsq : SquarefreePosition d) :
    actualEulerCoefficient half (pairedKineticLagrangian half g swap+Lint)
      omega (properCurrent swap half Lint g omega hreg wave) (swap a) d=0 := by
  exact actual_stage_Euler_zero swap hinv half hhalf Lint g hg omega hreg hN hleaf wave
    (Fintype.card P-2) a d hpositive hproper hsq (by omega)

theorem currentAtStage_no_hard_coefficient (swap : F → F) (half : K) (Lint : L)
    (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → F → K) (m : ℕ) (a : F) (d : P →₀ ℕ)
    (hroot : Fintype.card P≤degree d) (hnotleaf : degree d≠1) :
    (currentAtStage swap half Lint g omega hreg wave m a).coeff d=0 := by
  induction m with
  | zero => exact seed_only_linear wave a d hnotleaf
  | succ m ih =>
    change (currentStep swap half Lint g omega hreg (m+2) _ a).coeff d=0
    have hbad : ¬(degree d=m+2 ∧ ProperPosition d) := by
      intro h
      exact (not_lt_of_ge hroot) h.2.2.1
    rw [coefficient_currentStep]
    simp only [if_neg hbad,add_zero]
    split_ifs <;> simp [ih]

theorem actual_proper_Euler_constant_zero (swap : F → F) (hinv : Function.Involutive swap)
    (half : K) (hhalf : 2*half=1) (Lint : L)
    (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, ∀ e∈(euler half Lint a).support, 2≤degree e)
    (wave : P → F → K) (a : F) :
    actualEulerCoefficient half (pairedKineticLagrangian half g swap+Lint)
      omega (properCurrent swap half Lint g omega hreg wave) (swap a) 0=0 := by
  rw [actual_paired_Euler_coefficient_decomposition half hhalf g hg swap hinv,
    properCurrent_zeroConstant swap half Lint g omega hreg wave a,mul_zero,zero_add]
  exact nonlinear_no_linear_coefficient
    (modeJetValue omega (properCurrent swap half Lint g omega hreg wave))
    (modeJetValue_zeroConstant omega _ (properCurrent_zeroConstant swap half Lint g omega hreg wave))
    (euler half Lint (swap a)) (hN (swap a)) 0 (by rw [degree_zero]; omega)

/-- All original Euler species are covered because the pairing is invertible. -/
theorem actual_proper_Euler_zero_all_species (swap : F → F) (hinv : Function.Involutive swap)
    (half : K) (hhalf : 2*half=1) (Lint : L)
    (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, ∀ e∈(euler half Lint a).support, 2≤degree e)
    (hleaf : ∀ i, kineticChannel g omega (Finsupp.single i 1)=0)
    (wave : P → F → K) (a : F) (d : P →₀ ℕ)
    (hproper : degree d<Fintype.card P) (hsq : SquarefreePosition d) :
    actualEulerCoefficient half (pairedKineticLagrangian half g swap+Lint)
      omega (properCurrent swap half Lint g omega hreg wave) a d=0 := by
  by_cases hd : degree d=0
  · have hd0 : d=0 := (degree_eq_zero _).mp hd
    subst d
    simpa only [hinv a] using actual_proper_Euler_constant_zero swap hinv half hhalf Lint
      g hg omega hreg hN wave (swap a)
  · simpa only [hinv a] using actual_proper_Euler_zero swap hinv half hhalf Lint
      g hg omega hreg hN hleaf wave (swap a) d (Nat.pos_of_ne_zero hd) hproper hsq

/-- The literal recursion source is the actual interaction Euler evaluated
on lower-degree currents, and the propagator belongs only to a proper subset. -/
theorem actual_proper_current_recursion (swap : F → F) (hinv : Function.Involutive swap)
    (half : K) (hhalf : 2*half=1) (Lint : L)
    (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, ∀ e∈(euler half Lint a).support, 2≤degree e)
    (hleaf : ∀ i, kineticChannel g omega (Finsupp.single i 1)=0)
    (wave : P → F → K) (a : F) (d : P →₀ ℕ) (hd : ProperPosition d) :
    (properCurrent swap half Lint g omega hreg wave a).coeff d =
      -(nonlinearPolynomial swap half Lint omega
        (truncatedFields (degree d) (properCurrent swap half Lint g omega hreg wave)) a).coeff d *
          properInverse g omega hreg d := by
  have hE := actual_proper_Euler_zero swap hinv half hhalf Lint g hg omega hreg hN hleaf
    wave a d (by have := hd.1; omega) hd.2.1 hd.2.2
  rw [actual_paired_Euler_coefficient_decomposition half hhalf g hg swap hinv] at hE
  have hstrict := actual_Euler_coefficient_strict half Lint omega
    (properCurrent swap half Lint g omega hreg wave)
    (truncatedFields (degree d) (properCurrent swap half Lint g omega hreg wave))
    (fun b e he => (truncate_belowEq _ _ b e he).symm)
    (properCurrent_zeroConstant swap half Lint g omega hreg wave)
    (truncate_zeroConstant _ _ (properCurrent_zeroConstant swap half Lint g omega hreg wave))
    (swap a) (hN (swap a)) d (le_refl _)
  rw [hstrict] at hE
  have hlin := eq_neg_of_add_eq_zero_left hE
  calc
    _ = (kineticChannel g omega d*properInverse g omega hreg d)*
        (properCurrent swap half Lint g omega hreg wave a).coeff d := by
          rw [properInverse_channel g omega hreg d hd,one_mul]
    _ = (kineticChannel g omega d*(properCurrent swap half Lint g omega hreg wave a).coeff d)*
        properInverse g omega hreg d := by ring
    _ = _ := by rw [hlin]; rfl

end
end YMEYM.ProperEulerFiniteCurrent20261014
