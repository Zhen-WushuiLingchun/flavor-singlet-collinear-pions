import YMEYM.ConcreteOddArcField20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFiniteCurrent20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/two-chi-physical-euler-20261015/ProperEulerOffShell20261015.lean`.
Original SHA-256 `c25cd8e536fe147384f35b845efa224b3b4b5e763475458d9bb0629087798804`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.ProperEulerOffShell20261015

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.CayleyFiniteEulerWard20261014

noncomputable section

variable {R F ι P : Type*} [CommRing R] [Fintype F] [Fintype ι] [Fintype P]

theorem stage_proper_Euler_offshell (swap : F → F) (hinv : Function.Involutive swap)
    (half : R) (hhalf : 2*half=1) (Lint : Low (R := R) (A := F) (ι := ι))
    (g : ι → ι → R) (hg : ∀ mu nu, g mu nu=g nu mu) (omega : ι → P → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, ∀ e∈(euler half Lint a).support, 2≤degree e)
    (wave : P → F → R) (m : ℕ) (a : F) (d : P →₀ ℕ)
    (hproper : ProperPosition d) (hstage : degree d ≤ m+1) :
    actualEulerCoefficient half (pairedKineticLagrangian half g swap+Lint)
      omega (currentAtStage swap half Lint g omega hreg wave m) (swap a) d=0 := by
  induction m with
  | zero => have hd := hproper.1; omega
  | succ m ih =>
    change actualEulerCoefficient half (pairedKineticLagrangian half g swap+Lint)
      omega (currentStep swap half Lint g omega hreg (m+2)
        (currentAtStage swap half Lint g omega hreg wave m)) (swap a) d=0
    by_cases hd : degree d < m+2
    · rw [currentStep_preserves_lower_Euler swap half _ Lint g omega hreg _ _ (swap a) d hd]
      exact ih (by omega)
    · exact actual_current_step_solves_Euler swap hinv half hhalf Lint g hg omega hreg hN
        (m+2) (currentAtStage swap half Lint g omega hreg wave m)
        (currentAtStage_zeroConstant swap half Lint g omega hreg wave m) a d hproper (by omega)

theorem proper_Euler_offshell (swap : F → F) (hinv : Function.Involutive swap)
    (half : R) (hhalf : 2*half=1) (Lint : Low (R := R) (A := F) (ι := ι))
    (g : ι → ι → R) (hg : ∀ mu nu, g mu nu=g nu mu) (omega : ι → P → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, ∀ e∈(euler half Lint a).support, 2≤degree e)
    (wave : P → F → R) (a : F) (d : P →₀ ℕ) (hd : ProperPosition d) :
    actualEulerCoefficient half (pairedKineticLagrangian half g swap+Lint)
      omega (properCurrent swap half Lint g omega hreg wave) a d=0 := by
  simpa only [hinv a,properCurrent] using stage_proper_Euler_offshell swap hinv half hhalf Lint
    g hg omega hreg hN wave (Fintype.card P-2) (swap a) d hd (by have hp := hd.2.1; omega)

theorem stage_linear_seed (swap : F → F) (half : R) (Lint : Low (R := R) (A := F) (ι := ι))
    (g : ι → ι → R) (omega : ι → P → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → F → R) (m : ℕ) (a : F) (d : P →₀ ℕ) (hd : degree d=1) :
    (currentAtStage swap half Lint g omega hreg wave m a).coeff d =
      (seedPolynomial wave a).coeff d := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (currentStep swap half Lint g omega hreg (m+2) _ a).coeff d = _
    rw [currentStep_belowEq swap half Lint g omega hreg (m+2) _ a d (by omega),ih]

theorem stage_nonsquarefree_zero (swap : F → F) (half : R)
    (Lint : Low (R := R) (A := F) (ι := ι)) (g : ι → ι → R) (omega : ι → P → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → F → R) (m : ℕ) (a : F) (d : P →₀ ℕ) (hns : ¬ SquarefreePosition d) :
    (currentAtStage swap half Lint g omega hreg wave m a).coeff d=0 := by
  induction m with
  | zero =>
    apply seed_only_linear wave a d
    intro hd
    obtain ⟨i,rfl⟩ := degree_one_single d hd
    apply hns
    intro j
    by_cases hij : i=j <;> simp [hij]
  | succ m ih =>
    change (currentStep swap half Lint g omega hreg (m+2) _ a).coeff d=0
    rw [coefficient_currentStep]
    have hb : ¬(degree d=m+2 ∧ ProperPosition d) := fun he => hns he.2.2.2
    rw [ite_eq_right hb,add_zero]
    split_ifs <;> simp [ih]

variable {c : Type*} [Fintype c]

theorem actual_Cayley_proper_Euler_offshell (g : ι → ι → R)
    (hg : ∀ mu nu, g mu nu=g nu mu) (ii half third coupling : R)
    (hhalf : 2*half=1) (cutoff : ℕ) (hcutoff : 2≤cutoff)
    (omega : ι → P → R) (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → (c×c) → R) (a : c×c) (d : P →₀ ℕ) (hd : ProperPosition d) :
    actualEulerCoefficient half (finiteCayleyAction g ii half third coupling cutoff)
      omega (actualCayleyCurrent g ii half third coupling cutoff omega hreg wave) a d=0 := by
  rw [actual_finite_Cayley_decomposition g ii half third coupling cutoff hcutoff]
  exact proper_Euler_offshell Prod.swap transpose_involutive half hhalf _ g hg omega hreg
    (actual_finite_Cayley_Euler_support g ii half third coupling cutoff) wave a d hd

end

end YMEYM.ProperEulerOffShell20261015

