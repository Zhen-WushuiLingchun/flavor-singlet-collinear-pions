import YMEYM.ActualKineticEuler20261014

/-! A literal next-order root current from the actual interaction Euler.
The inverse is selected only for proper squarefree position channels; outside
that domain it is zero, and the total hard mode is never inverted.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators
open MvPolynomial

namespace YMEYM.ProperEulerCurrentStep20261014
noncomputable section
attribute [local instance] Classical.propDecidable
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ActualKineticEuler20261014

variable {K F ι P : Type*} [CommRing K] [Fintype F] [Fintype ι] [Fintype P]
local notation "Pos" => MvPolynomial P K
local notation "L" => Low (R := K) (A := F) (ι := ι)

def SquarefreePosition (d : P →₀ ℕ) : Prop := ∀ i, d i≤1

def ProperPosition (d : P →₀ ℕ) : Prop :=
  2≤degree d ∧ degree d<Fintype.card P ∧ SquarefreePosition d

def properInverse (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d)) (d : P →₀ ℕ) : K :=
  if hd : ProperPosition d then ↑((hreg d hd).unit⁻¹) else 0

theorem properInverse_channel (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (d : P →₀ ℕ) (hd : ProperPosition d) :
    kineticChannel g omega d*properInverse g omega hreg d=1 := by
  rw [properInverse,dif_pos hd]
  calc
    _ = (↑(hreg d hd).unit : K) * (↑((hreg d hd).unit⁻¹) : K) :=
      congrArg (fun z : K => z*↑((hreg d hd).unit⁻¹)) (hreg d hd).unit_spec.symm
    _ = 1 := Units.mul_inv _

theorem total_hard_inverse_absent (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (d : P →₀ ℕ) (hd : Fintype.card P≤degree d) : properInverse g omega hreg d=0 := by
  rw [properInverse,dif_neg (by intro h; exact (not_lt_of_ge hd) h.2.1)]

def truncate (r : ℕ) (f : Pos) : Pos :=
  ∑ d∈f.support.filter (fun d => degree d<r), monomial d (f.coeff d)

theorem coefficient_truncate (r : ℕ) (f : Pos) (d : P →₀ ℕ) :
    (truncate r f).coeff d=if degree d<r then f.coeff d else 0 := by
  classical
  by_cases hd : d∈f.support
  · simp [truncate,coeff_monomial,hd]
  · have hz : f.coeff d=0 := notMem_support_iff.mp hd
    simp [truncate,coeff_monomial,hd,hz]

def truncatedFields (r : ℕ) (x : F → Pos) : F → Pos := fun a => truncate r (x a)

theorem truncate_belowEq (r : ℕ) (x : F → Pos) (a : F) :
    BelowEq r (truncatedFields r x a) (x a) := by
  intro d hd
  rw [truncatedFields,coefficient_truncate,if_pos hd]

theorem truncate_zeroConstant (r : ℕ) (x : F → Pos) (hx : ∀ a, ZeroConstant (x a)) (a : F) :
    ZeroConstant (truncatedFields r x a) := by
  simp only [ZeroConstant,truncatedFields,coefficient_truncate,degree_zero,hx a]
  split_ifs
  · exact hx a
  · rfl

def nonlinearPolynomial (swap : F → F) (half : K) (Lint : L) (omega : ι → P → K) (x : F → Pos) (a : F) : Pos :=
  modeEvaluation omega x (euler half Lint (swap a))

def correctionShell (swap : F → F) (half : K) (Lint : L) (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (r : ℕ) (x : F → Pos) (a : F) : Pos :=
  let N := nonlinearPolynomial swap half Lint omega (truncatedFields r x) a
  ∑ d∈N.support.filter (fun d => degree d=r ∧ ProperPosition d),
    monomial d (-N.coeff d*properInverse g omega hreg d)

theorem coefficient_correctionShell (swap : F → F) (half : K) (Lint : L) (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (r : ℕ) (x : F → Pos) (a : F) (d : P →₀ ℕ) :
    (correctionShell swap half Lint g omega hreg r x a).coeff d =
      if degree d=r ∧ ProperPosition d then
        -(nonlinearPolynomial swap half Lint omega (truncatedFields r x) a).coeff d*properInverse g omega hreg d
      else 0 := by
  classical
  by_cases hd : d∈(nonlinearPolynomial swap half Lint omega (truncatedFields r x) a).support
  · by_cases hp : degree d=r ∧ ProperPosition d <;>
      simp [correctionShell,coeff_monomial,hd,hp]
  · have hz : (nonlinearPolynomial swap half Lint omega (truncatedFields r x) a).coeff d=0 :=
      notMem_support_iff.mp hd
    simp [correctionShell,coeff_monomial,hd,hz]

def currentStep (swap : F → F) (half : K) (Lint : L) (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (r : ℕ) (x : F → Pos) (a : F) : Pos :=
  truncatedFields r x a + correctionShell swap half Lint g omega hreg r x a

theorem coefficient_currentStep (swap : F → F) (half : K) (Lint : L) (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (r : ℕ) (x : F → Pos) (a : F) (d : P →₀ ℕ) :
    (currentStep swap half Lint g omega hreg r x a).coeff d =
      (if degree d<r then (x a).coeff d else 0) +
      (if degree d=r ∧ ProperPosition d then
        -(nonlinearPolynomial swap half Lint omega (truncatedFields r x) a).coeff d*properInverse g omega hreg d else 0) := by
  simp only [currentStep,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    truncatedFields,coefficient_truncate,coefficient_correctionShell]

theorem currentStep_belowEq (swap : F → F) (half : K) (Lint : L) (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (r : ℕ) (x : F → Pos) (a : F) : BelowEq r (currentStep swap half Lint g omega hreg r x a) (x a) := by
  intro d hd
  rw [coefficient_currentStep,if_pos hd,if_neg (by omega),add_zero]

theorem currentStep_zeroConstant (swap : F → F) (half : K) (Lint : L) (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (r : ℕ) (hr : 0<r) (x : F → Pos) (hx : ∀ a, ZeroConstant (x a)) (a : F) :
    ZeroConstant (currentStep swap half Lint g omega hreg r x a) := by
  change (currentStep swap half Lint g omega hreg r x a).coeff 0=0
  rw [currentStep_belowEq swap half Lint g omega hreg r x a 0 (by simpa only [degree_zero] using hr),hx a]

/-- The actual next root coefficient kills the actual 025 Euler coefficient
at that order, using only a proper kinetic channel unit and strict dependency. -/
theorem actual_current_step_solves_Euler (swap : F → F) (hinv : Function.Involutive swap)
    (half : K) (hhalf : 2*half=1)
    (Lint : L) (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, ∀ e∈(euler half Lint a).support, 2≤degree e)
    (r : ℕ) (x : F → Pos) (hx : ∀ a, ZeroConstant (x a)) (a : F)
    (d : P →₀ ℕ) (hd : ProperPosition d) (hdeg : degree d=r) :
    actualEulerCoefficient half (pairedKineticLagrangian half g swap+Lint) omega
      (currentStep swap half Lint g omega hreg r x) (swap a) d=0 := by
  have hr : 0<r := by have := hd.1; omega
  have hbelow : ∀ b, BelowEq r (currentStep swap half Lint g omega hreg r x b) (truncatedFields r x b) := by
    intro b e he
    rw [currentStep_belowEq swap half Lint g omega hreg r x b e he,
      truncatedFields,coefficient_truncate,if_pos he]
  have hnonlinear := actual_Euler_coefficient_strict half Lint omega
    (currentStep swap half Lint g omega hreg r x) (truncatedFields r x) hbelow
    (currentStep_zeroConstant swap half Lint g omega hreg r hr x hx) (truncate_zeroConstant r x hx)
    (swap a) (hN (swap a)) d (by omega)
  rw [actual_paired_Euler_coefficient_decomposition half hhalf g hg swap hinv,hnonlinear,coefficient_currentStep,
    if_neg (by omega),if_pos ⟨hdeg,hd⟩,zero_add]
  change kineticChannel g omega d * (-_ * properInverse g omega hreg d) +
    (nonlinearPolynomial swap half Lint omega (truncatedFields r x) a).coeff d=0
  calc
    _ = -(nonlinearPolynomial swap half Lint omega (truncatedFields r x) a).coeff d *
        (kineticChannel g omega d*properInverse g omega hreg d) +
        (nonlinearPolynomial swap half Lint omega (truncatedFields r x) a).coeff d := by ring
    _ = 0 := by rw [properInverse_channel g omega hreg d hd,mul_one,neg_add_cancel]

/-- Lower actual Euler coefficients are unchanged; their vanishing is
proved internally by iterating the step, never supplied as a final premise. -/
theorem currentStep_preserves_lower_Euler (swap : F → F) (half : K) (Laction Lint : L) (g : ι → ι → K)
    (omega : ι → P → K) (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (r : ℕ) (x : F → Pos) (a : F) (d : P →₀ ℕ) (hd : degree d<r) :
    actualEulerCoefficient half Laction omega (currentStep swap half Lint g omega hreg r x) a d =
      actualEulerCoefficient half Laction omega x a d := by
  exact evaluation_belowEq (modeJetValue omega (currentStep swap half Lint g omega hreg r x))
    (modeJetValue omega x) (modeJetValue_belowEq omega _ _
      (currentStep_belowEq swap half Lint g omega hreg r x)) (euler half Laction a) d hd

end
end YMEYM.ProperEulerCurrentStep20261014
