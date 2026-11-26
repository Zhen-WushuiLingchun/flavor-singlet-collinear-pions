import YMEYM.PolynomialProperOrder20261014

/-! Finite positional Fourier modes for the actual 025 Euler polynomial.
The root current will be built from these coefficients. No Euler-zero or
amplitude identity is an input. Position labels are not identified when their
momentum weights or scalar species coincide.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators
open MvPolynomial

namespace YMEYM.ProperEulerFourierModes20261014
noncomputable section
open YMEYM.PolynomialProperOrder20261014
open YMEYM.TwoClosedSecondJetNoether20261014

variable {K F ι P : Type*} [CommRing K] [Fintype P]
local notation "Pos" => MvPolynomial P K
local notation "J" => Jet (R := K) (A := F) (ι := ι)

def momentumWeight (s : P → K) (d : P →₀ ℕ) : K := ∑ i, s i*(d i : K)

def jetMultiplier (omega : ι → P → K) (I : ι →₀ ℕ) (d : P →₀ ℕ) : K :=
  I.prod fun mu r => momentumWeight (omega mu) d ^ r

def modeJetValue (omega : ι → P → K) (x : F → Pos) (j : JetVar F ι) : Pos :=
  ∑ d∈(x j.1).support, monomial d (jetMultiplier omega j.2 d * (x j.1).coeff d)

theorem coefficient_modeJetValue (omega : ι → P → K) (x : F → Pos)
    (a : F) (I : ι →₀ ℕ) (d : P →₀ ℕ) :
    (modeJetValue omega x (a,I)).coeff d = jetMultiplier omega I d * (x a).coeff d := by
  classical
  by_cases hd : d∈(x a).support
  · simp [modeJetValue,coeff_sum,coeff_monomial,hd]
  · have hz : (x a).coeff d=0 := MvPolynomial.notMem_support_iff.mp hd
    simp [modeJetValue,coeff_sum,coeff_monomial,hd,hz]

@[simp] theorem jetMultiplier_zero (omega : ι → P → K) (d : P →₀ ℕ) :
    jetMultiplier omega 0 d=1 := by simp [jetMultiplier]

@[simp] theorem jetMultiplier_single (omega : ι → P → K) (mu : ι)
    (r : ℕ) (d : P →₀ ℕ) : jetMultiplier omega (Finsupp.single mu r) d=momentumWeight (omega mu) d^r := by
  simp [jetMultiplier]

theorem jetMultiplier_add (omega : ι → P → K) (I I2 : ι →₀ ℕ) (d : P →₀ ℕ) :
    jetMultiplier omega (I+I2) d=jetMultiplier omega I d*jetMultiplier omega I2 d := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem modeJetValue_zeroConstant (omega : ι → P → K) (x : F → Pos)
    (hx : ∀ a, ZeroConstant (x a)) (j : JetVar F ι) : ZeroConstant (modeJetValue omega x j) := by
  rcases j with ⟨a,I⟩
  change (modeJetValue omega x (a,I)).coeff 0=0
  rw [coefficient_modeJetValue,hx a,mul_zero]

theorem modeJetValue_belowEq (omega : ι → P → K) {r : ℕ} (x y : F → Pos)
    (hxy : ∀ a, BelowEq r (x a) (y a)) (j : JetVar F ι) :
    BelowEq r (modeJetValue omega x j) (modeJetValue omega y j) := by
  rcases j with ⟨a,I⟩
  intro d hd
  rw [coefficient_modeJetValue,coefficient_modeJetValue,hxy a d hd]

def modeEvaluation (omega : ι → P → K) (x : F → Pos) : J →+* Pos :=
  eval₂Hom C (modeJetValue omega x)

variable [Fintype F] [Fintype ι]

/-- The literal 025 Euler polynomial evaluated on actual finite Fourier jets. -/
def actualEulerCoefficient (half : K) (L : Low (R := K) (A := F) (ι := ι))
    (omega : ι → P → K) (x : F → Pos) (a : F) (d : P →₀ ℕ) : K :=
  (modeEvaluation omega x (euler half L a)).coeff d

/-- Nonlinear actual Euler coefficients are strictly lower-order in the
current table. The hypothesis inspects the actual Euler polynomial support,
not the Euler-zero equation or the intended current/Ward conclusion. -/
theorem actual_Euler_coefficient_strict (half : K)
    (Lint : Low (R := K) (A := F) (ι := ι)) (omega : ι → P → K)
    {r : ℕ} (x y : F → Pos) (hxy : ∀ a, BelowEq r (x a) (y a))
    (hx : ∀ a, ZeroConstant (x a)) (hy : ∀ a, ZeroConstant (y a))
    (a : F) (hN : ∀ e∈(euler half Lint a).support, 2≤degree e)
    (d : P →₀ ℕ) (hd : degree d≤r) :
    actualEulerCoefficient half Lint omega x a d=actualEulerCoefficient half Lint omega y a d := by
  exact actual_nonlinear_coefficient_strict (modeJetValue omega x) (modeJetValue omega y)
    (modeJetValue_belowEq omega x y hxy) (modeJetValue_zeroConstant omega x hx)
    (modeJetValue_zeroConstant omega y hy) (euler half Lint a) hN d hd

end
end YMEYM.ProperEulerFourierModes20261014
