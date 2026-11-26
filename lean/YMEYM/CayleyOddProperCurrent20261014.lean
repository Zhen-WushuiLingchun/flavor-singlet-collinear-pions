import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.PolynomialOddComposition20261014
import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyDensityHomogeneous20261014
import YMEYM.CayleyEvenDensity20261014
import YMEYM.JetFactorDegree20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFiniteCurrent20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyOddProperCurrent20261014.lean`.
Original SHA-256 `fe239e0a8aa9ac56749ab2ec0fa3a0a78269d313a2b5b7ac08c3254e6232eba9`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CayleyOddProperCurrent20261014

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TwoClosedInvariantHilbert20261014
open YMEYM.CayleyDensityContractions20261014
open YMEYM.CayleyEvenDensity20261014
open YMEYM.CayleyEulerDescent20261014
open YMEYM.JetFactorDegree20261014
open YMEYM.CayleyDensityHomogeneous20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.PolynomialOddComposition20261014

noncomputable section

section ActualAction

variable {R c ι : Type*} [CommRing R] [Fintype c] [Fintype ι]

theorem actual_kinetic_embedded_Taylor_even (g : ι → ι → R) (ii half : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (d : ℕ) :
    signPolynomial (embed (kineticTaylor (c := c) g ii half d))=
      embed (kineticTaylor g ii half d) := by
  by_cases hd : Even d
  · exact signPolynomial_even_homogeneous
      (actual_embed_homogeneous (actual_kinetic_Taylor_homogeneous g ii half d)) hd
  · have hz : embed (kineticTaylor (c := c) g ii half d)=0 :=
      actual_kinetic_embedded_generator_odd_zero ii half hii hhalf g d (Nat.not_even_iff_odd.mp hd)
    rw [hz,map_zero]

theorem actual_l6_embedded_Taylor_even (g : ι → ι → R) (ii half third : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (d : ℕ) :
    signPolynomial (embed (l6Taylor (c := c) g ii third d))=embed (l6Taylor g ii third d) := by
  by_cases hd : Even d
  · exact signPolynomial_even_homogeneous
      (actual_embed_homogeneous (actual_l6_Taylor_homogeneous g ii third d)) hd
  · have hz : embed (l6Taylor (c := c) g ii third d)=0 :=
      actual_l6_embedded_generator_odd_zero ii half third hii hhalf g d (Nat.not_even_iff_odd.mp hd)
    rw [hz,map_zero]

theorem actual_finite_Cayley_interaction_embedded_even (g : ι → ι → R)
    (ii half third coupling : R) (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ) :
    signPolynomial (embed (finiteCayleyInteraction (c := c) g ii half third coupling cutoff))=
      embed (finiteCayleyInteraction g ii half third coupling cutoff) := by
  simp only [finiteCayleyInteraction,map_add,map_mul,map_sum,embed_C,signPolynomial_C,
    actual_kinetic_embedded_Taylor_even g ii half hii hhalf,
    actual_l6_embedded_Taylor_even g ii half third hii hhalf]

theorem actual_finite_Cayley_nonlinear_Euler_sign (g : ι → ι → R)
    (ii half third coupling : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (cutoff : ℕ) (a : c×c) :
    signPolynomial (euler half (finiteCayleyInteraction g ii half third coupling cutoff) a)=
      -euler half (finiteCayleyInteraction g ii half third coupling cutoff) a :=
  actual_Euler_odd_of_embedded_even half hhalf _
    (actual_finite_Cayley_interaction_embedded_even g ii half third coupling hii hhalf cutoff) a

end ActualAction

section RecursiveCurrent

variable {R F ι P : Type*} [CommRing R] [Fintype F] [Fintype ι] [Fintype P]

local notation "Pos" => MvPolynomial P R

local notation "L" => Low (R := R) (A := F) (ι := ι)

omit [Fintype F] in
theorem truncatedFields_odd (r : ℕ) (x : F → Pos) (hx : ∀ a, OddPolynomial (x a)) (a : F) :
    OddPolynomial (truncatedFields r x a) := by
  intro d hd
  rw [truncatedFields,coefficient_truncate]
  split_ifs <;> simp [hx a d hd]

omit [Fintype F] in
theorem nonlinearPolynomial_odd (swap : F → F) (half : R) (hhalf : 2*half=1)
    (Lint : L) (omega : ι → P → R) (x : F → Pos) (hx : ∀ a, OddPolynomial (x a))
    (hN : ∀ a, signPolynomial (euler half Lint a)= -euler half Lint a) (a : F) :
    OddPolynomial (nonlinearPolynomial swap half Lint omega x a) :=
  modeEvaluation_odd half hhalf omega x hx _ (hN (swap a))

theorem currentStep_odd (swap : F → F) (half : R) (hhalf : 2*half=1)
    (Lint : L) (g : ι → ι → R) (omega : ι → P → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, signPolynomial (euler half Lint a)= -euler half Lint a)
    (r : ℕ) (x : F → Pos) (hx : ∀ a, OddPolynomial (x a)) (a : F) :
    OddPolynomial (currentStep swap half Lint g omega hreg r x a) := by
  intro d hd
  have hn := nonlinearPolynomial_odd swap half hhalf Lint omega (truncatedFields r x)
    (truncatedFields_odd r x hx) hN a d hd
  rw [coefficient_currentStep]
  simp only [hx a d hd,hn,neg_zero,zero_mul]
  split_ifs <;> simp

theorem seed_odd (wave : P → F → R) (a : F) : OddPolynomial (seedPolynomial wave a) := by
  intro d hd
  apply seed_only_linear wave a d
  intro h
  rcases hd with ⟨k,hk⟩
  omega

theorem currentAtStage_odd (swap : F → F) (half : R) (hhalf : 2*half=1)
    (Lint : L) (g : ι → ι → R) (omega : ι → P → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, signPolynomial (euler half Lint a)= -euler half Lint a)
    (wave : P → F → R) (m : ℕ) (a : F) :
    OddPolynomial (currentAtStage swap half Lint g omega hreg wave m a) := by
  induction m generalizing a with
  | zero => exact seed_odd wave a
  | succ m ih => exact currentStep_odd swap half hhalf Lint g omega hreg hN (m+2) _ ih a

theorem properCurrent_odd (swap : F → F) (half : R) (hhalf : 2*half=1)
    (Lint : L) (g : ι → ι → R) (omega : ι → P → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hN : ∀ a, signPolynomial (euler half Lint a)= -euler half Lint a)
    (wave : P → F → R) (a : F) :
    OddPolynomial (properCurrent swap half Lint g omega hreg wave a) :=
  currentAtStage_odd swap half hhalf Lint g omega hreg hN wave _ a

end RecursiveCurrent

section LiteralInstance

variable {R c ι P : Type*} [CommRing R] [Fintype c] [Fintype ι] [Fintype P]

theorem actual_Cayley_current_even_coefficient_zero (g : ι → ι → R)
    (ii half third coupling : R) (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ)
    (omega : ι → P → R) (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → (c×c) → R) (a : c×c) (d : P →₀ ℕ) (hd : Even (degree d)) :
    (actualCayleyCurrent g ii half third coupling cutoff omega hreg wave a).coeff d=0 :=
  properCurrent_odd Prod.swap half hhalf _ g omega hreg
    (actual_finite_Cayley_nonlinear_Euler_sign g ii half third coupling hii hhalf cutoff) wave a d hd

theorem actual_Cayley_current_odd (g : ι → ι → R)
    (ii half third coupling : R) (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ)
    (omega : ι → P → R) (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → (c×c) → R) (a : c×c) :
    OddPolynomial (actualCayleyCurrent g ii half third coupling cutoff omega hreg wave a) :=
  actual_Cayley_current_even_coefficient_zero g ii half third coupling hii hhalf cutoff omega hreg wave a

end LiteralInstance

section Dual

end Dual

end

end YMEYM.CayleyOddProperCurrent20261014

