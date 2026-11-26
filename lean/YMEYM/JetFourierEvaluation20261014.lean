import YMEYM.CyclicPositionDerivation20261014
import YMEYM.TwoClosedSecondJetNoether20261014
import Lean.Elab.Tactic.Omega

/-! Evaluation of the actual free jet algebra in finite position polynomials.
The monomial multiplier is proved to be actual iterated mkDerivation.
No derivative-intertwining or derivative-commutation hypothesis is used. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace YMEYM.JetFourierEvaluation20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.CyclicPositionDerivation20261014
open YMEYM.TwoClosedSecondJetNoether20261014
open MvPolynomial
open scoped BigOperators Classical
noncomputable section
variable {K : Type*} [CommRing K] {A ι : Type*} [Fintype ι] {n : ℕ}

def jetMultiplier (q : ι → Fin n → K) (I : ι →₀ ℕ) (d : Fin n →₀ ℕ) : K :=
  ∏ mu : ι, (positionWeight (q mu) d) ^ (I mu)

def multiFourier (q : ι → Fin n → K) (I : ι →₀ ℕ)
    (f : Variables K n) : Variables K n :=
  ∑ d ∈ f.support, monomial d (jetMultiplier q I d * f.coeff d)

theorem coefficient_multiFourier (q : ι → Fin n → K) (I : ι →₀ ℕ)
    (f : Variables K n) (d : Fin n →₀ ℕ) :
    (multiFourier q I f).coeff d = jetMultiplier q I d * f.coeff d := by
  simp only [multiFourier, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hd : d ∈ f.support
  · simp [hd]
  · simp [hd, MvPolynomial.notMem_support_iff.mp hd]

theorem jetMultiplier_zero (q : ι → Fin n → K) (d : Fin n →₀ ℕ) :
    jetMultiplier q 0 d = 1 := by simp [jetMultiplier]

theorem jetMultiplier_add (q : ι → Fin n → K) (I J : ι →₀ ℕ)
    (d : Fin n →₀ ℕ) :
    jetMultiplier q (I + J) d = jetMultiplier q I d * jetMultiplier q J d := by
  simp only [jetMultiplier, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem jetMultiplier_single (q : ι → Fin n → K) (mu : ι)
    (d : Fin n →₀ ℕ) :
    jetMultiplier q (Finsupp.single mu 1) d = positionWeight (q mu) d := by
  simp [jetMultiplier, Finsupp.single_apply]

theorem multiFourier_zero (q : ι → Fin n → K) (f : Variables K n) :
    multiFourier q 0 f = f := by
  apply MvPolynomial.ext
  intro d
  simp only [coefficient_multiFourier, jetMultiplier_zero, one_mul]

theorem multiFourier_add_index (q : ι → Fin n → K) (I J : ι →₀ ℕ)
    (f : Variables K n) :
    multiFourier q (I + J) f = multiFourier q I (multiFourier q J f) := by
  apply MvPolynomial.ext
  intro d
  simp only [coefficient_multiFourier, jetMultiplier_add]
  ring

theorem multiFourier_single (q : ι → Fin n → K) (mu : ι) (f : Variables K n) :
    multiFourier q (Finsupp.single mu 1) f = positionDeriv (q mu) f := by
  apply MvPolynomial.ext
  intro d
  simp only [coefficient_multiFourier, jetMultiplier_single, coefficient_positionDeriv]

theorem multiFourier_successor (q : ι → Fin n → K) (I : ι →₀ ℕ)
    (mu : ι) (f : Variables K n) :
    multiFourier q (I + Finsupp.single mu 1) f =
      positionDeriv (q mu) (multiFourier q I f) := by
  rw [add_comm, multiFourier_add_index, multiFourier_single]

def derivativeIndex (l : List ι) : ι →₀ ℕ :=
  l.foldr (fun mu I => I + Finsupp.single mu 1) 0

def iteratedPosition (q : ι → Fin n → K) (l : List ι)
    (f : Variables K n) : Variables K n :=
  l.foldr (fun mu p => positionDeriv (q mu) p) f

theorem derivativeIndex_append (l m : List ι) :
    derivativeIndex (l ++ m) = derivativeIndex l + derivativeIndex m := by
  induction l with
  | nil => simp [derivativeIndex]
  | cons mu l ih =>
    change derivativeIndex (l ++ m) + Finsupp.single mu 1 =
      (derivativeIndex l + Finsupp.single mu 1) + derivativeIndex m
    rw [ih]
    ac_rfl

theorem derivativeIndex_replicate (k : ℕ) (mu : ι) :
    derivativeIndex (List.replicate k mu) = Finsupp.single mu k := by
  induction k with
  | zero => simp [derivativeIndex]
  | succ k ih =>
    change derivativeIndex (List.replicate k mu) + Finsupp.single mu 1 =
      Finsupp.single mu (k + 1)
    rw [ih, ← Finsupp.single_add]

theorem every_index_has_derivative_list (I : ι →₀ ℕ) :
    ∃ l : List ι, derivativeIndex l = I := by
  induction I using Finsupp.induction with
  | zero => exact ⟨[], rfl⟩
  | single_add mu k I _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨List.replicate k mu ++ l, by
      rw [derivativeIndex_append, derivativeIndex_replicate, hl]⟩

theorem multiFourier_is_actual_iteration (q : ι → Fin n → K) (l : List ι)
    (f : Variables K n) :
    multiFourier q (derivativeIndex l) f = iteratedPosition q l f := by
  induction l with
  | nil => exact multiFourier_zero q f
  | cons mu l ih =>
    simp only [derivativeIndex, List.foldr_cons, iteratedPosition] at *
    rw [multiFourier_successor, ih]

theorem multiFourier_is_actual_iteration_any_index (q : ι → Fin n → K)
    (I : ι →₀ ℕ) (f : Variables K n) :
    ∃ l : List ι, derivativeIndex l = I ∧
      multiFourier q I f = iteratedPosition q l f := by
  obtain ⟨l, hl⟩ := every_index_has_derivative_list I
  exact ⟨l, hl, by rw [← hl, multiFourier_is_actual_iteration]⟩

theorem actual_iteration_order_independent (q : ι → Fin n → K)
    (l m : List ι) (h : derivativeIndex l = derivativeIndex m)
    (f : Variables K n) :
    iteratedPosition q l f = iteratedPosition q m f := by
  rw [← multiFourier_is_actual_iteration, ← multiFourier_is_actual_iteration, h]

def jetValue (q : ι → Fin n → K) (f : A → Variables K n)
    (x : JetVar A ι) : Variables K n := multiFourier q x.2 (f x.1)

def evaluateJet (q : ι → Fin n → K) (f : A → Variables K n) :
    Jet (R := K) (A := A) (ι := ι) →ₐ[K] Variables K n := aeval (jetValue q f)

@[simp] theorem evaluateJet_X (q : ι → Fin n → K) (f : A → Variables K n)
    (a : A) (I : ι →₀ ℕ) :
    evaluateJet q f (X (a, I)) = multiFourier q I (f a) := by
  simp [evaluateJet, jetValue]

@[simp] theorem evaluateJet_C (q : ι → Fin n → K) (f : A → Variables K n)
    (c : K) : evaluateJet q f (C c) = C c := by simp [evaluateJet]

theorem evaluateJet_total (q : ι → Fin n → K) (f : A → Variables K n)
    (mu : ι) (J : Jet (R := K) (A := A) (ι := ι)) :
    evaluateJet q f (total mu J) = positionDeriv (q mu) (evaluateJet q f J) := by
  induction J using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.derivation_C]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X p x hp =>
    rcases x with ⟨a, I⟩
    rw [total_mul, map_add, map_mul, map_mul, hp, total_X]
    simp only [evaluateJet_X]
    rw [multiFourier_successor]
    rw [map_mul, Derivation.leibniz]
    simp only [evaluateJet_X, smul_eq_mul]
    ring

@[simp] theorem evaluateJet_phi (q : ι → Fin n → K) (f : A → Variables K n)
    (a : A) : evaluateJet q f (phi a) = f a := by
  rw [phi, evaluateJet_X, multiFourier_zero]

@[simp] theorem evaluateJet_v (q : ι → Fin n → K) (f : A → Variables K n)
    (a : A) (mu : ι) :
    evaluateJet q f (v a mu) = positionDeriv (q mu) (f a) := by
  rw [v, evaluateJet_X, multiFourier_single]

@[simp] theorem evaluateJet_w (q : ι → Fin n → K) (f : A → Variables K n)
    (a : A) (mu nu : ι) :
    evaluateJet q f (w a mu nu) = positionDeriv (q nu) (positionDeriv (q mu) (f a)) := by
  rw [w, evaluateJet_X, multiFourier_successor, multiFourier_single]

theorem evaluated_total_commute (q : ι → Fin n → K) (f : A → Variables K n)
    (mu nu : ι) (J : Jet (R := K) (A := A) (ι := ι)) :
    evaluateJet q f (total mu (total nu J)) =
      evaluateJet q f (total nu (total mu J)) := by
  simp only [evaluateJet_total]
  exact positionDeriv_commute (q mu) (q nu) _

end
end YMEYM.JetFourierEvaluation20261014
