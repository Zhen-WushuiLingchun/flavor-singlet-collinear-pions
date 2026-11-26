import YMEYM.CayleyEulerCharge20261014
import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CycleChargePolynomial20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFiniteCurrent20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyCurrentCharge20261014.lean`.
Original SHA-256 `64798add3b3987ff28d904bab88d6bb6b347fd453d4922cd7bbf3fb08e5e8e91`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CayleyCurrentCharge20261014

open MvPolynomial
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.CycleChargePolynomial20261014
open YMEYM.CayleyEulerCharge20261014

noncomputable section

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ}

local notation "Pos" => MvPolynomial (Fin h) R

def cyclicWave (i : Fin h) (ab : Fin h×Fin h) : R :=
  if ab.1=i ∧ ab.2=finRotate h i then 1 else 0

theorem literal_cycle_seed (a b : Fin h) :
    seedPolynomial (cyclicWave (R := R)) (a,b)=
      if b=finRotate h a then X a else 0 := by
  unfold seedPolynomial
  rw [Finset.sum_eq_single a]
  · simp only [cyclicWave,true_and,X,apply_ite,monomial_zero]
    split_ifs <;> rfl
  · intro i _ hia
    simp [cyclicWave,Ne.symm hia]
  · simp

theorem cycle_seed_charged : FieldsCharged (seedPolynomial (cyclicWave (R := R) (h := h))) := by
  intro a b
  rw [literal_cycle_seed]
  by_cases hab : b=finRotate h a
  · rw [if_pos hab,hab]
    simpa only [incidence_single,X] using charged_monomial (R := R) (Finsupp.single a 1) 1
  · rw [if_neg hab]
    exact charged_zero _

theorem truncated_fields_charged (r : ℕ) (x : (Fin h×Fin h) → Pos) (hx : FieldsCharged x) :
    FieldsCharged (truncatedFields r x) := fun a b => charged_truncate r (hx a b)

theorem actual_Cayley_currentStep_charged (g : ι → ι → R) (ii half third coupling : R)
    (hhalf : 2*half=1) (cutoff : ℕ) (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (r : ℕ) (x : (Fin h×Fin h) → Pos) (hx : FieldsCharged x) :
    FieldsCharged (currentStep Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff)
      g omega hreg r x) := by
  intro a b d hd
  have hn : (nonlinearPolynomial Prod.swap half
      (finiteCayleyInteraction g ii half third coupling cutoff) omega (truncatedFields r x) (a,b)).coeff d=0 :=
    actual_Cayley_Euler_transpose_charged g ii half third coupling hhalf cutoff omega _
      (truncated_fields_charged r x hx) a b d hd
  rw [coefficient_currentStep]
  simp only [hx a b d hd,hn,neg_zero,zero_mul]
  split_ifs <;> simp

theorem actual_Cayley_stage_charged (g : ι → ι → R) (ii half third coupling : R)
    (hhalf : 2*half=1) (cutoff : ℕ) (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d)) (m : ℕ) :
    FieldsCharged (currentAtStage Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff)
      g omega hreg cyclicWave m) := by
  induction m with
  | zero => exact cycle_seed_charged
  | succ m ih => exact actual_Cayley_currentStep_charged g ii half third coupling hhalf cutoff omega hreg (m+2) _ ih

theorem actual_Cayley_current_charged (g : ι → ι → R) (ii half third coupling : R)
    (hhalf : 2*half=1) (cutoff : ℕ) (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d)) :
    FieldsCharged (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave) :=
  actual_Cayley_stage_charged g ii half third coupling hhalf cutoff omega hreg _

theorem actual_Cayley_current_coefficient_charge (g : ι → ι → R) (ii half third coupling : R)
    (hhalf : 2*half=1) (cutoff : ℕ) (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (a b : Fin h) (d : Fin h →₀ ℕ)
    (hd : (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave (a,b)).coeff d≠0) :
    incidence d=endpoint a b := by
  by_contra hbad
  exact hd (actual_Cayley_current_charged g ii half third coupling hhalf cutoff omega hreg a b d hbad)

end

end YMEYM.CayleyCurrentCharge20261014

