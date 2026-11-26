import YMEYM.ProperEulerFiniteCurrent20261014
import YMEYM.JetFourierEvaluation20261014
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Actual coefficient incidence grading. Charge is an integer-valued function,
not a value in the coefficient ring; no characteristic or domain assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open MvPolynomial
namespace YMEYM.CycleChargePolynomial20261014
noncomputable section
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.CyclicPositionDerivation20261014
variable {R : Type*} [CommRing R] {h : ℕ}
local instance : DecidableEq (Fin h) := Classical.decEq _
local notation "Pos" => MvPolynomial (Fin h) R
local notation "CM" => Matrix (Fin h) (Fin h) Pos

def incidence (d : Fin h →₀ ℕ) : Fin h → ℤ :=
  fun v => (d v : ℤ)-(d ((finRotate h).symm v) : ℤ)
def endpoint (a b : Fin h) : Fin h → ℤ :=
  fun v => (if v=a then 1 else 0)-(if v=b then 1 else 0)
def Charged (q : Fin h → ℤ) (f : Pos) : Prop :=
  ∀ d, incidence d≠q → f.coeff d=0
def MatrixCharged (M : CM) : Prop := ∀ a b, Charged (endpoint a b) (M a b)

@[simp] theorem incidence_zero : incidence (0 : Fin h →₀ ℕ)=0 := by
  funext v
  simp [incidence]
@[simp] theorem incidence_add (d e : Fin h →₀ ℕ) : incidence (d+e)=incidence d+incidence e := by
  funext v
  simp only [incidence,Finsupp.add_apply,Nat.cast_add,Pi.add_apply]
  ring
@[simp] theorem endpoint_self (a : Fin h) : endpoint a a=0 := by
  funext v
  simp [endpoint]
theorem endpoint_telescope (a b c : Fin h) : endpoint a b+endpoint b c=endpoint a c := by
  funext v
  simp only [endpoint,Pi.add_apply]
  ring

theorem incidence_single (i : Fin h) : incidence (Finsupp.single i 1)=endpoint i (finRotate h i) := by
  funext v
  have he : (finRotate h).symm v=i ↔ v=finRotate h i := by
    exact (finRotate h).symm_apply_eq
  have he' : i=(finRotate h).symm v ↔ v=finRotate h i := by rw [eq_comm]; exact he
  have hi : i=v ↔ v=i := eq_comm
  simp only [incidence,endpoint,Finsupp.single_apply,apply_ite,Nat.cast_one,Nat.cast_zero,he',hi]
  split_ifs <;> rfl

theorem charged_zero (q : Fin h → ℤ) : Charged q (0 : Pos) := by
  intro d _
  simp
theorem charged_add {q : Fin h → ℤ} {f g : Pos} (hf : Charged q f) (hg : Charged q g) : Charged q (f+g) := by
  intro d hd
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hf d hd,hg d hd,add_zero]
theorem charged_neg {q : Fin h → ℤ} {f : Pos} (hf : Charged q f) : Charged q (-f) := by
  intro d hd
  simp only [AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,hf d hd,neg_zero]
theorem charged_sum {β : Type*} (s : Finset β) (f : β → Pos) (q : Fin h → ℤ)
    (hf : ∀ b∈s, Charged q (f b)) : Charged q (∑ b∈s, f b) := by
  intro d hd
  rw [coeff_sum]
  exact Finset.sum_eq_zero (fun b hb => hf b hb d hd)
theorem charged_list_sum {q : Fin h → ℤ} (fs : List Pos) (hf : ∀ f∈fs, Charged q f) : Charged q fs.sum := by
  induction fs with
  | nil => exact charged_zero q
  | cons f fs ih => exact charged_add (hf f (by simp)) (ih (fun g hg => hf g (by simp [hg])))

theorem charged_monomial (d : Fin h →₀ ℕ) (r : R) : Charged (incidence d) (monomial d r : Pos) := by
  intro e he
  have hde : d≠e := by rintro rfl; exact he rfl
  simp [coeff_monomial,hde]
theorem charged_C (r : R) : Charged (0 : Fin h → ℤ) (C r : Pos) := by
  simpa only [incidence_zero,← C_apply] using charged_monomial (0 : Fin h →₀ ℕ) r

theorem charged_mul {q r : Fin h → ℤ} {f g : Pos}
    (hf : Charged q f) (hg : Charged r g) : Charged (q+r) (f*g) := by
  intro d hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro uv huv
  have huv' : uv.1+uv.2=d := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  by_cases hu : incidence uv.1=q
  · have hv : incidence uv.2≠r := by
      intro hv
      apply hd
      rw [← huv',incidence_add,hu,hv]
    rw [hg uv.2 hv,mul_zero]
  · rw [hf uv.1 hu,zero_mul]

theorem charged_C_mul {q : Fin h → ℤ} (r : R) {f : Pos} (hf : Charged q f) : Charged q (C r*f) := by
  simpa only [zero_add] using charged_mul (charged_C r) hf

theorem matrix_charged_zero : MatrixCharged (0 : CM) := fun a b => charged_zero (endpoint a b)
theorem matrix_charged_add {M N : CM} (hM : MatrixCharged M) (hN : MatrixCharged N) : MatrixCharged (M+N) :=
  fun a b => charged_add (hM a b) (hN a b)
theorem matrix_charged_mul {M N : CM} (hM : MatrixCharged M) (hN : MatrixCharged N) : MatrixCharged (M*N) := by
  intro a b
  rw [Matrix.mul_apply]
  apply charged_sum
  intro k _
  simpa only [endpoint_telescope] using charged_mul (hM a k) (hN k b)
theorem matrix_charged_one : MatrixCharged (1 : CM) := by
  intro a b
  by_cases hab : a=b
  · subst b
    simpa only [Matrix.one_apply_eq,endpoint_self,map_one] using charged_C (1 : R)
  · simpa [Matrix.one_apply,hab] using charged_zero (R := R) (endpoint a b)

theorem charged_truncate {q : Fin h → ℤ} (r : ℕ) {f : Pos} (hf : Charged q f) : Charged q (truncate r f) := by
  intro d hd
  rw [coefficient_truncate]
  split_ifs <;> simp [hf d hd]

theorem charged_positionDeriv {q : Fin h → ℤ} (s : Fin h → R) {f : Pos}
    (hf : Charged q f) : Charged q (positionDeriv s f) := by
  intro d hd
  rw [coefficient_positionDeriv,hf d hd,mul_zero]

variable {ι F : Type*} [Fintype ι]

theorem actual_multiplier_agrees (omega : ι → Fin h → R) (I : ι →₀ ℕ) (d : Fin h →₀ ℕ) :
    jetMultiplier omega I d=YMEYM.JetFourierEvaluation20261014.jetMultiplier omega I d := by
  exact Finsupp.prod_fintype I (fun mu r => momentumWeight (omega mu) d^r) (fun _ => pow_zero _)

theorem actual_mode_value_agrees (omega : ι → Fin h → R) (x : F → Pos) (a : F) (I : ι →₀ ℕ) :
    modeJetValue omega x (a,I)=YMEYM.JetFourierEvaluation20261014.multiFourier omega I (x a) := by
  apply MvPolynomial.ext
  intro d
  rw [coefficient_modeJetValue,YMEYM.JetFourierEvaluation20261014.coefficient_multiFourier,
    actual_multiplier_agrees]

theorem actual_modes_agree (omega : ι → Fin h → R) (x : F → Pos)
    (f : Jet (R := R) (A := F) (ι := ι)) :
    modeEvaluation omega x f=YMEYM.JetFourierEvaluation20261014.evaluateJet omega x f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [modeEvaluation,YMEYM.JetFourierEvaluation20261014.evaluateJet]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f j hf =>
    rcases j with ⟨a,I⟩
    rw [map_mul,map_mul,hf]
    simp only [modeEvaluation,eval₂Hom_X',YMEYM.JetFourierEvaluation20261014.evaluateJet_X,
      actual_mode_value_agrees]

theorem actual_mode_total (omega : ι → Fin h → R) (x : F → Pos) (mu : ι)
    (f : Jet (R := R) (A := F) (ι := ι)) :
    modeEvaluation omega x (total mu f)=positionDeriv (omega mu) (modeEvaluation omega x f) := by
  rw [actual_modes_agree,YMEYM.JetFourierEvaluation20261014.evaluateJet_total,← actual_modes_agree]

theorem charged_modeJetValue (omega : ι → Fin h → R) (x : F → Pos) (a : F) (I : ι →₀ ℕ)
    (q : Fin h → ℤ) (hx : Charged q (x a)) : Charged q (modeJetValue omega x (a,I)) := by
  intro d hd
  rw [coefficient_modeJetValue,hx d hd,mul_zero]

end
end YMEYM.CycleChargePolynomial20261014
