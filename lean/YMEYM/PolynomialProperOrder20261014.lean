import YMEYM.TwoClosedSecondJetNoether20261014
import Mathlib.Data.Finsupp.Order
import Lean.Elab.Tactic.Omega

/-! Actual coefficient triangularity for a nonlinear Euler polynomial.
No source/current equation is assumed. Every product uses the real multivariate
coefficient antidiagonal and every substitution uses eval2Hom.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators
open MvPolynomial

namespace YMEYM.PolynomialProperOrder20261014
noncomputable section
variable {K P V : Type*} [CommRing K]

def degree (d : P →₀ ℕ) : ℕ := d.sum fun _ m => m

@[simp] theorem degree_zero : degree (0 : P →₀ ℕ)=0 := by simp [degree]

@[simp] theorem degree_add (d e : P →₀ ℕ) : degree (d+e)=degree d+degree e := by
  classical
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

@[simp] theorem degree_single (i : P) (r : ℕ) : degree (Finsupp.single i r)=r := by
  simp [degree]

theorem degree_eq_zero (d : P →₀ ℕ) : degree d=0 ↔ d=0 := by
  classical
  constructor
  · intro h
    have hall : ∀ i∈d.support, d i=0 := Finset.sum_eq_zero_iff.mp h
    apply Finsupp.ext
    intro i
    by_cases hi : i∈d.support
    · exact hall i hi
    · exact Finsupp.notMem_support_iff.mp hi
  · rintro rfl
    exact degree_zero

def BelowEq (r : ℕ) (f g : MvPolynomial P K) : Prop :=
  ∀ d, degree d<r → f.coeff d=g.coeff d

def ZeroConstant (f : MvPolynomial P K) : Prop := f.coeff 0=0

theorem belowEq_refl (r : ℕ) (f : MvPolynomial P K) : BelowEq r f f := fun _ _ => rfl

theorem belowEq_add {r : ℕ} {f g f' g' : MvPolynomial P K}
    (hf : BelowEq r f f') (hg : BelowEq r g g') : BelowEq r (f+g) (f'+g') := by
  intro d hd
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hf d hd,hg d hd]

theorem belowEq_mul {r : ℕ} {f g f' g' : MvPolynomial P K}
    (hf : BelowEq r f f') (hg : BelowEq r g g') : BelowEq r (f*g) (f'*g') := by
  classical
  intro d hd
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro uv huv
  have huv' : uv.1+uv.2=d := Finset.mem_antidiagonal.mp huv
  have hdeg : degree uv.1+degree uv.2=degree d := by rw [← degree_add,huv']
  rw [hf uv.1 (by omega),hg uv.2 (by omega)]

/-- A product of two positive-order fields cannot use an r-th coefficient
of either factor when its total coefficient degree is at most r. -/
theorem coefficient_mul_strict {r : ℕ} {f g f' g' : MvPolynomial P K}
    (hf : BelowEq r f f') (hg : BelowEq r g g')
    (hf0 : ZeroConstant f) (hg0 : ZeroConstant g)
    (hf'0 : ZeroConstant f') (hg'0 : ZeroConstant g')
    (d : P →₀ ℕ) (hd : degree d≤r) : (f*g).coeff d=(f'*g').coeff d := by
  classical
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro uv huv
  have huv' : uv.1+uv.2=d := Finset.mem_antidiagonal.mp huv
  have hdeg : degree uv.1+degree uv.2=degree d := by rw [← degree_add,huv']
  by_cases hu : uv.1=0
  · rw [hu,hf0,hf'0,zero_mul,zero_mul]
  by_cases hv : uv.2=0
  · rw [hv,hg0,hg'0,mul_zero,mul_zero]
  have huPos : 0<degree uv.1 := Nat.pos_of_ne_zero (fun h => hu ((degree_eq_zero _).mp h))
  have hvPos : 0<degree uv.2 := Nat.pos_of_ne_zero (fun h => hv ((degree_eq_zero _).mp h))
  rw [hf uv.1 (by omega),hg uv.2 (by omega)]

theorem evaluation_belowEq {r : ℕ} (x y : V → MvPolynomial P K)
    (hxy : ∀ i, BelowEq r (x i) (y i)) (N : MvPolynomial V K) :
    BelowEq r (eval₂Hom C x N) (eval₂Hom C y N) := by
  classical
  induction N using MvPolynomial.induction_on with
  | C c => simpa only [eval₂Hom_C] using belowEq_refl r (C c : MvPolynomial P K)
  | add N M hN hM => simpa only [map_add] using belowEq_add hN hM
  | mul_X N i hN => simpa only [map_mul,eval₂Hom_X'] using belowEq_mul hN (hxy i)

theorem evaluation_constant (x : V → MvPolynomial P K)
    (hx : ∀ i, ZeroConstant (x i)) (N : MvPolynomial V K) :
    (eval₂Hom C x N).coeff 0=N.coeff 0 := by
  classical
  change constantCoeff (eval₂Hom C x N)=constantCoeff N
  induction N using MvPolynomial.induction_on with
  | C c => simp
  | add N M hN hM => simp only [map_add,hN,hM]
  | mul_X N i hN =>
      simp only [map_mul,eval₂Hom_X',constantCoeff_X]
      change _ * (x i).coeff 0 = _*0
      rw [hx i]
      simp only [mul_zero]

/-- A monomial of at least two field factors splits into two genuine
positive-order factors; no division by a field degree occurs. -/
theorem split_positive_degree (e : V →₀ ℕ) (he : 2≤degree e) :
    ∃ u v : V →₀ ℕ, e=u+v ∧ u≠0 ∧ v≠0 := by
  classical
  have hen : e≠0 := by intro h; rw [h,degree_zero] at he; omega
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hen
  have hip : 1≤e i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  obtain ⟨v,hv⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hip)
  refine ⟨Finsupp.single i 1,v,hv,?_,?_⟩
  · exact Finsupp.single_ne_zero.mpr (by decide)
  · intro h
    rw [h,add_zero] at hv
    rw [hv,degree_single] at he
    omega

theorem coefficient_evaluation_monomial_strict {r : ℕ}
    (x y : V → MvPolynomial P K) (hxy : ∀ i, BelowEq r (x i) (y i))
    (hx : ∀ i, ZeroConstant (x i)) (hy : ∀ i, ZeroConstant (y i))
    (e : V →₀ ℕ) (he : 2≤degree e) (c : K) (d : P →₀ ℕ) (hd : degree d≤r) :
    (eval₂Hom C x (monomial e c)).coeff d = (eval₂Hom C y (monomial e c)).coeff d := by
  classical
  obtain ⟨u,v,huv,hu,hv⟩ := split_positive_degree e he
  have hm : (monomial e c : MvPolynomial V K) = monomial u c*monomial v 1 := by
    rw [monomial_mul_monomial,← huv,mul_one]
  rw [hm,map_mul,map_mul]
  apply coefficient_mul_strict (evaluation_belowEq x y hxy _) (evaluation_belowEq x y hxy _)
  · change (eval₂Hom C x (monomial u c)).coeff 0=0
    rw [evaluation_constant x hx]
    simp [coeff_monomial,hu]
  · change (eval₂Hom C x (monomial v 1)).coeff 0=0
    rw [evaluation_constant x hx]
    simp [coeff_monomial,hv]
  · change (eval₂Hom C y (monomial u c)).coeff 0=0
    rw [evaluation_constant y hy]
    simp [coeff_monomial,hu]
  · change (eval₂Hom C y (monomial v 1)).coeff 0=0
    rw [evaluation_constant y hy]
    simp [coeff_monomial,hv]
  · exact hd

/-- The actual polynomial coefficient at r depends only on coefficients <r,
provided its actual support contains at least two field/jet factors. -/
theorem actual_nonlinear_coefficient_strict {r : ℕ}
    (x y : V → MvPolynomial P K) (hxy : ∀ i, BelowEq r (x i) (y i))
    (hx : ∀ i, ZeroConstant (x i)) (hy : ∀ i, ZeroConstant (y i))
    (N : MvPolynomial V K) (hN : ∀ e∈N.support, 2≤degree e)
    (d : P →₀ ℕ) (hd : degree d≤r) : (eval₂Hom C x N).coeff d=(eval₂Hom C y N).coeff d := by
  classical
  conv_lhs => rw [N.as_sum]
  conv_rhs => rw [N.as_sum]
  simp only [map_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact coefficient_evaluation_monomial_strict x y hxy hx hy e (hN e he) _ d hd

theorem degree_one_single (d : P →₀ ℕ) (hd : degree d=1) :
    ∃ i : P, d=Finsupp.single i 1 := by
  classical
  have hn : d≠0 := by intro h; rw [h,degree_zero] at hd; omega
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  obtain ⟨v,hv⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
  have hv0 : degree v=0 := by
    have h := congrArg degree hv
    rw [degree_add,degree_single,hd] at h
    omega
  exact ⟨i,by simpa only [(degree_eq_zero v).mp hv0,add_zero] using hv⟩

theorem nonlinear_no_linear_coefficient (x : V → MvPolynomial P K)
    (hx : ∀ i, ZeroConstant (x i)) (N : MvPolynomial V K)
    (hN : ∀ e∈N.support, 2≤degree e) (d : P →₀ ℕ) (hd : degree d≤1) :
    (eval₂Hom C x N).coeff d=0 := by
  classical
  have hN0 : N.coeff 0=0 := by
    by_contra h
    have hdegree := hN 0 (mem_support_iff.mpr h)
    rw [degree_zero] at hdegree
    omega
  have hxy : ∀ i, BelowEq 1 (x i) (0 : MvPolynomial P K) := by
    intro i e he
    have he0 : e=0 := (degree_eq_zero _).mp (by omega)
    rw [he0,hx i]
    simp
  rw [actual_nonlinear_coefficient_strict x (fun _ => 0) hxy hx
    (fun _ => by simp [ZeroConstant]) N hN d hd]
  rw [eval₂Hom_zero'_apply,constantCoeff_eq,hN0,map_zero]
  simp

end
end YMEYM.PolynomialProperOrder20261014
