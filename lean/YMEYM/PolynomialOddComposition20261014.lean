import YMEYM.CayleyEulerDescent20261014
import YMEYM.JetFactorDegree20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/PolynomialOddComposition20261014.lean`.
Original SHA-256 `eb4e1d85e695ecb22c0818554d6abf4dcc3a323f4fffa18e65a6841f9597d6b5`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.PolynomialOddComposition20261014

open MvPolynomial
open YMEYM.PolynomialProperOrder20261014
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.CayleyEulerDescent20261014
open YMEYM.JetFactorDegree20261014
open YMEYM.ProperEulerFourierModes20261014

noncomputable section

section Sign

variable {R σ τ : Type*} [CommRing R]

def signTerms (f : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ d∈f.support, monomial d ((-1 : R)^degree d*f.coeff d)

theorem signTerms_coeff (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (signTerms f).coeff d=(-1 : R)^degree d*f.coeff d := by
  by_cases hd : d∈f.support
  · simp [signTerms,coeff_monomial,hd]
  · have hz : f.coeff d=0 := notMem_support_iff.mp hd
    simp [signTerms,coeff_monomial,hd,hz]

def signPolynomial : MvPolynomial σ R →+* MvPolynomial σ R where
  toFun := signTerms
  map_zero' := by apply MvPolynomial.ext; intro d; simp [signTerms_coeff]
  map_one' := by
    apply MvPolynomial.ext
    intro d
    rw [signTerms_coeff]
    by_cases hd : d=0
    · subst d; simp
    · simp only [coeff_one,ite_eq_right (Ne.symm hd),mul_zero]
  map_add' f h := by
    apply MvPolynomial.ext
    intro d
    simp only [signTerms_coeff,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_add]
  map_mul' f h := by
    apply MvPolynomial.ext
    intro d
    rw [signTerms_coeff,coeff_mul,coeff_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro uv huv
    have he : degree uv.1+degree uv.2=degree d := by
      rw [← degree_add,Finset.mem_antidiagonal.mp huv]
    rw [signTerms_coeff,signTerms_coeff,← he,pow_add]
    ring1

@[simp] theorem signPolynomial_coeff (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (signPolynomial f).coeff d=(-1 : R)^degree d*f.coeff d := signTerms_coeff f d

@[simp] theorem signPolynomial_C (r : R) : signPolynomial (C r : MvPolynomial σ R)=C r := by
  apply MvPolynomial.ext
  intro d
  rw [signPolynomial_coeff]
  by_cases hd : d=0
  · subst d; simp
  · simp [Ne.symm hd]

@[simp] theorem signPolynomial_monomial (d : σ →₀ ℕ) (r : R) :
    signPolynomial (monomial d r)=monomial d ((-1 : R)^degree d*r) := by
  apply MvPolynomial.ext
  intro e
  rw [signPolynomial_coeff]
  simp only [coeff_monomial]
  split_ifs with h
  · subst e; rfl
  · simp

@[simp] theorem signPolynomial_X (i : σ) : signPolynomial (X i : MvPolynomial σ R)= -X i := by
  rw [X,signPolynomial_monomial,degree_single]
  simp

theorem signPolynomial_homogeneous {n : ℕ} {f : MvPolynomial σ R} (hf : IsHomogeneous f n) :
    signPolynomial f=C ((-1 : R)^n)*f := by
  apply MvPolynomial.ext
  intro d
  rw [signPolynomial_coeff,coeff_C_mul]
  by_cases hd : d∈f.support
  · have he : degree d=n := by
      simpa only [degree,Finsupp.sum] using (hf.degree_eq_sum_deg_support hd).symm
    rw [he]
  · rw [notMem_support_iff.mp hd,mul_zero,mul_zero]

theorem signPolynomial_even_homogeneous {n : ℕ} {f : MvPolynomial σ R}
    (hf : IsHomogeneous f n) (hn : Even n) : signPolynomial f=f := by
  rw [signPolynomial_homogeneous hf,hn.neg_one_pow,map_one,one_mul]

def OddPolynomial (f : MvPolynomial σ R) : Prop :=
  ∀ d, Even (degree d) → f.coeff d=0

theorem oddPolynomial_sign (f : MvPolynomial σ R) (hf : OddPolynomial f) : signPolynomial f= -f := by
  apply MvPolynomial.ext
  intro d
  rw [signPolynomial_coeff]
  change (-1 : R)^degree d*f.coeff d= -f.coeff d
  by_cases he : Even (degree d)
  · rw [hf d he,mul_zero,neg_zero]
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow,neg_one_mul]

theorem sign_oddPolynomial (half : R) (hhalf : 2*half=1)
    (f : MvPolynomial σ R) (hf : signPolynomial f= -f) : OddPolynomial f := by
  intro d hd
  have he := congrArg (fun p : MvPolynomial σ R => p.coeff d) hf
  rw [signPolynomial_coeff,hd.neg_one_pow,one_mul] at he
  change f.coeff d= -f.coeff d at he
  have hz : f.coeff d+f.coeff d=0 := by
    calc
      _ = -f.coeff d+f.coeff d := congrArg (fun z => z+f.coeff d) he
      _ = 0 := neg_add_cancel _
  calc
    f.coeff d=(2*half)*f.coeff d := by rw [hhalf,one_mul]
    _ = half*(f.coeff d+f.coeff d) := by ring1
    _ = 0 := by rw [hz,mul_zero]

theorem signPolynomial_pderiv (i : σ) (f : MvPolynomial σ R) :
    signPolynomial (pderiv i f)= -pderiv i (signPolynomial f) := by
  apply MvPolynomial.ext
  intro d
  rw [signPolynomial_coeff]
  change (-1 : R)^degree d*(pderiv i f).coeff d= -(pderiv i (signPolynomial f)).coeff d
  rw [coeff_pderiv,coeff_pderiv,signPolynomial_coeff,degree_add,degree_single,pow_add]
  simp only [pow_one]
  ring1

theorem signPolynomial_evaluation (v : σ → MvPolynomial τ R)
    (hv : ∀ i, signPolynomial (v i)= -v i) (f : MvPolynomial σ R) :
    signPolynomial (eval₂Hom C v f)=eval₂Hom C v (signPolynomial f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f h hf hh => simp only [map_add,hf,hh]
  | mul_X f i hf => simp only [map_mul,eval₂Hom_X',signPolynomial_X,hv,map_neg,hf]

theorem oddPolynomial_evaluation (half : R) (hhalf : 2*half=1)
    (v : σ → MvPolynomial τ R) (hv : ∀ i, OddPolynomial (v i))
    (f : MvPolynomial σ R) (hf : signPolynomial f= -f) :
    OddPolynomial (eval₂Hom C v f) := by
  apply sign_oddPolynomial half hhalf
  rw [signPolynomial_evaluation v (fun i => oddPolynomial_sign _ (hv i)),hf,map_neg]

end Sign

section Euler

variable {R A ι : Type*} [CommRing R] [Fintype ι]

local notation "J" => Jet (R := R) (A := A) (ι := ι)

omit [Fintype ι] in
theorem signPolynomial_total (mu : ι) (f : J) :
    signPolynomial (total mu f)=total mu (signPolynomial f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f h hf hh => simp only [map_add,hf,hh]
  | mul_X f x hf =>
    rcases x with ⟨a,I⟩
    simp only [total_mul,map_add,map_mul,signPolynomial_X,hf,map_neg,total_X]

omit [Fintype ι] in
theorem signPolynomial_secondWeight (half : R) (mu nu : ι) :
    signPolynomial (secondWeight (A := A) half mu nu)=secondWeight half mu nu := by
  by_cases h : mu=nu <;> simp [secondWeight,h]

theorem signPolynomial_descendedMomentum (half : R) (f : J) (a : A) (mu : ι) :
    signPolynomial (descendedMomentum half f a mu)= -descendedMomentum half (signPolynomial f) a mu := by
  simp only [descendedMomentum,map_sub,signPolynomial_pderiv,map_sum,signPolynomial_total,
    map_mul,signPolynomial_secondWeight,mul_neg,map_neg,Finset.sum_neg_distrib]
  ring1

theorem signPolynomial_descendedEuler (half : R) (f : J) (a : A) :
    signPolynomial (descendedEuler half f a)= -descendedEuler half (signPolynomial f) a := by
  simp only [descendedEuler,map_sub,signPolynomial_pderiv,map_sum,signPolynomial_total,
    signPolynomial_descendedMomentum,map_neg,Finset.sum_neg_distrib]
  ring1

theorem actual_Euler_odd_of_embedded_even (half : R) (hhalf : 2*half=1)
    (L : Low (R := R) (A := A) (ι := ι)) (he : signPolynomial (embed L)=embed L) (a : A) :
    signPolynomial (euler half L a)= -euler half L a := by
  rw [actual_euler_factorization half hhalf,signPolynomial_descendedEuler,he]

end Euler

section Modes

variable {R F ι P : Type*} [CommRing R] [Fintype P]

theorem modeJetValue_odd (omega : ι → P → R) (x : F → MvPolynomial P R)
    (hx : ∀ a, OddPolynomial (x a)) (j : JetVar F ι) : OddPolynomial (modeJetValue omega x j) := by
  rcases j with ⟨a,I⟩
  intro d hd
  rw [coefficient_modeJetValue,hx a d hd,mul_zero]

theorem modeEvaluation_odd (half : R) (hhalf : 2*half=1) (omega : ι → P → R)
    (x : F → MvPolynomial P R) (hx : ∀ a, OddPolynomial (x a))
    (f : Jet (R := R) (A := F) (ι := ι)) (hf : signPolynomial f= -f) :
    OddPolynomial (modeEvaluation omega x f) :=
  oddPolynomial_evaluation half hhalf _ (modeJetValue_odd omega x hx) f hf

end Modes

end

end YMEYM.PolynomialOddComposition20261014

