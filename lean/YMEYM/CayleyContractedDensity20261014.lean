import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Trace
import YMEYM.QTDSLocalAlgebra119
import YMEYM.TwoClosedInvariantHilbert20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyContractedDensity20261014.lean`.
Original SHA-256 `bc396b04241395c52b7ae36605a4484bde0853307d8fd7c1dcdef1ac42609338`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators

namespace YMEYM.CayleyContractedDensity20261014

open YMEYM.QTDSLocalAlgebra119
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TwoClosedInvariantHilbert20261014
open YMEYM.TwoClosedSecondJetNoether20261014

noncomputable section

section OrderedSeries

variable {S : Type*} [Ring S]

def linear (x : S) : PowerSeries S := PowerSeries.C x * PowerSeries.X

def geometric (x : S) : PowerSeries S := PowerSeries.mk fun n => x^n

theorem geometric_coeff (x : S) (n : ℕ) : PowerSeries.coeff n (geometric x) = x^n :=
  PowerSeries.coeff_mk n _

theorem geometric_left (x : S) : (1-linear x)*geometric x=1 := by
  ext n
  cases n with
  | zero => simp [linear,geometric,sub_mul,PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simp [linear,geometric,sub_mul,mul_assoc,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul,pow_succ']

theorem geometric_right (x : S) : geometric x*(1-linear x)=1 := by
  ext n
  cases n with
  | zero => simp [linear,geometric,mul_sub,PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simp [linear,geometric,mul_sub,← mul_assoc,PowerSeries.coeff_mul_C,
      PowerSeries.coeff_succ_mul_X,pow_succ]

def denominatorUnit (x : S) : (PowerSeries S)ˣ where
  val := 1-linear x
  inv := geometric x
  val_inv := geometric_left x
  inv_val := geometric_right x

theorem denominatorUnit_val (x : S) : (denominatorUnit x : PowerSeries S)=1-linear x := rfl

theorem denominatorUnit_inv (x : S) : (↑((denominatorUnit x)⁻¹) : PowerSeries S)=geometric x := rfl

def seriesDerivative (d : NCDerivation S) : NCDerivation (PowerSeries S) where
  toAdd :=
    { toFun := fun f => PowerSeries.mk fun n => d.apply (PowerSeries.coeff n f)
      map_zero' := by ext n; simp [NCDerivation.apply]
      map_add' := by intro f h; ext n; simp [NCDerivation.map_add] }
  leibniz := by
    intro f h
    ext n
    change PowerSeries.coeff n (PowerSeries.mk fun k => d.apply (PowerSeries.coeff k (f*h))) =
      PowerSeries.coeff n ((PowerSeries.mk fun k => d.apply (PowerSeries.coeff k f))*h +
        f*(PowerSeries.mk fun k => d.apply (PowerSeries.coeff k h)))
    simp only [PowerSeries.coeff_mk,PowerSeries.coeff_mul,map_add,
      NCDerivation.apply,map_sum,d.leibniz,Finset.sum_add_distrib]

theorem seriesDerivative_coeff (d : NCDerivation S) (f : PowerSeries S) (n : ℕ) :
    PowerSeries.coeff n ((seriesDerivative d).apply f)=d.apply (PowerSeries.coeff n f) :=
  by change PowerSeries.coeff n (PowerSeries.mk fun k => d.apply (PowerSeries.coeff k f)) = _
     exact PowerSeries.coeff_mk n _

theorem seriesDerivative_linear (d : NCDerivation S) (x : S) :
    (seriesDerivative d).apply (linear x)=linear (d.apply x) := by
  ext n
  simp only [seriesDerivative_coeff,linear,PowerSeries.coeff_C_mul,PowerSeries.coeff_X,mul_ite,mul_one,mul_zero]
  split_ifs <;> simp [NCDerivation.apply]

theorem nc_derivative_inverse (d : NCDerivation S) (u : Sˣ) :
    d.apply (↑u⁻¹ : S)= -((↑u⁻¹ : S)*d.apply (u : S)*(↑u⁻¹ : S)) := by
  have h := d.map_mul (u : S) (↑u⁻¹ : S)
  rw [Units.mul_inv,d.map_one] at h
  have h2 : (u : S)*d.apply (↑u⁻¹ : S)= -(d.apply (u : S)*(↑u⁻¹ : S)) := by
    rw [eq_neg_iff_add_eq_zero,add_comm]
    exact h.symm
  calc
    _ = (↑u⁻¹ : S)*((u : S)*d.apply (↑u⁻¹ : S)) := by rw [← mul_assoc,Units.inv_mul,one_mul]
    _ = _ := by rw [h2,mul_neg,mul_assoc]

theorem nc_cayley_current (d : NCDerivation S) (x : S) (up um : Sˣ)
    (hp : (up : S)=1+x) (hm : (um : S)=1-x) :
    (↑((up*um⁻¹)⁻¹) : S)*d.apply (↑(up*um⁻¹) : S) =
      2*((↑up⁻¹ : S)*d.apply x*(↑um⁻¹ : S)) := by
  have hY : d.apply (up : S)=d.apply x := by rw [hp,d.map_add,d.map_one,zero_add]
  have hYm : d.apply (um : S)= -d.apply x := by
    rw [hm,sub_eq_add_neg,d.map_add,d.map_one]
    simp [NCDerivation.apply]
  have hinv : d.apply (↑um⁻¹ : S)=(↑um⁻¹ : S)*d.apply x*(↑um⁻¹ : S) := by
    rw [nc_derivative_inverse,hYm,mul_neg,neg_mul,neg_neg]
  have hc : Commute (um : S) (↑up⁻¹ : S) := by
    apply Commute.units_inv_right
    rw [hm,hp]
    unfold Commute SemiconjBy
    noncomm_ring
  have hsum : (um : S)+(up : S)=2 := by rw [hm,hp,sub_add_add_cancel,one_add_one_eq_two]
  rw [mul_inv_rev,inv_inv,Units.val_mul,Units.val_mul,d.map_mul,hY,hinv]
  have e1 : (um : S)*(↑up⁻¹ : S)*(d.apply x*(↑um⁻¹ : S)+(up : S)*((↑um⁻¹ : S)*d.apply x*(↑um⁻¹ : S))) =
      ((um : S)*(↑up⁻¹ : S))*(d.apply x*(↑um⁻¹ : S)) +
      ((um : S)*((↑up⁻¹ : S)*(up : S))*(↑um⁻¹ : S))*(d.apply x*(↑um⁻¹ : S)) := by noncomm_ring
  have e3 : (↑up⁻¹ : S)*((um : S)+(up : S))*(d.apply x*(↑um⁻¹ : S)) =
      (↑up⁻¹ : S)*(um : S)*(d.apply x*(↑um⁻¹ : S))+d.apply x*(↑um⁻¹ : S) := by
    rw [mul_add,add_mul,Units.inv_mul,one_mul]
  rw [e1,Units.inv_mul,mul_one,Units.mul_inv,one_mul,hc.eq,← e3,hsum,
    (Commute.ofNat_right (↑up⁻¹ : S) 2).eq]
  simp only [mul_assoc]

end OrderedSeries

section MatrixFields

variable {R c ι : Type*} [CommRing R] [Fintype c]

local instance : DecidableEq c := Classical.decEq c

abbrev FieldJet := Jet (R := R) (A := c×c) (ι := ι)

abbrev FieldMatrix := Matrix c c (FieldJet (R := R) (c := c) (ι := ι))

abbrev FieldSeries := PowerSeries (FieldMatrix (R := R) (c := c) (ι := ι))

def pionMatrix : FieldMatrix (R := R) (c := c) (ι := ι) := Matrix.of fun a b => phi (a,b)

def firstMatrix (mu : ι) : FieldMatrix (R := R) (c := c) (ι := ι) := Matrix.of fun a b => v (a,b) mu

def secondMatrix (mu nu : ι) : FieldMatrix (R := R) (c := c) (ι := ι) := Matrix.of fun a b => w (a,b) mu nu

def matrixDerivative (mu : ι) : NCDerivation (FieldMatrix (R := R) (c := c) (ι := ι)) where
  toAdd :=
    { toFun := fun m => Matrix.of fun a b => total mu (m a b)
      map_zero' := by ext a b; simp
      map_add' := by intro m n; ext a b; simp }
  leibniz := by
    intro m n
    apply Matrix.ext
    intro a b
    change total mu (∑ k, m a k*n k b) = (∑ k, total mu (m a k)*n k b)+(∑ k, m a k*total mu (n k b))
    simp only [map_sum,total_mul,Finset.sum_add_distrib]

theorem matrixDerivative_pion (mu : ι) :
    (matrixDerivative (R := R) (c := c) mu).apply pionMatrix=firstMatrix mu := by
  apply Matrix.ext
  intro a b
  exact total_phi (R := R) (a,b) mu

theorem matrixDerivative_first (mu nu : ι) :
    (matrixDerivative (R := R) (c := c) mu).apply (firstMatrix nu)=secondMatrix mu nu := by
  apply Matrix.ext
  intro a b
  exact total_v (R := R) (a,b) mu nu

theorem matrixDerivative_smul (mu : ι) (r : R) (m : FieldMatrix (R := R) (c := c) (ι := ι)) :
    (matrixDerivative mu).apply (r • m)=r • (matrixDerivative mu).apply m := by
  apply Matrix.ext
  intro a b
  dsimp only [matrixDerivative,NCDerivation.apply,AddMonoidHom.coe_mk,Matrix.of_apply]
  change total mu (r • m a b)=r • total mu (m a b)
  exact (total (R := R) (A := c×c) mu).map_smul r (m a b)

theorem linear_smul (r : R) (m : FieldMatrix (R := R) (c := c) (ι := ι)) :
    linear (r • m)=r • linear m := by
  ext n
  simp only [linear,PowerSeries.coeff_C_mul,PowerSeries.coeff_X,
    PowerSeries.coeff_smul,mul_ite,mul_one,mul_zero]
  split_ifs <;> simp

def cayleyUnit (ii : R) : (FieldSeries (R := R) (c := c) (ι := ι))ˣ :=
  denominatorUnit (-(ii • pionMatrix))*((denominatorUnit (ii • pionMatrix))⁻¹)

def cayleyU (ii : R) : FieldSeries (R := R) (c := c) (ι := ι) := (cayleyUnit ii).val

def actualCurrent (ii half : R) (mu : ι) : FieldSeries (R := R) (c := c) (ι := ι) :=
  (-half*ii) • (((cayleyUnit ii)⁻¹).val*
    (seriesDerivative (matrixDerivative mu)).apply (cayleyU ii))

def resolventCurrent (ii : R) (mu : ι) : FieldSeries (R := R) (c := c) (ι := ι) :=
  geometric (-(ii • pionMatrix))*linear (firstMatrix mu)*geometric (ii • pionMatrix)

theorem actual_cayley_current (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1) (mu : ι) :
    actualCurrent (c := c) ii half mu=resolventCurrent ii mu := by
  have hp : (denominatorUnit (-(ii • pionMatrix (R := R) (c := c) (ι := ι)))).val=
      1+linear (ii • pionMatrix) := by simp [denominatorUnit_val,linear]
  have hm := denominatorUnit_val (ii • (pionMatrix (R := R) (c := c) (ι := ι)))
  have hc := nc_cayley_current (seriesDerivative (matrixDerivative mu))
    (linear (ii • (pionMatrix (R := R) (c := c))))
    (denominatorUnit (-(ii • pionMatrix))) (denominatorUnit (ii • pionMatrix)) hp hm
  have hn : (-half*ii)*(2*ii)=1 := by
    calc
      _ = -(2*half)*(ii*ii) := by ring1
      _ = 1 := by rw [hhalf,hii]; ring1
  change (-half*ii) • (((denominatorUnit (-(ii • pionMatrix))*
    ((denominatorUnit (ii • pionMatrix))⁻¹))⁻¹).val*
    (seriesDerivative (matrixDerivative mu)).apply
      (denominatorUnit (-(ii • pionMatrix))*((denominatorUnit (ii • pionMatrix))⁻¹)).val) = _
  rw [hc,seriesDerivative_linear,matrixDerivative_smul,matrixDerivative_pion,linear_smul]
  change (-half*ii) • (2*(geometric (-(ii • pionMatrix))*(ii • linear (firstMatrix mu))*
    geometric (ii • pionMatrix)))=resolventCurrent ii mu
  rw [mul_smul_comm,smul_mul_assoc]
  change (-half*ii) • (2*(ii • resolventCurrent ii mu))=resolventCurrent ii mu
  calc
    _ = (-half*ii) • ((2 : R) • (ii • resolventCurrent ii mu)) := by
      have htwo : (algebraMap R (FieldSeries (R := R) (c := c) (ι := ι))) (2 : R)=2 := map_ofNat _ 2
      simp only [Algebra.smul_def,htwo]
    _ = ((-half*ii)*(2*ii)) • resolventCurrent ii mu := by simp only [smul_smul,mul_assoc]
    _ = _ := by rw [hn,one_smul]

def currentCoefficient (ii : R) (n : ℕ) (mu : ι) : FieldMatrix (R := R) (c := c) (ι := ι) :=
  ∑ kl ∈ Finset.antidiagonal n,
    ((-ii)^kl.1*ii^kl.2) • (pionMatrix^kl.1*firstMatrix mu*pionMatrix^kl.2)

theorem resolvent_coefficient_zero (ii : R) (mu : ι) :
    PowerSeries.coeff 0 (resolventCurrent (c := c) ii mu)=0 := by
  simp [resolventCurrent,linear,PowerSeries.coeff_zero_eq_constantCoeff]

theorem resolvent_coefficient_succ (ii : R) (n : ℕ) (mu : ι) :
    PowerSeries.coeff (n+1) (resolventCurrent (c := c) ii mu)=currentCoefficient ii n mu := by
  have hshift : resolventCurrent (c := c) ii mu =
      (geometric (-(ii • pionMatrix))*PowerSeries.C (firstMatrix mu)*geometric (ii • pionMatrix))*PowerSeries.X := by
    simp only [resolventCurrent,linear,mul_assoc,PowerSeries.X_mul]
  rw [hshift,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mul_C,geometric_coeff,← neg_smul,smul_pow,currentCoefficient]
  apply Finset.sum_congr rfl
  intro kl _
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

theorem actual_current_coefficient (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (mu : ι) : PowerSeries.coeff (n+1) (actualCurrent (c := c) ii half mu)=currentCoefficient ii n mu := by
  rw [actual_cayley_current ii half hii hhalf,resolvent_coefficient_succ]

def fullCurrentCoefficient (ii : R) : ℕ → ι → FieldMatrix (R := R) (c := c) (ι := ι)
  | 0, _ => 0
  | n+1, mu => currentCoefficient ii n mu

theorem actual_current_coefficient_all (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (mu : ι) :
    PowerSeries.coeff n (actualCurrent (c := c) ii half mu)=fullCurrentCoefficient ii n mu := by
  cases n with
  | zero => rw [actual_cayley_current ii half hii hhalf,resolvent_coefficient_zero]; rfl
  | succ n => exact actual_current_coefficient ii half hii hhalf n mu

def powerResponse (x dx : FieldMatrix (R := R) (c := c) (ι := ι)) : ℕ → FieldMatrix (R := R) (c := c) (ι := ι)
  | 0 => 0
  | n+1 => powerResponse x dx n*x+x^n*dx

theorem matrixDerivative_power (mu : ι) (n : ℕ) :
    (matrixDerivative (R := R) (c := c) mu).apply (pionMatrix^n)=powerResponse pionMatrix (firstMatrix mu) n := by
  induction n with
  | zero => simp [powerResponse,NCDerivation.map_one]
  | succ n ih => rw [pow_succ,NCDerivation.map_mul,ih,matrixDerivative_pion]; rfl

def derivativeCurrentCoefficient (ii : R) : ℕ → ι → ι → FieldMatrix (R := R) (c := c) (ι := ι)
  | 0, _, _ => 0
  | n+1, mu, nu => ∑ kl ∈ Finset.antidiagonal n,
      ((-ii)^kl.1*ii^kl.2) •
        ((powerResponse pionMatrix (firstMatrix mu) kl.1*firstMatrix nu +
          pionMatrix^kl.1*secondMatrix mu nu)*pionMatrix^kl.2 +
          pionMatrix^kl.1*firstMatrix nu*powerResponse pionMatrix (firstMatrix mu) kl.2)

theorem actual_derivative_current_coefficient (ii : R) (n : ℕ) (mu nu : ι) :
    (matrixDerivative mu).apply (fullCurrentCoefficient (c := c) ii n nu)=
      derivativeCurrentCoefficient ii n mu nu := by
  cases n with
  | zero => simp [fullCurrentCoefficient,derivativeCurrentCoefficient,NCDerivation.apply]
  | succ n =>
    change (matrixDerivative mu).toAdd (∑ kl ∈ Finset.antidiagonal n,
      ((-ii)^kl.1*ii^kl.2) • (pionMatrix^kl.1*firstMatrix nu*pionMatrix^kl.2)) = _
    rw [map_sum]
    change (∑ kl ∈ Finset.antidiagonal n, (matrixDerivative mu).apply
      (((-ii)^kl.1*ii^kl.2) • (pionMatrix^kl.1*firstMatrix nu*pionMatrix^kl.2))) = _
    simp only [matrixDerivative_smul,NCDerivation.map_mul,matrixDerivative_power,matrixDerivative_first]
    rfl

def actualCovariantCurrent (ii half : R) (mu nu : ι) : FieldSeries (R := R) (c := c) (ι := ι) :=
  (seriesDerivative (matrixDerivative mu)).apply (actualCurrent ii half nu) +
    ii • (actualCurrent ii half mu*actualCurrent ii half nu - actualCurrent ii half nu*actualCurrent ii half mu)

def covariantCurrentCoefficient (ii : R) (n : ℕ) (mu nu : ι) : FieldMatrix (R := R) (c := c) (ι := ι) :=
  derivativeCurrentCoefficient ii n mu nu + ii • (∑ kl ∈ Finset.antidiagonal n,
    (fullCurrentCoefficient ii kl.1 mu*fullCurrentCoefficient ii kl.2 nu -
      fullCurrentCoefficient ii kl.1 nu*fullCurrentCoefficient ii kl.2 mu))

theorem actual_secondjet_coefficient (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (mu nu : ι) :
    PowerSeries.coeff n (actualCovariantCurrent (c := c) ii half mu nu)=covariantCurrentCoefficient ii n mu nu := by
  simp only [actualCovariantCurrent,map_add,seriesDerivative_coeff,PowerSeries.coeff_smul,
    map_sub,PowerSeries.coeff_mul,actual_current_coefficient_all ii half hii hhalf,
    actual_derivative_current_coefficient,covariantCurrentCoefficient,Finset.sum_sub_distrib]

end MatrixFields

section LiteralDensities

variable {R c ι : Type*} [CommRing R] [Fintype c] [Fintype ι]

local instance : DecidableEq c := Classical.decEq c

def traceSeries (f : FieldSeries (R := R) (c := c) (ι := ι)) : PowerSeries (FieldJet (R := R) (c := c) (ι := ι)) :=
  PowerSeries.mk fun n => Matrix.trace (PowerSeries.coeff n f)

omit [Fintype ι] in
theorem traceSeries_coeff (f : FieldSeries (R := R) (c := c) (ι := ι)) (n : ℕ) :
    PowerSeries.coeff n (traceSeries f)=Matrix.trace (PowerSeries.coeff n f) := PowerSeries.coeff_mk n _

def literalKinetic (ii half : R) (g : ι → ι → R) : PowerSeries (FieldJet (R := R) (c := c) (ι := ι)) :=
  half • (∑ mu, ∑ nu, g mu nu • traceSeries (actualCurrent ii half mu*actualCurrent ii half nu))

def contractedSixSlots (g : ι → ι → R)
    (f : ι → ι → ι → ι → ι → ι → FieldSeries (R := R) (c := c) (ι := ι)) :
    PowerSeries (FieldJet (R := R) (c := c) (ι := ι)) :=
  ∑ mu, ∑ alpha, ∑ nu, ∑ beta, ∑ rho, ∑ gamma,
    (g mu alpha*g nu beta*g rho gamma) • traceSeries (f mu alpha nu beta rho gamma)

def literalC1 (ii half : R) (g : ι → ι → R) : PowerSeries (FieldJet (R := R) (c := c) (ι := ι)) :=
  contractedSixSlots g fun mu alpha nu beta rho gamma =>
    actualCovariantCurrent ii half mu nu*actualCovariantCurrent ii half alpha beta*
      actualCurrent ii half rho*actualCurrent ii half gamma

def literalC2 (ii half : R) (g : ι → ι → R) : PowerSeries (FieldJet (R := R) (c := c) (ι := ι)) :=
  contractedSixSlots g fun mu alpha nu beta rho gamma =>
    actualCovariantCurrent ii half mu nu*actualCovariantCurrent ii half alpha rho*
      actualCurrent ii half beta*actualCurrent ii half gamma

def literalT2 (ii half : R) (g : ι → ι → R) : PowerSeries (FieldJet (R := R) (c := c) (ι := ι)) :=
  contractedSixSlots g fun mu alpha nu beta rho gamma =>
    actualCurrent ii half mu*actualCurrent ii half alpha*actualCurrent ii half nu*
      actualCurrent ii half rho*actualCurrent ii half beta*actualCurrent ii half gamma

def literalT3 (ii half : R) (g : ι → ι → R) : PowerSeries (FieldJet (R := R) (c := c) (ι := ι)) :=
  contractedSixSlots g fun mu alpha nu beta rho gamma =>
    actualCurrent ii half mu*actualCurrent ii half alpha*actualCurrent ii half nu*
      actualCurrent ii half rho*actualCurrent ii half gamma*actualCurrent ii half beta

def literalT4 (ii half : R) (g : ι → ι → R) : PowerSeries (FieldJet (R := R) (c := c) (ι := ι)) :=
  contractedSixSlots g fun mu alpha nu beta rho gamma =>
    actualCurrent ii half mu*actualCurrent ii half nu*actualCurrent ii half alpha*
      actualCurrent ii half rho*actualCurrent ii half beta*actualCurrent ii half gamma

def literalT5 (ii half : R) (g : ι → ι → R) : PowerSeries (FieldJet (R := R) (c := c) (ι := ι)) :=
  contractedSixSlots g fun mu alpha nu beta rho gamma =>
    actualCurrent ii half mu*actualCurrent ii half nu*actualCurrent ii half rho*
      actualCurrent ii half alpha*actualCurrent ii half beta*actualCurrent ii half gamma

def literalL6 (ii half third : R) (g : ι → ι → R) : PowerSeries (FieldJet (R := R) (c := c) (ι := ι)) :=
  -(4*third) • (literalC1 ii half g-literalC2 ii half g) - 4 • literalT2 ii half g +
    (8*third) • literalT3 ii half g + (8*third) • literalT4 ii half g - (4*third) • literalT5 ii half g

end LiteralDensities

section ConcreteCurrentExpressions

variable {R A ι : Type*} [CommRing R] [Fintype ι]

def zeroExpression (a : A) : (n : ℕ) → ContractionExpr R A n
  | 0 => .constant 0
  | n+1 => .vector a (zeroExpression a n)

theorem zeroExpression_eval (g : ι → ι → R) (a : A) (n : ℕ) (x : Fin n → ι) :
    evalTensor g (zeroExpression a n) x=0 := by
  induction n with
  | zero => simp [zeroExpression,evalTensor]
  | succ n ih => simp [zeroExpression,evalTensor,ih]

def scaleExpression (r : R) : {n : ℕ} → ContractionExpr R A n → ContractionExpr R A n
  | _, .constant s => .constant (r*s)
  | _, .field a e => .field a (scaleExpression r e)
  | _, .vector a e => .vector a (scaleExpression r e)
  | _, .second a e => .second a (scaleExpression r e)
  | _, .permute p e => .permute p (scaleExpression r e)
  | _, .contract e => .contract (scaleExpression r e)
  | _, .add e f => .add (scaleExpression r e) (scaleExpression r f)

theorem scaleExpression_eval (g : ι → ι → R) (r : R) {n : ℕ}
    (e : ContractionExpr R A n) (x : Fin n → ι) :
    evalTensor g (scaleExpression r e) x=MvPolynomial.C r*evalTensor g e x := by
  induction e with
  | constant s => simp [scaleExpression,evalTensor]
  | field a e ih => simp only [scaleExpression,evalTensor,ih]; ring1
  | vector a e ih => simp only [scaleExpression,evalTensor,ih]; ring1
  | second a e ih => simp only [scaleExpression,evalTensor,ih]; ring1
  | permute p e ih => exact ih _
  | contract e ih =>
    simp only [scaleExpression,evalTensor,contractTensor,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring1
  | add e f ihe ihf => simp only [scaleExpression,evalTensor,ihe,ihf,mul_add]

def sumExpressionList (a : A) {n : ℕ} : List (ContractionExpr R A n) → ContractionExpr R A n
  | [] => zeroExpression a n
  | e::es => .add e (sumExpressionList a es)

end ConcreteCurrentExpressions

end

end YMEYM.CayleyContractedDensity20261014

