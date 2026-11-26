import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import YMEYM.CayleyDensityContractions20261014
import YMEYM.CayleyContractedDensity20261014
import YMEYM.QTDSLocalAlgebra119
import YMEYM.TwoClosedInvariantHilbert20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyEvenDensity20261014.lean`.
Original SHA-256 `c25885bda1c3ab458c9540f22eb5a733a7d61b1cce847b79702fbd129e3ae897`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators

namespace YMEYM.CayleyEvenDensity20261014

open YMEYM.QTDSLocalAlgebra119
open YMEYM.CayleyContractedDensity20261014

noncomputable section

section Sign

variable {S : Type*} [Ring S]

def signSeries : PowerSeries S →+* PowerSeries S where
  toFun f := PowerSeries.mk fun n => (-1 : ℤ)^n • PowerSeries.coeff n f
  map_zero' := by ext n; simp
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with h
    · subst n; simp
    · simp
  map_add' f g := by ext n; simp [smul_add]
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro kl hk
    have hn : kl.1+kl.2=n := Finset.mem_antidiagonal.mp hk
    rw [← hn, pow_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

@[simp] theorem signSeries_coeff (f : PowerSeries S) (n : ℕ) :
    PowerSeries.coeff n (signSeries f)=(-1 : ℤ)^n • PowerSeries.coeff n f :=
  by change PowerSeries.coeff n (PowerSeries.mk (fun k : ℕ => (-1 : ℤ)^k • PowerSeries.coeff k f) : PowerSeries S) = _
     exact PowerSeries.coeff_mk n _

theorem signSeries_smul {R : Type*} [CommRing R] [Algebra R S]
    (r : R) (f : PowerSeries S) : signSeries (r • f)=r • signSeries f := by
  ext n
  simp only [signSeries_coeff,PowerSeries.coeff_smul]
  exact smul_comm _ _ _

theorem signSeries_linear (x : S) : signSeries (linear x)=linear (-x) := by
  ext n
  simp only [signSeries_coeff,linear,PowerSeries.coeff_C_mul,PowerSeries.coeff_X,
    mul_ite,mul_one,mul_zero]
  split_ifs with h
  · subst n; simp
  · simp

theorem signSeries_denominatorUnit (x : S) :
    Units.map signSeries.toMonoidHom (denominatorUnit x)=denominatorUnit (-x) := by
  apply Units.ext
  change signSeries (1-linear x)=1-linear (-x)
  rw [map_sub,map_one,signSeries_linear]

theorem signSeries_derivative (d : NCDerivation S) (f : PowerSeries S) :
    signSeries ((seriesDerivative d).apply f)=(seriesDerivative d).apply (signSeries f) := by
  ext n
  rw [signSeries_coeff,seriesDerivative_coeff,seriesDerivative_coeff,signSeries_coeff]
  exact (d.toAdd.map_zsmul _ _).symm

def conjugate (u : Sˣ) : S →+* S where
  toFun x := (u : S)*x*(↑u⁻¹ : S)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [mul_add,add_mul]
  map_mul' x y := by
    simp only [mul_assoc]
    rw [← mul_assoc (↑u⁻¹ : S) (u : S),Units.inv_mul,one_mul]

@[simp] theorem conjugate_apply (u : Sˣ) (x : S) :
    conjugate u x=(u : S)*x*(↑u⁻¹ : S) := rfl

theorem conjugate_smul {R : Type*} [CommRing R] [Algebra R S]
    (u : Sˣ) (r : R) (f : S) : conjugate u (r • f)=r • conjugate u f := by
  simp only [conjugate_apply,mul_smul_comm,smul_mul_assoc]

theorem derivative_conjugate {R : Type*} [CommRing R] [Algebra R S]
    (d : NCDerivation S) (u : Sˣ) (r : R) (j f : S)
    (hd : d.apply (u : S)=r • ((u : S)*j)) :
    d.apply (conjugate u f)=conjugate u (d.apply f)+r • conjugate u (j*f-f*j) := by
  rw [conjugate_apply,d.map_mul,d.map_mul,nc_derivative_inverse,hd]
  simp only [smul_mul_assoc,mul_smul_comm,mul_assoc]
  rw [← mul_assoc (↑u⁻¹ : S) (u : S),Units.inv_mul,one_mul]
  simp only [conjugate_apply,mul_sub,sub_mul,smul_sub,
    mul_neg,mul_assoc,add_mul,smul_mul_assoc,mul_smul_comm]
  abel

theorem covariant_sign {R : Type*} [CommRing R] [Algebra R S]
    (d : NCDerivation S) (u : (PowerSeries S)ˣ) (ii : R) (jmu jnu : PowerSeries S)
    (hd : (seriesDerivative d).apply (u : PowerSeries S)=(2*ii) • ((u : PowerSeries S)*jmu))
    (hmu : signSeries jmu= -conjugate u jmu) (hnu : signSeries jnu= -conjugate u jnu) :
    signSeries ((seriesDerivative d).apply jnu+ii • (jmu*jnu-jnu*jmu))=
      -conjugate u ((seriesDerivative d).apply jnu+ii • (jmu*jnu-jnu*jmu)) := by
  rw [map_add,signSeries_derivative,hnu,signSeries_smul,map_sub,map_mul,map_mul,hmu,hnu]
  have hn : (seriesDerivative d).apply (-conjugate u jnu)=
      -((seriesDerivative d).apply (conjugate u jnu)) := (seriesDerivative d).toAdd.map_neg _
  rw [hn,derivative_conjugate (seriesDerivative d) u (2*ii) jmu jnu hd]
  simp only [neg_mul_neg,← map_mul,← map_sub]
  rw [map_add,conjugate_smul]
  module

end Sign

section Actual

variable {R c ι : Type*} [CommRing R] [Fintype c]

local instance : DecidableEq c := Classical.decEq c

theorem signSeries_cayleyUnit (ii : R) :
    Units.map signSeries.toMonoidHom (cayleyUnit (c := c) (ι := ι) ii)=
      (cayleyUnit ii)⁻¹ := by
  simp only [cayleyUnit,map_mul,map_inv,signSeries_denominatorUnit,
    neg_neg,mul_inv_rev,inv_inv]

theorem signSeries_cayleyU (ii : R) :
    signSeries (cayleyU (c := c) (ι := ι) ii)=((cayleyUnit ii)⁻¹).val := by
  exact congrArg Units.val (signSeries_cayleyUnit (c := c) (ι := ι) ii)

theorem signSeries_cayley_inverse (ii : R) :
    signSeries (((cayleyUnit (c := c) (ι := ι) ii)⁻¹).val)=cayleyU ii := by
  have h := congrArg (fun u => (u⁻¹).val) (signSeries_cayleyUnit (c := c) (ι := ι) ii)
  rw [Units.coe_map_inv,inv_inv] at h
  exact h

theorem actual_current_sign (ii half : R) (mu : ι) :
    signSeries (actualCurrent (c := c) ii half mu)=
      -conjugate (cayleyUnit ii) (actualCurrent ii half mu) := by
  rw [actualCurrent,signSeries_smul,map_mul,signSeries_cayley_inverse,
    signSeries_derivative,signSeries_cayleyU,nc_derivative_inverse]
  simp only [conjugate_apply,cayleyU,mul_neg,neg_mul,
    smul_neg,smul_mul_assoc,mul_smul_comm,mul_assoc]

theorem actual_dU (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1) (mu : ι) :
    (seriesDerivative (matrixDerivative mu)).apply (cayleyU (c := c) ii)=
      (2*ii) • (cayleyU ii*actualCurrent ii half mu) := by
  have hn : (2*ii)*(-half*ii)=1 := by
    calc
      _ = -(2*half)*(ii*ii) := by ring1
      _ = 1 := by rw [hhalf,hii]; ring1
  rw [actualCurrent,mul_smul_comm,smul_smul,hn,one_smul]
  simp only [cayleyU,← mul_assoc,Units.mul_inv,one_mul]

theorem actual_covariant_current_sign (ii half : R) (hii : ii*ii= -1)
    (hhalf : 2*half=1) (mu nu : ι) :
    signSeries (actualCovariantCurrent (c := c) ii half mu nu)=
      -conjugate (cayleyUnit ii) (actualCovariantCurrent ii half mu nu) := by
  exact covariant_sign (matrixDerivative mu) (cayleyUnit ii) ii
    (actualCurrent ii half mu) (actualCurrent ii half nu)
    (actual_dU ii half hii hhalf mu) (actual_current_sign ii half mu) (actual_current_sign ii half nu)

theorem traceSeries_mul_comm (f h : FieldSeries (R := R) (c := c) (ι := ι)) :
    traceSeries (f*h)=traceSeries (h*f) := by
  apply PowerSeries.ext
  intro n
  simp only [traceSeries_coeff,PowerSeries.coeff_mul,Matrix.trace_sum]
  calc
    _ = ∑ kl ∈ Finset.antidiagonal n,
      Matrix.trace (PowerSeries.coeff kl.2 h*PowerSeries.coeff kl.1 f) := by
        apply Finset.sum_congr rfl
        intro kl _
        exact Matrix.trace_mul_comm _ _
    _ = _ := by
      simpa only [Prod.swap] using (Finset.Nat.sum_antidiagonal_swap (n := n)
        (f := fun kl : ℕ×ℕ => Matrix.trace (PowerSeries.coeff kl.1 h*PowerSeries.coeff kl.2 f)))

theorem traceSeries_conjugate (u : (FieldSeries (R := R) (c := c) (ι := ι))ˣ)
    (f : FieldSeries (R := R) (c := c) (ι := ι)) :
    traceSeries (conjugate u f)=traceSeries f := by
  rw [conjugate_apply,traceSeries_mul_comm,← mul_assoc,Units.inv_mul,one_mul]

theorem signSeries_traceSeries (f : FieldSeries (R := R) (c := c) (ι := ι)) :
    signSeries (traceSeries f)=traceSeries (signSeries f) := by
  ext n
  simp only [signSeries_coeff,traceSeries_coeff,Matrix.trace_smul]

theorem signSeries_two_trace (u : (FieldSeries (R := R) (c := c) (ι := ι))ˣ)
    (a b : FieldSeries (R := R) (c := c) (ι := ι))
    (ha : signSeries a= -conjugate u a) (hb : signSeries b= -conjugate u b) :
    signSeries (traceSeries (a*b))=traceSeries (a*b) := by
  rw [signSeries_traceSeries,map_mul,ha,hb,neg_mul_neg,← map_mul,traceSeries_conjugate]

theorem signSeries_four_trace (u : (FieldSeries (R := R) (c := c) (ι := ι))ˣ)
    (a b d e : FieldSeries (R := R) (c := c) (ι := ι))
    (ha : signSeries a= -conjugate u a) (hb : signSeries b= -conjugate u b)
    (hd : signSeries d= -conjugate u d) (he : signSeries e= -conjugate u e) :
    signSeries (traceSeries (a*b*d*e))=traceSeries (a*b*d*e) := by
  rw [signSeries_traceSeries]
  simp only [map_mul,ha,hb,hd,he,neg_mul,mul_neg,neg_neg]
  simp only [← map_mul,traceSeries_conjugate]

theorem signSeries_six_trace (u : (FieldSeries (R := R) (c := c) (ι := ι))ˣ)
    (a b d e f h : FieldSeries (R := R) (c := c) (ι := ι))
    (ha : signSeries a= -conjugate u a) (hb : signSeries b= -conjugate u b)
    (hd : signSeries d= -conjugate u d) (he : signSeries e= -conjugate u e)
    (hf : signSeries f= -conjugate u f) (hh : signSeries h= -conjugate u h) :
    signSeries (traceSeries (a*b*d*e*f*h))=traceSeries (a*b*d*e*f*h) := by
  rw [signSeries_traceSeries]
  simp only [map_mul,ha,hb,hd,he,hf,hh,neg_mul,mul_neg,neg_neg]
  simp only [← map_mul,traceSeries_conjugate]

end Actual

section Densities

variable {R c ι : Type*} [CommRing R] [Fintype c] [Fintype ι]

local instance : DecidableEq c := Classical.decEq c

theorem literalKinetic_even (ii half : R) (g : ι → ι → R) :
    signSeries (literalKinetic (c := c) ii half g)=literalKinetic ii half g := by
  simp only [literalKinetic,signSeries_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro mu _
  apply Finset.sum_congr rfl
  intro nu _
  congr 1
  exact signSeries_two_trace (cayleyUnit ii) _ _
    (actual_current_sign ii half mu) (actual_current_sign ii half nu)

theorem contractedSixSlots_even (g : ι → ι → R)
    (f : ι → ι → ι → ι → ι → ι → FieldSeries (R := R) (c := c) (ι := ι))
    (hf : ∀ mu al nu be rho ga, signSeries (traceSeries (f mu al nu be rho ga))=
      traceSeries (f mu al nu be rho ga)) :
    signSeries (contractedSixSlots g f)=contractedSixSlots g f := by
  simp only [contractedSixSlots,map_sum,signSeries_smul]
  apply Finset.sum_congr rfl
  intro mu _
  apply Finset.sum_congr rfl
  intro al _
  apply Finset.sum_congr rfl
  intro nu _
  apply Finset.sum_congr rfl
  intro be _
  apply Finset.sum_congr rfl
  intro rho _
  apply Finset.sum_congr rfl
  intro ga _
  rw [hf]

theorem literalC1_even (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (g : ι → ι → R) : signSeries (literalC1 (c := c) ii half g)=literalC1 ii half g := by
  apply contractedSixSlots_even
  intro mu al nu be rho ga
  exact signSeries_four_trace (cayleyUnit ii) _ _ _ _
    (actual_covariant_current_sign ii half hii hhalf mu nu)
    (actual_covariant_current_sign ii half hii hhalf al be)
    (actual_current_sign ii half rho) (actual_current_sign ii half ga)

theorem literalC2_even (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (g : ι → ι → R) : signSeries (literalC2 (c := c) ii half g)=literalC2 ii half g := by
  apply contractedSixSlots_even
  intro mu al nu be rho ga
  exact signSeries_four_trace (cayleyUnit ii) _ _ _ _
    (actual_covariant_current_sign ii half hii hhalf mu nu)
    (actual_covariant_current_sign ii half hii hhalf al rho)
    (actual_current_sign ii half be) (actual_current_sign ii half ga)

theorem literalT2_even (ii half : R) (g : ι → ι → R) :
    signSeries (literalT2 (c := c) ii half g)=literalT2 ii half g := by
  apply contractedSixSlots_even
  intro mu al nu be rho ga
  apply signSeries_six_trace (cayleyUnit ii) <;> exact actual_current_sign ii half _

theorem literalT3_even (ii half : R) (g : ι → ι → R) :
    signSeries (literalT3 (c := c) ii half g)=literalT3 ii half g := by
  apply contractedSixSlots_even
  intro mu al nu be rho ga
  apply signSeries_six_trace (cayleyUnit ii) <;> exact actual_current_sign ii half _

theorem literalT4_even (ii half : R) (g : ι → ι → R) :
    signSeries (literalT4 (c := c) ii half g)=literalT4 ii half g := by
  apply contractedSixSlots_even
  intro mu al nu be rho ga
  apply signSeries_six_trace (cayleyUnit ii) <;> exact actual_current_sign ii half _

theorem literalT5_even (ii half : R) (g : ι → ι → R) :
    signSeries (literalT5 (c := c) ii half g)=literalT5 ii half g := by
  apply contractedSixSlots_even
  intro mu al nu be rho ga
  apply signSeries_six_trace (cayleyUnit ii) <;> exact actual_current_sign ii half _

theorem literalL6_even (ii half third : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (g : ι → ι → R) : signSeries (literalL6 (c := c) ii half third g)=literalL6 ii half third g := by
  simp only [literalL6,map_sub,map_add,signSeries_smul,map_nsmul,
    literalC1_even ii half hii hhalf,literalC2_even ii half hii hhalf,
    literalT2_even,literalT3_even,literalT4_even,literalT5_even]

omit [Fintype c] [Fintype ι] in
theorem even_series_odd_coeff_zero (half : R) (hhalf : 2*half=1)
    (f : PowerSeries (FieldJet (R := R) (c := c) (ι := ι)))
    (heven : signSeries f=f) (n : ℕ) (hn : Odd n) : PowerSeries.coeff n f=0 := by
  have he := congrArg (PowerSeries.coeff n) heven
  rw [signSeries_coeff,hn.neg_one_pow,neg_one_zsmul] at he
  have hz : PowerSeries.coeff n f+PowerSeries.coeff n f=0 := by
    calc
      _ = -PowerSeries.coeff n f+PowerSeries.coeff n f := congrArg (fun z => z+PowerSeries.coeff n f) he.symm
      _ = 0 := neg_add_cancel _
  calc
    _ = (2*half) • PowerSeries.coeff n f := by rw [hhalf,one_smul]
    _ = half • (PowerSeries.coeff n f+PowerSeries.coeff n f) := by
      rw [mul_comm,← smul_smul,two_smul]
    _ = 0 := by rw [hz,smul_zero]

theorem actual_kinetic_odd_coeff_zero (ii half : R) (hhalf : 2*half=1)
    (g : ι → ι → R) (n : ℕ) (hn : Odd n) :
    PowerSeries.coeff n (literalKinetic (c := c) ii half g)=0 :=
  even_series_odd_coeff_zero half hhalf _ (literalKinetic_even ii half g) n hn

theorem actual_l6_odd_coeff_zero (ii half third : R) (hii : ii*ii= -1)
    (hhalf : 2*half=1) (g : ι → ι → R) (n : ℕ) (hn : Odd n) :
    PowerSeries.coeff n (literalL6 (c := c) ii half third g)=0 :=
  even_series_odd_coeff_zero half hhalf _ (literalL6_even ii half third hii hhalf g) n hn

theorem actual_kinetic_embedded_generator_odd_zero (ii half : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (g : ι → ι → R) (n : ℕ) (hn : Odd n) :
    YMEYM.TwoClosedSecondJetNoether20261014.embed
      (YMEYM.TwoClosedInvariantHilbert20261014.generatedLagrangian g
        (YMEYM.CayleyDensityContractions20261014.kineticExpression (c := c) ii half n))=0 := by
  rw [YMEYM.CayleyDensityContractions20261014.actual_kinetic_density_evaluation g ii half hii hhalf]
  exact actual_kinetic_odd_coeff_zero ii half hhalf g n hn

theorem actual_l6_embedded_generator_odd_zero (ii half third : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (g : ι → ι → R) (n : ℕ) (hn : Odd n) :
    YMEYM.TwoClosedSecondJetNoether20261014.embed
      (YMEYM.TwoClosedInvariantHilbert20261014.generatedLagrangian g
        (YMEYM.CayleyDensityContractions20261014.l6Expression (c := c) ii third n))=0 := by
  rw [YMEYM.CayleyDensityContractions20261014.actual_l6_density_evaluation g ii half third hii hhalf]
  exact actual_l6_odd_coeff_zero ii half third hii hhalf g n hn

end Densities

end

end YMEYM.CayleyEvenDensity20261014

