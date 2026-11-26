import YMEYM.CayleySoftRegular
import Mathlib.Tactic

/-!
# First jets without taking a constant coefficient of a Laurent pole

Local repaired continuation; fresh verification is recorded in verification.json.
Mathlib revision: db584cd6d46c92f209a44c0f1c829460d327499d.

A `Jet` includes an actual power-series representative. In particular, an
arbitrary Laurent series does not get a jet by definition. This file contains
only algebra; the connection to the actual recursion is in CayleyJetRecursion.
-/

namespace YMEYM.CayleyTwoJet
set_option autoImplicit false

noncomputable section
open ChiralSoftRegular

variable {K : Type*} [Field K]

/-- The coefficient-field embedding, not an evaluation of a rational function. -/
def constant : K →+* LaurentSeries K :=
  (inclusion (K := K)).comp PowerSeries.C

/-- A genuine regular representative and its two coefficients. -/
def Jet (x : LaurentSeries K) (a b : K) : Prop :=
  ∃ A : PowerSeries K, inclusion A = x ∧
    PowerSeries.constantCoeff A = a ∧ PowerSeries.coeff 1 A = b

theorem jet_series (A : PowerSeries K) :
    Jet (inclusion A) (PowerSeries.constantCoeff A) (PowerSeries.coeff 1 A) :=
  ⟨A, rfl, rfl, rfl⟩

theorem jet_constant (a : K) : Jet (constant a) a 0 := by
  refine ⟨PowerSeries.C a, rfl, ?_, ?_⟩ <;> simp

theorem jet_zero : Jet (0 : LaurentSeries K) (0 : K) 0 := by
  simpa using jet_constant (0 : K)

theorem jet_one : Jet (1 : LaurentSeries K) (1 : K) 0 := by
  simpa using jet_constant (1 : K)

theorem Jet.add {x y : LaurentSeries K} {a b c d : K}
    (hx : Jet x a b) (hy : Jet y c d) : Jet (x+y) (a+c) (b+d) := by
  obtain ⟨A,hA,hA0,hA1⟩ := hx
  obtain ⟨B,hB,hB0,hB1⟩ := hy
  exact ⟨A+B, by simp [hA,hB], by simp [hA0,hB0], by simp [hA1,hB1]⟩

theorem Jet.neg {x : LaurentSeries K} {a b : K}
    (hx : Jet x a b) : Jet (-x) (-a) (-b) := by
  obtain ⟨A,hA,hA0,hA1⟩ := hx
  exact ⟨-A, by simp [hA], by simp [hA0], by simp [hA1]⟩

theorem Jet.sub {x y : LaurentSeries K} {a b c d : K}
    (hx : Jet x a b) (hy : Jet y c d) : Jet (x-y) (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Jet.mul {x y : LaurentSeries K} {a b c d : K}
    (hx : Jet x a b) (hy : Jet y c d) : Jet (x*y) (a*c) (b*c+d*a) := by
  obtain ⟨A,hA,hA0,hA1⟩ := hx
  obtain ⟨B,hB,hB0,hB1⟩ := hy
  refine ⟨A*B, by simp [hA,hB], by simp [hA0,hB0], ?_⟩
  rw [PowerSeries.coeff_one_mul, hA1, hB0, hB1, hA0]

theorem Jet.inv {x : LaurentSeries K} {a b : K}
    (hx : Jet x a b) (ha : a ≠ 0) : Jet x⁻¹ a⁻¹ (-(b * a⁻¹ * a⁻¹)) := by
  obtain ⟨A,hA,hA0,hA1⟩ := hx
  have hAne : PowerSeries.constantCoeff A ≠ 0 := hA0 ▸ ha
  have hmul : A*A⁻¹ = 1 := PowerSeries.mul_inv_cancel A hAne
  have hinv : inclusion (A⁻¹) = x⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← hA, ← map_mul, hmul, map_one]
  have hc : PowerSeries.constantCoeff (A⁻¹) = a⁻¹ := by
    rw [PowerSeries.constantCoeff_inv, hA0]
  have h1 := congrArg (PowerSeries.coeff 1) hmul
  rw [PowerSeries.coeff_one_mul, hA1, hc, hA0] at h1
  have h1' : b * a⁻¹ + PowerSeries.coeff 1 (A⁻¹) * a = 0 := by
    simpa using h1
  refine ⟨A⁻¹,hinv,hc,?_⟩
  calc
    PowerSeries.coeff 1 (A⁻¹) = (PowerSeries.coeff 1 (A⁻¹) * a) * a⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
    _ = (-(b*a⁻¹))*a⁻¹ := by
      rw [eq_neg_of_add_eq_zero_right h1']
    _ = -(b*a⁻¹*a⁻¹) := by ring

theorem Jet.unique {x : LaurentSeries K} {a b c d : K}
    (hx : Jet x a b) (hy : Jet x c d) : a=c ∧ b=d := by
  obtain ⟨A,hA,hA0,hA1⟩ := hx
  obtain ⟨B,hB,hB0,hB1⟩ := hy
  have hAB : A=B := HahnSeries.ofPowerSeries_injective (hA.trans hB.symm)
  subst B
  exact ⟨hA0.symm.trans hB0, hA1.symm.trans hB1⟩

theorem Jet.order_two {x : LaurentSeries K} (hx : Jet x (0:K) 0) :
    ∃ E : PowerSeries K, x = inclusion (PowerSeries.X^2 * E) := by
  obtain ⟨A,hA,hA0,hA1⟩ := hx
  have hdiv : (PowerSeries.X : PowerSeries K)^2 ∣ A := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro m hm
    have hm' : m=0 ∨ m=1 := by omega
    rcases hm' with rfl | rfl
    · simpa using hA0
    · exact hA1
  obtain ⟨E,hE⟩ := hdiv
  exact ⟨E, by rw [← hA,hE]⟩

/-- Constant zeroth coefficient, affine first coefficient in a parameter. -/
def RegularJet (f : K → LaurentSeries K) (a : K) : Prop :=
  ∃ b c : K, ∀ z : K, Jet (f z) a (b+z*c)

theorem regularJet_constant (a : K) : RegularJet (fun _ : K => constant a) a := by
  refine ⟨0,0,?_⟩
  intro z
  simpa using jet_constant a

theorem regularJet_series (A : PowerSeries K) :
    RegularJet (fun _ : K => inclusion A) (PowerSeries.constantCoeff A) := by
  refine ⟨PowerSeries.coeff 1 A,0,?_⟩
  intro z
  simpa using jet_series A

theorem regularJet_soft (q : K) :
    RegularJet (fun z : K => inclusion (PowerSeries.X*PowerSeries.C (z*q))) 0 := by
  refine ⟨0,q,?_⟩
  intro z
  refine ⟨PowerSeries.X*PowerSeries.C (z*q),rfl,?_,?_⟩ <;> simp

theorem regularJet_zero : RegularJet (fun _ : K => (0 : LaurentSeries K)) 0 := by
  simpa using regularJet_constant (0:K)

theorem regularJet_one : RegularJet (fun _ : K => (1 : LaurentSeries K)) 1 := by
  simpa using regularJet_constant (1:K)

theorem RegularJet.add {f g : K → LaurentSeries K} {a d : K}
    (hf : RegularJet f a) (hg : RegularJet g d) :
    RegularJet (fun z => f z+g z) (a+d) := by
  obtain ⟨b,c,hf⟩ := hf
  obtain ⟨e,t,hg⟩ := hg
  refine ⟨b+e,c+t,?_⟩
  intro z
  convert (hf z).add (hg z) using 1 <;> ring

theorem RegularJet.neg {f : K → LaurentSeries K} {a : K}
    (hf : RegularJet f a) : RegularJet (fun z => -f z) (-a) := by
  obtain ⟨b,c,hf⟩ := hf
  refine ⟨-b,-c,?_⟩
  intro z
  convert (hf z).neg using 1 <;> ring

theorem RegularJet.mul {f g : K → LaurentSeries K} {a d : K}
    (hf : RegularJet f a) (hg : RegularJet g d) :
    RegularJet (fun z => f z*g z) (a*d) := by
  obtain ⟨b,c,hf⟩ := hf
  obtain ⟨e,t,hg⟩ := hg
  refine ⟨b*d+e*a,c*d+t*a,?_⟩
  intro z
  convert (hf z).mul (hg z) using 1 <;> ring

theorem RegularJet.inv {f : K → LaurentSeries K} {a : K}
    (hf : RegularJet f a) (ha : a≠0) : RegularJet (fun z => (f z)⁻¹) a⁻¹ := by
  obtain ⟨b,c,hf⟩ := hf
  refine ⟨-(b*a⁻¹*a⁻¹),-(c*a⁻¹*a⁻¹),?_⟩
  intro z
  convert (hf z).inv ha using 1 <;> ring

theorem regularJet_sum {α : Type*} (w : List α)
    (f : α → K → LaurentSeries K) (a : α → K)
    (hf : ∀ t ∈ w, RegularJet (f t) (a t)) :
    RegularJet (fun z => (w.map (fun t => f t z)).sum) (w.map a).sum := by
  induction w with
  | nil => simpa using regularJet_zero (K:=K)
  | cons t w ih =>
    simpa using (hf t (by simp)).add (ih (fun u hu => hf u (by simp [hu])))

theorem regularJet_prod {α : Type*} (w : List α)
    (f : α → K → LaurentSeries K) (a : α → K)
    (hf : ∀ t ∈ w, RegularJet (f t) (a t)) :
    RegularJet (fun z => (w.map (fun t => f t z)).prod) (w.map a).prod := by
  induction w with
  | nil => simpa using regularJet_one (K:=K)
  | cons t w ih =>
    simpa using (hf t (by simp)).mul (ih (fun u hu => hf u (by simp [hu])))

theorem regularJet_finset_sum {α : Type*} (s : Finset α)
    (f : α → K → LaurentSeries K) (a : α → K)
    (hf : ∀ t ∈ s, RegularJet (f t) (a t)) :
    RegularJet (fun z => ∑ t ∈ s, f t z) (∑ t ∈ s, a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regularJet_zero (K:=K)
  | @insert t s ht ih =>
    simpa [ht] using (hf t (by simp)).add
      (ih (fun u hu => hf u (by simp [hu])))

/-- Both coefficients may be affine; products of two such families are deliberately
not given a closure theorem. -/
def AffineJet (f : K → LaurentSeries K) : Prop :=
  ∃ a b c d : K, ∀ z : K, Jet (f z) (a+z*b) (c+z*d)

theorem RegularJet.affine {f : K → LaurentSeries K} {a : K}
    (hf : RegularJet f a) : AffineJet f := by
  obtain ⟨b,c,hf⟩ := hf
  exact ⟨a,0,b,c,by simpa using hf⟩

theorem AffineJet.add {f g : K → LaurentSeries K}
    (hf : AffineJet f) (hg : AffineJet g) : AffineJet (fun z => f z+g z) := by
  obtain ⟨a,b,c,d,hf⟩ := hf
  obtain ⟨e,t,u,v,hg⟩ := hg
  refine ⟨a+e,b+t,c+u,d+v,?_⟩
  intro z
  convert (hf z).add (hg z) using 1 <;> ring

/-- An affine scalar times an actual fixed power series. -/
theorem affineJet_weight (A : PowerSeries K) (s t : K) :
    AffineJet (fun z : K => constant (s+z*t)*inclusion A) := by
  refine ⟨s*PowerSeries.constantCoeff A,t*PowerSeries.constantCoeff A,
    PowerSeries.coeff 1 A*s,PowerSeries.coeff 1 A*t,?_⟩
  intro z
  convert (jet_constant (s+z*t)).mul (jet_series A) using 1 <;> ring

theorem AffineJet.congr {f g : K → LaurentSeries K}
    (hf : AffineJet f) (hfg : ∀ z, f z=g z) : AffineJet g := by
  obtain ⟨a,b,c,d,hf⟩ := hf
  exact ⟨a,b,c,d,fun z => hfg z ▸ hf z⟩

theorem affineJet_sum {α : Type*} (w : List α)
    (f : α → K → LaurentSeries K) (hf : ∀ t ∈ w, AffineJet (f t)) :
    AffineJet (fun z => (w.map (fun t => f t z)).sum) := by
  induction w with
  | nil => simpa using (regularJet_zero (K:=K)).affine
  | cons t w ih =>
    simpa using (hf t (by simp)).add (ih (fun u hu => hf u (by simp [hu])))

/-- Affine interpolation is exact modulo X². This lemma alone says nothing
about an amplitude: its premise is established recursively in the companion. -/
theorem AffineJet.interpolation {f : K → LaurentSeries K} (hf : AffineJet f) (z : K) :
    ∃ E : PowerSeries K,
      f z - (constant (1-z)*f 0 + constant z*f 1) =
        inclusion (PowerSeries.X^2 * E) := by
  obtain ⟨a,b,c,d,hf⟩ := hf
  have hz := hf z
  have h0 := hf 0
  have h1 := hf 1
  have hsum := ((jet_constant (1-z)).mul h0).add ((jet_constant z).mul h1)
  have hdiff := hz.sub hsum
  have hzero : Jet (f z - (constant (1-z)*f 0+constant z*f 1)) (0:K) 0 := by
    convert hdiff using 1 <;> ring
  exact hzero.order_two

end
end YMEYM.CayleyTwoJet
