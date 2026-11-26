import YMEYM.PolynomialProperOrder20261014
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Actual field/jet-factor counts under the original025 operations.
Total D changes a jet index but preserves the number of factors. Partial
derivatives lower the count by one via the actual coefficient formula. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open MvPolynomial

namespace YMEYM.JetFactorDegree20261014
noncomputable section
open YMEYM.PolynomialProperOrder20261014
open YMEYM.TwoClosedSecondJetNoether20261014
variable {R σ τ : Type*} [CommRing R]

theorem degree_mathlib (d : σ →₀ ℕ) : degree d=d.degree := rfl

def AtLeast (k : ℕ) (f : MvPolynomial σ R) : Prop :=
  ∀ d, degree d<k → f.coeff d=0

theorem atLeast_iff_support (k : ℕ) (f : MvPolynomial σ R) :
    AtLeast k f ↔ ∀ d∈f.support, k≤degree d := by
  constructor
  · intro h d hd
    by_contra hdeg
    exact (mem_support_iff.mp hd) (h d (by omega))
  · intro h d hd
    by_contra hn
    have := h d (mem_support_iff.mpr hn)
    omega

theorem homogeneous_atLeast {n k : ℕ} {f : MvPolynomial σ R}
    (hf : IsHomogeneous f n) (hk : k≤n) : AtLeast k f := by
  intro d hd
  exact hf.coeff_eq_zero (by rw [← degree_mathlib]; omega)

theorem atLeast_zero (k : ℕ) : AtLeast k (0 : MvPolynomial σ R) := by
  intro d _
  simp

theorem atLeast_add {k : ℕ} {f g : MvPolynomial σ R} (hf : AtLeast k f) (hg : AtLeast k g) :
    AtLeast k (f+g) := by
  intro d hd
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hf d hd,hg d hd,zero_add]

theorem atLeast_neg {k : ℕ} {f : MvPolynomial σ R} (hf : AtLeast k f) : AtLeast k (-f) := by
  intro d hd
  change -f.coeff d=0
  rw [hf d hd,neg_zero]

theorem atLeast_sub {k : ℕ} {f g : MvPolynomial σ R} (hf : AtLeast k f) (hg : AtLeast k g) :
    AtLeast k (f-g) := by
  rw [sub_eq_add_neg]
  exact atLeast_add hf (atLeast_neg hg)

theorem atLeast_scale {k : ℕ} {f : MvPolynomial σ R} (r : R) (hf : AtLeast k f) :
    AtLeast k (C r*f) := by
  intro d hd
  rw [coeff_C_mul,hf d hd,mul_zero]

theorem atLeast_sum {β : Type*} {k : ℕ} (s : Finset β) (f : β → MvPolynomial σ R)
    (hf : ∀ b∈s, AtLeast k (f b)) : AtLeast k (∑ b∈s, f b) := by
  intro d hd
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun b hb => hf b hb d hd

theorem actual_pderiv_atLeast {k : ℕ} {f : MvPolynomial σ R}
    (hf : AtLeast (k+1) f) (i : σ) : AtLeast k (pderiv i f) := by
  intro d hd
  rw [coeff_pderiv,hf (d+Finsupp.single i 1) (by rw [degree_add,degree_single]; omega),zero_mul]

variable {A ι : Type*}
local notation "L" => Low (R := R) (A := A) (ι := ι)
local notation "J" => Jet (R := R) (A := A) (ι := ι)

theorem actual_lowJet_homogeneous (x : LowVar A ι) : IsHomogeneous (lowJet (R := R) x) 1 := by
  cases x with
  | inl a => exact isHomogeneous_X _ _
  | inr y =>
    cases y with
    | inl z => exact isHomogeneous_X _ _
    | inr z => exact isHomogeneous_X _ _

theorem actual_embed_homogeneous {n : ℕ} {f : L} (hf : IsHomogeneous f n) :
    IsHomogeneous (embed f) n := by
  simpa only [embed,one_mul] using hf.aeval (lowJet (R := R)) actual_lowJet_homogeneous

theorem actual_embed_atLeast {k : ℕ} {f : L} (hf : AtLeast k f) : AtLeast k (embed f) := by
  have he : embed f=∑ d∈f.support, embed (monomial d (f.coeff d)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [he]
  apply atLeast_sum
  intro d hd
  apply homogeneous_atLeast
    (actual_embed_homogeneous (isHomogeneous_monomial (f.coeff d) (degree_mathlib d).symm))
  exact (atLeast_iff_support k f).mp hf d hd

/-- Directly from mkDerivation_monomial: every surviving product replaces
one jet factor by its successor jet. No D-preservation premise is used. -/
theorem actual_total_monomial_homogeneous (mu : ι) (d : JetVar A ι →₀ ℕ) (r : R) :
    IsHomogeneous (total mu (monomial d r : J)) (degree d) := by
  rw [total,mkDerivation_monomial]
  simp only [Finsupp.sum,smul_eq_mul,Algebra.smul_def,MvPolynomial.algebraMap_eq]
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.sum
  intro x hx
  have hne : d x≠0 := Finsupp.mem_support_iff.mp hx
  have hsum := congrArg degree (Finsupp.sub_add_single_one_cancel hne)
  rw [degree_add,degree_single] at hsum
  have hh := (isHomogeneous_monomial (d x : R) (degree_mathlib (d-Finsupp.single x 1)).symm).mul
    (isHomogeneous_X R (x.1,x.2+Finsupp.single mu 1))
  simpa only [hsum] using hh

theorem actual_total_atLeast {k : ℕ} {f : J} (hf : AtLeast k f) (mu : ι) :
    AtLeast k (total mu f) := by
  have he : total mu f=∑ d∈f.support, total mu (monomial d (f.coeff d)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [he]
  apply atLeast_sum
  intro d hd
  exact homogeneous_atLeast (actual_total_monomial_homogeneous mu d (f.coeff d))
    ((atLeast_iff_support k f).mp hf d hd)

variable [Fintype A] [Fintype ι]

/-- The actual original025 Euler lowers the minimum field/jet count by one.
Both total derivatives on q preserve it, including genuine higher jet indices. -/
theorem actual_Euler_atLeast {k : ℕ} {f : L} (half : R) (hf : AtLeast (k+1) f) (a : A) :
    AtLeast k (euler half f a) := by
  have hlphi : AtLeast k (lphi f a) := actual_embed_atLeast (actual_pderiv_atLeast hf _)
  have hp (mu : ι) : AtLeast k (p f a mu) := actual_embed_atLeast (actual_pderiv_atLeast hf _)
  have hraw (mu nu : ι) : AtLeast k (rawQ f a mu nu) := actual_embed_atLeast (actual_pderiv_atLeast hf _)
  have hq (mu nu : ι) : AtLeast k (q half f a mu nu) :=
    atLeast_scale half (atLeast_add (hraw mu nu) (hraw nu mu))
  have hm (mu : ι) : AtLeast k (momentum half f a mu) :=
    atLeast_sub (hp mu) (atLeast_sum Finset.univ _ (fun nu _ => actual_total_atLeast (hq mu nu) nu))
  exact atLeast_sub hlphi (atLeast_sum Finset.univ _ (fun mu _ => actual_total_atLeast (hm mu) mu))

end
end YMEYM.JetFactorDegree20261014
