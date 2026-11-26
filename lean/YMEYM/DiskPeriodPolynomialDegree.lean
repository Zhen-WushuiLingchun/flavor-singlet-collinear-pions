import YMEYM.DiskPeriodFunctorial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Localization.FractionRing

/-! A polynomial representative of the actual BG period is automatically
quadratic. Representation is equality in the universal fraction field,
not evaluation at singular numerical tables. Existence is a separate task. -/
set_option autoImplicit false
namespace YMEYM.DiskPeriodPolynomialDegree
noncomputable section
open MvPolynomial DiskPeriodBG
variable {σ : Type*}

def dilate (c : ℚ) : MvPolynomial σ ℚ →+* MvPolynomial σ ℚ :=
  eval₂Hom C (fun i => C c * X i)

theorem dilate_comp (a b : ℚ) :
    (dilate a).comp (dilate b) = (dilate (a*b) : MvPolynomial σ ℚ →+* _) := by
  ext r i <;> simp [dilate, mul_comm, mul_left_comm]

theorem dilate_one : dilate (σ := σ) 1 = RingHom.id _ := by
  ext r i <;> simp [dilate]

def dilationEquiv (c : ℚ) (hc : c ≠ 0) : MvPolynomial σ ℚ ≃+* MvPolynomial σ ℚ :=
  { dilate c with
    invFun := dilate c⁻¹
    left_inv := fun p => by
      have h := RingHom.congr_fun (dilate_comp (σ := σ) c⁻¹ c) p
      simpa [hc, dilate_one] using h
    right_inv := fun p => by
      have h := RingHom.congr_fun (dilate_comp (σ := σ) c c⁻¹) p
      simpa [hc, dilate_one] using h }

theorem dilate_monomial (c a : ℚ) (d : σ →₀ ℕ) :
    dilate c (monomial d a) = monomial d (c ^ d.sum (fun _ k => k) * a) := by
  classical
  rw [dilate, eval₂Hom_monomial, monomial_eq]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← map_pow,
    ← map_prod, Finset.prod_pow_eq_pow_sum, Finsupp.sum, map_mul]
  ring

theorem coeff_dilate (c : ℚ) (p : MvPolynomial σ ℚ) (d : σ →₀ ℕ) :
    (dilate c p).coeff d = c ^ d.sum (fun _ k => k) * p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    ring
  | monomial e a =>
    rw [dilate_monomial]
    by_cases h : e = d
    · subst e; simp
    · simp [coeff_monomial, h]

theorem totalDegree_le_of_dilate_two (p : MvPolynomial σ ℚ) (d : ℕ)
    (h : dilate 2 p = C ((2:ℚ)^d) * p) : p.totalDegree ≤ d := by
  classical
  apply Finset.sup_le
  intro e he
  have hcoeff := congrArg (fun q : MvPolynomial σ ℚ => q.coeff e) h
  rw [coeff_dilate, coeff_C_mul] at hcoeff
  have he0 : p.coeff e ≠ 0 := mem_support_iff.mp he
  have hpow : (2:ℚ) ^ e.sum (fun _ k => k) = (2:ℚ)^d := mul_right_cancel₀ he0 hcoeff
  have hdeg := pow_right_injective₀ (show (0:ℚ)<2 by norm_num) (show (2:ℚ)≠1 by norm_num) hpow
  exact le_of_eq hdeg

abbrev PeriodPolynomial := MvPolynomial (ℕ × ℕ) ℚ
abbrev PeriodField := FractionRing PeriodPolynomial

def universalTable (i j : ℕ) : PeriodField := algebraMap PeriodPolynomial PeriodField (X (i,j))

/-- Equality in the universal rational-function field is the exact remaining
representation requirement; it does not assert a degree bound. -/
def Represents (p : PeriodPolynomial) (n : ℕ) (A B : List ℕ) : Prop :=
  algebraMap PeriodPolynomial PeriodField p = P2BG n universalTable A B

theorem representative_dilate_two (p : PeriodPolynomial) (n : ℕ) (A B : List ℕ)
    (hA : A.length = n-3) (hrep : Represents p n A B) :
    dilate 2 p = C ((2:ℚ)^2) * p := by
  let e : PeriodField ≃+* PeriodField := IsFractionRing.ringEquivOfRingEquiv
    (dilationEquiv (σ := ℕ × ℕ) 2 (by norm_num))
  have hm (q : PeriodPolynomial) : e (algebraMap PeriodPolynomial PeriodField q) =
      algebraMap PeriodPolynomial PeriodField (dilate 2 q) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ q
  have ht : DiskPeriodFunctorial.mapTable e.toRingHom universalTable =
      DiskPeriodHomogeneity.scaleTable (2:PeriodField) universalTable := by
    funext i j
    change e (algebraMap PeriodPolynomial PeriodField (X (i,j))) =
      2 * algebraMap PeriodPolynomial PeriodField (X (i,j))
    rw [hm]
    simp only [dilate, eval₂Hom_X', map_mul]
    rw [map_ofNat C, map_ofNat]
  have hp := congrArg e hrep
  rw [hm] at hp
  change algebraMap PeriodPolynomial PeriodField (dilate 2 p) =
    e.toRingHom (P2BG n universalTable A B) at hp
  rw [← DiskPeriodFunctorial.P2BG_map e.toRingHom, ht,
    DiskPeriodHomogeneity.P2BG_scale (2:PeriodField) (by norm_num) universalTable n A B hA,
    ← hrep] at hp
  apply IsFractionRing.injective PeriodPolynomial PeriodField
  rw [hp, map_mul, map_pow, map_ofNat C]
  simp only [map_pow, map_ofNat]

theorem representative_totalDegree_le_two (p : PeriodPolynomial) (n : ℕ) (A B : List ℕ)
    (hA : A.length = n-3) (hrep : Represents p n A B) : p.totalDegree ≤ 2 :=
  totalDegree_le_of_dilate_two p 2 (representative_dilate_two p n A B hA hrep)

end
end YMEYM.DiskPeriodPolynomialDegree
