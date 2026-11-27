import YMEYM.Round8ContactTransfer

/-! Evaluation of a table polynomial along a regular parametrized table. -/
set_option autoImplicit false

namespace PionProjection.Contact
noncomputable section

open YMEYM

local notation "R₀" => Polynomial ℚ
local notation "F₀" => FractionRing (Polynomial ℚ)
local notation "ev₀" => Polynomial.evalRingHom (0 : ℚ)

theorem regularAt_table_polynomial {n : ℕ} (f : Edge n → F₀) (g : Edge n → ℚ)
    (h : ∀ e, RegularAt ev₀ (f e) (g e)) (P : Base n) :
    RegularAt ev₀ ((MvPolynomial.eval₂Hom (algebraMap ℚ F₀) f) P) ((MvPolynomial.eval g) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C]
    have hC : algebraMap R₀ F₀ (Polynomial.C a) = algebraMap ℚ F₀ a := by
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simpa only [hC, Polynomial.coe_evalRingHom, Polynomial.eval_C] using
      (regularAt_of_base (ev := ev₀) (Polynomial.C a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X] using hp.mul (h i)

/-- Two compatible evaluations of a rational function, proved by a denominator nonzero at the endpoint. -/
theorem regularAt_along_table {n : ℕ} (evP : Base n →+* F₀) (evS : Base n →+* ℚ)
    (hPoly : ∀ P, RegularAt ev₀ (evP P) (evS P))
    {z : Func n} {v : F₀} {w : ℚ} (hP : RegularAt evP z v) (hS : RegularAt evS z w) :
    RegularAt ev₀ v w := by
  obtain ⟨A, D, hD, hf, hs⟩ := hS
  have hRegD : RegularAt ev₀ (evP D) (evS D) := hPoly D
  have hd : evP D ≠ 0 := by
    intro hz
    rw [hz] at hRegD
    exact hD (regularAt_unique ev₀ hRegD regularAt_zero)
  have hV := (regularAt_of_base (ev := evP) D).mul hP
  rw [hf] at hV
  have hE := regularAt_unique evP hV (regularAt_of_base (ev := evP) A)
  have hq := (hPoly A).div hRegD hD
  have hv : v = evP A / evP D := (eq_div_iff hd).mpr (by simpa only [mul_comm] using hE)
  have hw : w = evS A / evS D := (eq_div_iff hD).mpr (by simpa only [mul_comm] using hs)
  rwa [← hv, ← hw] at hq

end
end PionProjection.Contact
