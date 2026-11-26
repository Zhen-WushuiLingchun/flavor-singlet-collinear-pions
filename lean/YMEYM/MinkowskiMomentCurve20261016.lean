import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# An actual complex mostly-plus Minkowski null moment curve

The displayed bilinear form is the literal eta=(-+++). The monomial curve
is transported by an explicit complex linear equivalence, not by an assumed
Witt/Gram dictionary. All parameter identities are symbolic and universal.
-/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.MinkowskiMomentCurve20261016
noncomputable section
open scoped BigOperators

abbrev V4 := Fin 4 → ℂ

def eta : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![-1,1,1,1]

def B : LinearMap.BilinForm ℂ V4 := Matrix.toBilin' eta

theorem B_apply (x y : V4) :
    B x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [B, eta, Matrix.toBilin'_apply, Fin.sum_univ_succ]
  ring

theorem B_symmetric (x y : V4) : B x y = B y x := by
  rw [B_apply, B_apply]
  ring

theorem B_nondegenerate : B.Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  have h0 := hx (Pi.single (0 : Fin 4) (1 : ℂ))
  have h1 := hx (Pi.single (1 : Fin 4) (1 : ℂ))
  have h2 := hx (Pi.single (2 : Fin 4) (1 : ℂ))
  have h3 := hx (Pi.single (3 : Fin 4) (1 : ℂ))
  simp [B_apply] at h0 h1 h2 h3
  funext j
  fin_cases j <;> assumption

theorem finrank_V4 : Module.finrank ℂ V4 = 4 := by simp [V4]

/-- Converts coefficients (m0,m1,m2,m3) to actual Minkowski coordinates.
Its displayed inverse reconstructs all four monomials. -/
def coordinateEquiv : V4 ≃ₗ[ℂ] V4 where
  toFun x := ![(x 0+x 3)/2, (x 1+x 2)/2,
    Complex.I*(x 1-x 2)/2, (x 0-x 3)/2]
  invFun y := ![y 0+y 3, y 1-Complex.I*y 2,
    y 1+Complex.I*y 2, y 0-y 3]
  left_inv x := by
    ext j
    fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq]
    all_goals ring
  right_inv y := by
    ext j
    fin_cases j <;> simp
    ring_nf
    simp [Complex.I_sq]
  map_add' x y := by
    ext j
    fin_cases j <;> simp <;> ring
  map_smul' c x := by
    ext j
    fin_cases j <;> simp [smul_eq_mul] <;> ring

def monomial (t : ℂ) : V4 := fun j => t ^ j.val

def curve (t : ℂ) : V4 := coordinateEquiv (monomial t)

theorem curve_explicit (t : ℂ) :
    curve t = ![(1+t^3)/2, (t+t^2)/2, Complex.I*(t-t^2)/2, (1-t^3)/2] := by
  ext j
  fin_cases j <;> simp [curve, coordinateEquiv, monomial]

theorem curve_given_formula (t : ℂ) :
    curve t = ![(1+t^3)/2, (t+t^2)/2, (t^2-t)/(2*Complex.I), (1-t^3)/2] := by
  rw [curve_explicit]
  ext j
  fin_cases j <;> simp [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
  ring

theorem curve_pair (t s : ℂ) :
    B (curve t) (curve s) = -(t-s)^2*(t+s)/2 := by
  rw [B_apply, curve_explicit, curve_explicit]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem curve_null (t : ℂ) : B (curve t) (curve t) = 0 := by
  rw [curve_pair]
  simp

/-- Four distinct parameters give four actual linearly independent vectors. -/
theorem curve_linearIndependent (t : Fin 4 → ℂ) (ht : Function.Injective t) :
    LinearIndependent ℂ (fun j => curve (t j)) := by
  have hm : LinearIndependent ℂ (fun j : Fin 4 => monomial (t j)) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
  exact hm.map' coordinateEquiv.toLinearMap
    (LinearMap.ker_eq_bot_of_injective coordinateEquiv.injective)

theorem curve_span (t : Fin 4 → ℂ) (ht : Function.Injective t) :
    Submodule.span ℂ (Set.range (fun j => curve (t j))) = ⊤ := by
  exact (curve_linearIndependent t ht).span_eq_top_of_card_eq_finrank (by simp [V4])

end
end YMEYM.MinkowskiMomentCurve20261016
