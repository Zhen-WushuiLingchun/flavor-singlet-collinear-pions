import Mathlib.Tactic.NoncommRing

/-!
The local QTDS substitution in a possibly noncommutative unital ring.
`unit` supplies the inverse of `1 + X * Y`; every other inverse and identity is
derived from it. No field equations or cyclic trace identities are used here.
-/

set_option autoImplicit false

namespace YMEYM.QTDSLocalAlgebra119

variable {A : Type*} [Ring A]

/-- A derivation of an associative ring into itself, with the ordered Leibniz rule. -/
structure NCDerivation (A : Type*) [Ring A] where
  toAdd : A →+ A
  leibniz : ∀ a b : A, toAdd (a * b) = toAdd a * b + a * toAdd b

namespace NCDerivation

def apply (D : NCDerivation A) (a : A) : A := D.toAdd a

theorem map_add (D : NCDerivation A) (a b : A) :
    D.apply (a + b) = D.apply a + D.apply b := D.toAdd.map_add a b

theorem map_mul (D : NCDerivation A) (a b : A) :
    D.apply (a * b) = D.apply a * b + a * D.apply b := D.leibniz a b

theorem map_one (D : NCDerivation A) : D.apply 1 = 0 := by
  have h := D.map_mul (1 : A) 1
  simp only [one_mul, mul_one] at h
  exact add_left_cancel (show D.apply 1 + D.apply 1 = D.apply 1 + 0 by
    simpa using h.symm)

end NCDerivation

/-- The only supplied inverse is that of `1 + X Y`. -/
structure LocalMap (A : Type*) [Ring A] where
  X : A
  Y : A
  unit : Aˣ
  unit_eq : (unit : A) = 1 + X * Y

namespace LocalMap

def RX (m : LocalMap A) : A := (((m.unit)⁻¹ : Aˣ) : A)
def B (m : LocalMap A) : A := m.Y * m.RX
def RY (m : LocalMap A) : A := 1 - m.B * m.X

theorem one_add_XY_mul_RX (m : LocalMap A) : (1 + m.X * m.Y) * m.RX = 1 := by
  rw [← m.unit_eq]
  simp [RX]

theorem RX_mul_one_add_XY (m : LocalMap A) : m.RX * (1 + m.X * m.Y) = 1 := by
  rw [← m.unit_eq]
  simp [RX]

theorem one_add_YX_mul_RY (m : LocalMap A) : (1 + m.Y * m.X) * m.RY = 1 := by
  calc
    (1 + m.Y * m.X) * m.RY =
        1 + m.Y * (1 - (1 + m.X * m.Y) * m.RX) * m.X := by
          unfold RY B
          noncomm_ring
    _ = 1 := by rw [m.one_add_XY_mul_RX]; simp

theorem RY_mul_one_add_YX (m : LocalMap A) : m.RY * (1 + m.Y * m.X) = 1 := by
  calc
    m.RY * (1 + m.Y * m.X) =
        1 + m.Y * (1 - m.RX * (1 + m.X * m.Y)) * m.X := by
          unfold RY B
          noncomm_ring
    _ = 1 := by rw [m.RX_mul_one_add_XY]; simp

theorem B_eq_RY_mul_Y (m : LocalMap A) : m.B = m.RY * m.Y := by
  have h : 1 - m.RX * (m.X * m.Y) = m.RX := by
    calc
      1 - m.RX * (m.X * m.Y) =
          m.RX * (1 + m.X * m.Y) - m.RX * (m.X * m.Y) := by
            rw [m.RX_mul_one_add_XY]
      _ = m.RX := by noncomm_ring
  calc
    m.B = m.Y * m.RX := rfl
    _ = m.Y * (1 - m.RX * (m.X * m.Y)) := by rw [h]
    _ = m.RY * m.Y := by unfold RY B; noncomm_ring

theorem one_sub_XB_eq_RX (m : LocalMap A) : 1 - m.X * m.B = m.RX := by
  calc
    1 - m.X * m.B = (1 + m.X * m.Y) * m.RX - m.X * m.B := by
      rw [m.one_add_XY_mul_RX]
    _ = m.RX := by unfold B; noncomm_ring

theorem one_sub_BX_eq_RY (m : LocalMap A) : 1 - m.B * m.X = m.RY := rfl

/-- `1-XB` is itself a unit, constructed rather than separately supplied. -/
def inverseDenom (m : LocalMap A) : Aˣ := m.unit⁻¹

theorem inverseDenom_eq (m : LocalMap A) :
    (m.inverseDenom : A) = 1 - m.X * m.B := by
  rw [m.one_sub_XB_eq_RX]
  rfl

/-- The inverse substitution uses the inverse of the supplied unit. -/
theorem inverse_Y (m : LocalMap A) :
    m.B * (m.unit : A) = m.Y := by
  simp [B, RX, mul_assoc]

theorem inverse_Y_form (m : LocalMap A) :
    m.B * ((m.inverseDenom⁻¹ : Aˣ) : A) = m.Y := by
  simpa [inverseDenom] using m.inverse_Y

/-- A derivation of `R_X`, obtained by differentiating its two-sided inverse. -/
theorem deriv_RX (m : LocalMap A) (D : NCDerivation A) :
    D.apply m.RX =
      -(m.RX * (D.apply m.X * m.Y + m.X * D.apply m.Y) * m.RX) := by
  have h := congrArg D.apply m.one_add_XY_mul_RX
  simp only [D.map_mul, D.map_add, D.map_one, zero_add] at h
  have hcore : (D.apply m.X * m.Y + m.X * D.apply m.Y) * m.RX +
      (1 + m.X * m.Y) * D.apply m.RX = 0 := by
    simpa using h
  have hstep : (1 + m.X * m.Y) * D.apply m.RX =
      -((D.apply m.X * m.Y + m.X * D.apply m.Y) * m.RX) := by
    exact add_eq_zero_iff_eq_neg.mp ((add_comm _ _).trans hcore)
  calc
    D.apply m.RX = (m.RX * (1 + m.X * m.Y)) * D.apply m.RX := by
      rw [m.RX_mul_one_add_XY]; simp
    _ = m.RX * ((1 + m.X * m.Y) * D.apply m.RX) := by rw [mul_assoc]
    _ = -(m.RX * (D.apply m.X * m.Y + m.X * D.apply m.Y) * m.RX) := by
      rw [hstep]
      noncomm_ring

/-- The exact ordered field-map derivative, with no equations of motion. -/
theorem deriv_B (m : LocalMap A) (D : NCDerivation A) :
    D.apply m.B = m.RY * D.apply m.Y * m.RX -
      m.B * D.apply m.X * m.B := by
  rw [show m.B = m.Y * m.RX from rfl, D.map_mul, m.deriv_RX D]
  unfold RY B
  noncomm_ring

end LocalMap
end YMEYM.QTDSLocalAlgebra119
