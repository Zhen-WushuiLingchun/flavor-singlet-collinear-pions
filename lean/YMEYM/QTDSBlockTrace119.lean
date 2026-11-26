import YMEYM.QTDSLocalAlgebra119
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
Two-by-two off-diagonal blocks over a noncommutative ring, traced only after
applying an explicitly cyclic additive trace on the coefficient ring. This
separates ordered matrix algebra from cyclicity of the physical color trace.
-/

set_option autoImplicit false

namespace YMEYM.QTDSBlockTrace119

open YMEYM.QTDSLocalAlgebra119

variable {A : Type*} [Ring A]

def offdiag (a b : A) : Matrix (Fin 2) (Fin 2) A := !![0, a; b, 0]
def diag2 (a b : A) : Matrix (Fin 2) (Fin 2) A := !![a, 0; 0, b]

theorem offdiag_mul_offdiag (a b c d : A) :
    offdiag a b * offdiag c d = diag2 (a * d) (b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [offdiag, diag2, Matrix.mul_apply, Fin.sum_univ_two]

theorem offdiag_mul_diag (a b c d : A) :
    offdiag a b * diag2 c d = offdiag (a * d) (b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [offdiag, diag2, Matrix.mul_apply, Fin.sum_univ_two]

theorem diag_mul_diag (a b c d : A) :
    diag2 a b * diag2 c d = diag2 (a * c) (b * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2, Matrix.mul_apply, Fin.sum_univ_two]

theorem diag_one : diag2 (1 : A) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2]

theorem diag_pow (a b : A) (r : ℕ) :
    (diag2 a b) ^ r = diag2 (a ^ r) (b ^ r) := by
  induction r with
  | zero => simp [diag_one]
  | succ r ih => rw [pow_succ, ih, diag_mul_diag, pow_succ, pow_succ]

theorem offdiag_even_power (a b : A) (r : ℕ) :
    (offdiag a b) ^ (2 * r) = diag2 ((a * b) ^ r) ((b * a) ^ r) := by
  rw [pow_mul, show (offdiag a b) ^ 2 = diag2 (a * b) (b * a) from by
    rw [pow_two]
    exact offdiag_mul_offdiag a b a b, diag_pow]

/-- The original off-diagonal field and its explicitly derived block resolvent. -/
def Pi (m : LocalMap A) : Matrix (Fin 2) (Fin 2) A := offdiag m.X m.Y
def R (m : LocalMap A) : Matrix (Fin 2) (Fin 2) A := diag2 m.RX m.RY

theorem one_add_Pi_sq (m : LocalMap A) :
    1 + (Pi m) ^ 2 = diag2 (1 + m.X * m.Y) (1 + m.Y * m.X) := by
  rw [Pi, pow_two, offdiag_mul_offdiag]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2]

theorem resolvent_left (m : LocalMap A) : (1 + (Pi m) ^ 2) * R m = 1 := by
  rw [one_add_Pi_sq, R, diag_mul_diag, m.one_add_XY_mul_RX,
    m.one_add_YX_mul_RY, diag_one]

theorem resolvent_right (m : LocalMap A) : R m * (1 + (Pi m) ^ 2) = 1 := by
  rw [one_add_Pi_sq, R, diag_mul_diag, m.RX_mul_one_add_XY,
    m.RY_mul_one_add_YX, diag_one]

/-- A ring derivation's actual block current, with the paper's block order. -/
def blockCurrent (m : LocalMap A) (D : NCDerivation A) : Matrix (Fin 2) (Fin 2) A :=
  offdiag (D.apply m.X) (D.apply m.Y) * R m

theorem block_current_eq (m : LocalMap A) (D : NCDerivation A) :
    blockCurrent m D = offdiag (D.apply m.X * m.RY) (D.apply m.Y * m.RX) := by
  unfold blockCurrent R
  exact offdiag_mul_diag _ _ _ _

/-- A trace on the coefficient ring must supply the missing noncommutative cyclic law. -/
structure CyclicTrace (A K : Type*) [Ring A] [Field K] where
  toAdd : A →+ K
  cyclic : ∀ a b : A, toAdd (a * b) = toAdd (b * a)

namespace CyclicTrace

variable {K : Type*} [Field K]

def apply (τ : CyclicTrace A K) (a : A) : K := τ.toAdd a

theorem map_add (τ : CyclicTrace A K) (a b : A) :
    τ.apply (a + b) = τ.apply a + τ.apply b := τ.toAdd.map_add a b

theorem cyclic_apply (τ : CyclicTrace A K) (a b : A) :
    τ.apply (a * b) = τ.apply (b * a) := τ.cyclic a b

end CyclicTrace

variable {K : Type*} [Field K]

def blockTrace (τ : CyclicTrace A K) (M : Matrix (Fin 2) (Fin 2) A) : K :=
  τ.apply (M 0 0) + τ.apply (M 1 1)

theorem trace_diag (τ : CyclicTrace A K) (a b : A) :
    blockTrace τ (diag2 a b) = τ.apply a + τ.apply b := by
  simp [blockTrace, diag2]

theorem reversed_power (a b : A) (r : ℕ) :
    (b * a) ^ (r + 1) = b * (a * b) ^ r * a := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ, ih, pow_succ]
      noncomm_ring

theorem cyclic_power (τ : CyclicTrace A K) (a b : A) (r : ℕ) :
    τ.apply ((a * b) ^ r) = τ.apply ((b * a) ^ r) := by
  cases r with
  | zero => simp
  | succ r =>
      calc
        τ.apply ((a * b) ^ (r + 1)) = τ.apply (((a * b) ^ r * a) * b) := by
          rw [pow_succ]
          congr 1
          noncomm_ring
        _ = τ.apply (b * ((a * b) ^ r * a)) := τ.cyclic_apply _ _
        _ = τ.apply (b * (a * b) ^ r * a) := by rw [mul_assoc]
        _ = τ.apply ((b * a) ^ (r + 1)) := by rw [reversed_power a b r]

/-- The two diagonal block traces agree at every even power for one current. -/
theorem offdiag_trace_even (τ : CyclicTrace A K) (a b : A) (r : ℕ) :
    blockTrace τ ((offdiag a b) ^ (2 * r)) = 2 * τ.apply ((a * b) ^ r) := by
  rw [offdiag_even_power, trace_diag, ← cyclic_power τ a b r]
  ring

def U (m : LocalMap A) (D : NCDerivation A) : A := D.apply m.X * D.apply m.B
def V (m : LocalMap A) (D : NCDerivation A) : A :=
  D.apply m.X * m.B * D.apply m.X * m.B

theorem current_pair_eq_UV (m : LocalMap A) (D : NCDerivation A) :
    (D.apply m.X * m.RY) * (D.apply m.Y * m.RX) = U m D + V m D := by
  have h : m.RY * D.apply m.Y * m.RX =
      D.apply m.B + m.B * D.apply m.X * m.B := by
    rw [m.deriv_B D]
    noncomm_ring
  calc
    (D.apply m.X * m.RY) * (D.apply m.Y * m.RX) =
        D.apply m.X * (m.RY * D.apply m.Y * m.RX) := by noncomm_ring
    _ = U m D + V m D := by rw [h]; unfold U V; noncomm_ring

/-- Paper `eq:qtds-higher-operator`: one common derivation and a cyclic trace. -/
theorem block_current_even_trace (m : LocalMap A) (D : NCDerivation A)
    (τ : CyclicTrace A K) (r : ℕ) :
    blockTrace τ ((blockCurrent m D) ^ (2 * r)) =
      2 * τ.apply ((U m D + V m D) ^ r) := by
  rw [block_current_eq, offdiag_trace_even, current_pair_eq_UV]

/-- Paper `eq:qtds-action` for one common derivative contraction. -/
theorem kinetic_two_terms (m : LocalMap A) (D : NCDerivation A)
    (τ : CyclicTrace A K) [CharZero K] :
    (1 / 2 : K) * blockTrace τ ((blockCurrent m D) ^ 2) =
      τ.apply (U m D) + τ.apply (V m D) := by
  have h := block_current_even_trace m D τ 1
  norm_num at h
  rw [h, τ.map_add]
  ring

/-- A purely ordered proof of the three terms; cyclicity only identifies `VU` with `UV`. -/
theorem trace_square_three_terms (τ : CyclicTrace A K) (u v : A) :
    τ.apply ((u + v) ^ 2) =
      τ.apply (u ^ 2) + 2 * τ.apply (u * v) + τ.apply (v ^ 2) := by
  have h : (u + v) ^ 2 = u ^ 2 + (u * v + v * u) + v ^ 2 := by
    noncomm_ring
  rw [h, τ.map_add, τ.map_add, τ.map_add, τ.cyclic_apply v u]
  ring

/-- Paper `eq:qtds-three-terms`, with the actual 1/48 and 1/24 factors. -/
theorem quartic_source_three_terms (m : LocalMap A) (D : NCDerivation A)
    (τ : CyclicTrace A K) [CharZero K] :
    (1 / 48 : K) * blockTrace τ ((blockCurrent m D) ^ 4) =
      (1 / 24 : K) *
        (τ.apply ((U m D) ^ 2) + 2 * τ.apply (U m D * V m D) +
          τ.apply ((V m D) ^ 2)) := by
  have h := block_current_even_trace m D τ 2
  norm_num at h ⊢
  rw [h, trace_square_three_terms]
  ring

end YMEYM.QTDSBlockTrace119
