import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# The complete six-point formula and its scalar row actions

Paper v1.14 Eqs. (5), (6), `eq:finite`, `eq:vector`, and `eq:main`.
These are field identities with explicit excluded channel denominators. The
starting Cayley formula is given explicitly; deriving it from the Lagrangian
or the general Berends--Giele recursion is a separate formalization step.
The determinant and rank parts of `prop:six-reconstruction` are not asserted here.
-/

namespace YMEYM.SixPointScalar

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The complete on-shell Cayley formula, with contact and all three exchanges. -/
def cayleySix (s135 s13 s46 s123 s35 s26 s345 s15 s24 s234 : K) : K :=
  s135 - s13 * s46 / s123 - s35 * s26 / s345 - s15 * s24 / s234

omit [CharZero K] in
/-- Conserved five-invariant endpoint chart, for arbitrary splitting x. -/
theorem finite_endpoint (A B C D E x : K)
    (hD : D ≠ 0) (hE : E ≠ 0) (_hm : x*A+(1-x)*C ≠ 0) :
    cayleySix ((D-A-B)+x*(E+(A-C-D))) (D-A-B) ((1-x)*D) D
      (x*(A-C-D)) ((1-x)*(C-A-E)) (x*A+(1-x)*C) (x*E) (E-B-C) E =
      x*(1-x)*(A-C-D)*(A-C+E)/(x*A+(1-x)*C) := by
  unfold cayleySix
  field_simp [hD, hE]
  ring

theorem equal_split_endpoint (A C D E : K) (h : A+C ≠ 0) :
    ((1/2 : K)*(1-1/2)*(A-C-D)*(A-C+E))/((1/2)*A+(1-1/2)*C) =
      -((C-A-E)*(A-C-D))/(2*(A+C)) := by
  have hden : (1/2 : K)*A+(1-1/2)*C = (A+C)/2 := by ring
  rw [hden]
  field_simp [h]
  ring

def charges (a b c d e : K) : Fin 4 → K :=
  ![-(a+b+c), -(a+d+e), a+c+e, a+b+d]

/-- Ordering: 234, 243, 324, 342, 423, 432. -/
def finiteVector (a b c d e : K) : Fin 6 → K :=
  let t := charges a b c d e
  ![t 1*t 2/(2*(b+c+d+e)), t 1*t 3/(2*(b+c+d+e)),
    -t 1*t 2/(2*(b+e)), -t 2*t 3/(2*(b+e)),
    -t 1*t 3/(2*(c+d)), -t 2*t 3/(2*(c+d))]

def ordinaryOne (a b c d e : K) : Fin 6 → K :=
  let t := charges a b c d e
  ![t 3, -t 2, 0, 0, -t 2, t 1]

def ordinaryTwo (a b c d e : K) : Fin 6 → K :=
  let t := charges a b c d e
  ![0, 0, t 3, -t 1, t 2, -t 1]

def quadraticRows (a b c d e : K) : Matrix (Fin 3) (Fin 6) K :=
  let t := charges a b c d e
  let s34 := -(a+b+c+d+e)
  let u234 := 2*s34+2*t 3+t 2
  let v234 := u234+2*e
  let u324 := 2*e+2*t 3+t 1
  let v324 := u324+2*s34
  let u243 := 2*s34+2*t 2+t 3
  let v243 := u243+2*d
  (1/2 : K) • !![t 3^2, -t 2*u234, 0, 0, -t 2*v234, -t 1^2;
    0, 0, t 3^2, -t 1*u324, -t 2^2, -t 1*v324;
    -t 3*u243, t 2^2, -t 3*v243, -t 1^2, 0, 0]

def cubicRow (a b c d e : K) : Fin 6 → K :=
  let t := charges a b c d e
  let delta := t 3*t 0*(a-(a+b+c+d+e))
  ((c+e)*(b+c)) • ordinaryOne a b c d e +
    (b*e) • ordinaryTwo a b c d e - ![delta, 0, 0, 0, 0, 0]

/-- The two ordinary rows annihilate the full finite vector. -/
theorem ordinary_rows_zero (a b c d e : K)
    (h0 : b+c+d+e ≠ 0) (h1 : b+e ≠ 0) (h2 : c+d ≠ 0) :
    (ordinaryOne a b c d e ⬝ᵥ finiteVector a b c d e) = 0 ∧
    (ordinaryTwo a b c d e ⬝ᵥ finiteVector a b c d e) = 0 := by
  constructor <;>
    simp [ordinaryOne, ordinaryTwo, finiteVector, charges, dotProduct, Fin.sum_univ_succ] <;>
    field_simp <;> ring

theorem quadratic_rows_zero (a b c d e : K)
    (h0 : b+c+d+e ≠ 0) (h1 : b+e ≠ 0) (h2 : c+d ≠ 0) :
    Matrix.mulVec (quadraticRows a b c d e) (finiteVector a b c d e) = 0 := by
  ext i
  fin_cases i <;>
    simp [quadraticRows, finiteVector, charges, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    field_simp <;> ring

theorem cubic_source (a b c d e : K)
    (h0 : b+c+d+e ≠ 0) (h1 : b+e ≠ 0) (h2 : c+d ≠ 0) :
    cubicRow a b c d e ⬝ᵥ finiteVector a b c d e =
      (charges a b c d e 0)*(charges a b c d e 1)*
        (charges a b c d e 2)*(charges a b c d e 3)/2 := by
  simp [cubicRow, ordinaryOne, ordinaryTwo, finiteVector, charges, dotProduct,
    Fin.sum_univ_succ, smul_eq_mul]
  field_simp
  ring

/-- The disk-normalized scalar seed uses the stated factor six. -/
theorem normalized_five_state_source (a b c d e : K)
    (h0 : b+c+d+e ≠ 0) (h1 : b+e ≠ 0) (h2 : c+d ≠ 0) :
    (cubicRow a b c d e ⬝ᵥ finiteVector a b c d e)/6 =
      (charges a b c d e 0)*(charges a b c d e 1)*
        (charges a b c d e 2)*(charges a b c d e 3)/12 := by
  rw [cubic_source a b c d e h0 h1 h2]
  ring

end

end YMEYM.SixPointScalar
