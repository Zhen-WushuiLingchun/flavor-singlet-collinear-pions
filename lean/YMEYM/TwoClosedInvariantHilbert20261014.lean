import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/TwoClosedInvariantHilbert20261014.lean`.
Original SHA-256 `93d3434a420230e46e0fa3319874836a20b5ec60689980c4701a3943f467668e`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators

namespace YMEYM.TwoClosedInvariantHilbert20261014

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014

noncomputable section

variable {R A ι : Type*} [CommRing R] [Fintype ι]

local instance : DecidableEq ι := Classical.decEq ι

abbrev LP := TwoClosedSecondJetNoether20261014.Low (R := R) (A := A) (ι := ι)

def fieldX (a : A) : LP (R := R) (A := A) (ι := ι) := X (.inl a)

def firstX (a : A) (i : ι) : LP (R := R) (A := A) (ι := ι) := X (.inr (.inl (a,i)))

def secondX (a : A) (i j : ι) : LP (R := R) (A := A) (ι := ι) := X (.inr (.inr (a,i,j)))

def contractTensor (g : ι → ι → R) {n : ℕ}
    (F : (Fin (n+2) → ι) → LP (R := R) (A := A) (ι := ι)) (x : Fin n → ι) :
    LP (R := R) (A := A) (ι := ι) :=
  ∑ i, ∑ j, C (g i j)*F (Fin.cons i (Fin.cons j x))

universe u v

inductive ContractionExpr (R : Type u) (A : Type v) : ℕ → Type (max u v)
  | constant (c : R) : ContractionExpr R A 0
  | field {n : ℕ} (a : A) (e : ContractionExpr R A n) : ContractionExpr R A n
  | vector {n : ℕ} (a : A) (e : ContractionExpr R A n) : ContractionExpr R A (n+1)
  | second {n : ℕ} (a : A) (e : ContractionExpr R A n) : ContractionExpr R A (n+2)
  | permute {n : ℕ} (p : Fin n ≃ Fin n) (e : ContractionExpr R A n) : ContractionExpr R A n
  | contract {n : ℕ} (e : ContractionExpr R A (n+2)) : ContractionExpr R A n
  | add {n : ℕ} (e f : ContractionExpr R A n) : ContractionExpr R A n

def evalTensor (g : ι → ι → R) : {n : ℕ} → ContractionExpr R A n →
    (Fin n → ι) → LP (R := R) (A := A) (ι := ι)
  | _, .constant c, _ => C c
  | _, .field a e, x => fieldX a * evalTensor g e x
  | _, .vector a e, x => firstX a (x 0) * evalTensor g e (Fin.tail x)
  | _, .second a e, x => secondX a (x 0) (x 1) * evalTensor g e (Fin.tail (Fin.tail x))
  | _, .permute p e, x => evalTensor g e (x ∘ p)
  | _, .contract e, x => contractTensor g (evalTensor g e) x
  | _, .add e f, x => evalTensor g e x + evalTensor g f x

def generatedLagrangian (g : ι → ι → R) (e : ContractionExpr R A 0) :
    LP (R := R) (A := A) (ι := ι) := evalTensor g e Fin.elim0

end

end YMEYM.TwoClosedInvariantHilbert20261014

