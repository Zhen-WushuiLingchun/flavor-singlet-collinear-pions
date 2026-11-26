import YMEYM.TwoClosedSecondJetNoether20261014
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic

/-! Actual matrix-entry partial derivatives of phi/v/ordered-w trace words.
The remaining factors are cyclically after the removed slot, then before it.
No abstract vertex or cyclic derivative equality is an input. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open MvPolynomial

namespace YMEYM.TraceWordPDeriv20261014
noncomputable section
open YMEYM.TwoClosedSecondJetNoether20261014
variable {R c ι : Type*} [CommRing R] [Fintype c]
local notation "L" => Low (R := R) (A := c×c) (ι := ι)
local notation "LM" => Matrix c c L

inductive Slot (ι : Type*) where
  | field
  | first (mu : ι)
  | second (mu nu : ι)

def slotVar (s : Slot ι) (a b : c) : LowVar (c×c) ι :=
  match s with
  | .field => .inl (a,b)
  | .first mu => .inr (.inl ((a,b),mu))
  | .second mu nu => .inr (.inr ((a,b),mu,nu))

def lowMatrix (s : Slot ι) : LM := Matrix.of fun a b => X (slotVar s a b)

def lowProduct : List (Slot ι) → LM
  | [] => 1
  | s::ss => lowMatrix s * lowProduct ss

def matrixPartial (x : LowVar (c×c) ι) (M : LM) : LM :=
  Matrix.of fun a b => pderiv x (M a b)

theorem matrixPartial_mul (x : LowVar (c×c) ι) (M N : LM) :
    matrixPartial x (M*N)=matrixPartial x M*N+M*matrixPartial x N := by
  ext a b
  simp only [matrixPartial,Matrix.of_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,pderiv_mul,
    Finset.sum_add_distrib]

theorem matrixPartial_one (x : LowVar (c×c) ι) : matrixPartial x (1 : LM)=0 := by
  apply Matrix.ext
  intro a b
  by_cases h : a=b <;> simp [matrixPartial,Matrix.one_apply,h]

theorem partial_trace (x : LowVar (c×c) ι) (M : LM) :
    pderiv x (Matrix.trace M)=Matrix.trace (matrixPartial x M) := by
  simp only [Matrix.trace,Matrix.diag,matrixPartial,Matrix.of_apply,map_sum]

theorem slotVar_eq (s t : Slot ι) (a b d e : c) :
    slotVar s a b=slotVar t d e ↔ s=t ∧ a=d ∧ b=e := by
  cases s <;> cases t <;> simp [slotVar,and_assoc,and_left_comm,and_comm]

theorem matrixPartial_slot (tag s : Slot ι) (a b : c) :
    matrixPartial (slotVar tag a b) (lowMatrix (R := R) s)=if s=tag then Matrix.single a b 1 else 0 := by
  ext d e
  simp only [matrixPartial,lowMatrix,Matrix.of_apply,pderiv_X,Pi.single_apply,slotVar_eq]
  by_cases hs : s=tag <;> by_cases ha : a=d <;> by_cases hb : b=e <;>
    simp [hs,ha,hb,eq_comm]

theorem trace_removed_factor (P T : LM) (a b : c) :
    Matrix.trace (P*Matrix.single a b 1*T)=(T*P) b a := by
  rw [Matrix.trace_mul_comm (P*Matrix.single a b 1) T,← Matrix.mul_assoc,
    Matrix.trace_mul_comm,Matrix.trace_single_mul]
  simp

def lowOpenPartial (tag : Slot ι) (pref : LM) : List (Slot ι) → LM
  | [] => 0
  | s::ss => (if s=tag then lowProduct ss*pref else 0)+
      lowOpenPartial tag (pref*lowMatrix s) ss

/-- The pref term accounts for its actual partial derivative; it disappears
at pref1. This auxiliary identity proves, rather than assumes, cyclicity. -/
theorem partial_trace_pref (tag : Slot ι) (a b : c) (ss : List (Slot ι)) (P : LM) :
    pderiv (slotVar tag a b) (Matrix.trace (P*lowProduct ss))=
      Matrix.trace (matrixPartial (slotVar tag a b) P*lowProduct ss)+lowOpenPartial tag P ss b a := by
  induction ss generalizing P with
  | nil => simp [lowProduct,lowOpenPartial,partial_trace]
  | cons s ss ih =>
    rw [lowProduct,← Matrix.mul_assoc,ih,lowOpenPartial,matrixPartial_mul,Matrix.add_mul,Matrix.trace_add]
    rw [Matrix.mul_assoc (matrixPartial (slotVar tag a b) P),matrixPartial_slot]
    by_cases hs : s=tag
    · simp only [hs,ite_true,Matrix.add_apply]
      rw [trace_removed_factor]
      ac_rfl
    · simp [hs]

theorem actual_trace_word_partial (tag : Slot ι) (a b : c) (ss : List (Slot ι)) :
    pderiv (slotVar tag a b) (Matrix.trace (lowProduct (R := R) ss))=lowOpenPartial tag 1 ss b a := by
  have h := partial_trace_pref tag a b ss (1 : LM)
  simpa only [Matrix.one_mul,matrixPartial_one,Matrix.zero_mul,Matrix.trace_zero,zero_add] using h

end
end YMEYM.TraceWordPDeriv20261014
