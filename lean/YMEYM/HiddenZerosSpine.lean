import YMEYM.HiddenZerosBase

/-! Re-rooting a chain of planar quartic vertices with a distinguished external leg.
At a vertex the half-edges are in the order (parent, left, middle, right).
The two unmarked branches retain their cyclic order when the marked edge
becomes the parent. -/

namespace PionProjection.HiddenZeros.Spine

open YMEYM

inductive Corner (A : Type*) where
  | left (middle right : A)
  | middle (left right : A)
  | right (left middle : A)
  deriving DecidableEq

def Corner.turn {A : Type*} : Corner A → Corner A
  | .left m r => .right m r
  | .middle l r => .middle r l
  | .right l m => .left l m

@[simp] theorem turn_twice {A : Type*} (c : Corner A) : c.turn.turn = c := by cases c <;> rfl

def reversePath {A : Type*} (edges : List (Corner A)) : List (Corner A) :=
  (edges.map Corner.turn).reverse

@[simp] theorem reversePath_twice {A : Type*} (edges : List (Corner A)) :
    reversePath (reversePath edges) = edges := by
  induction edges with
  | nil => rfl
  | cons c cs ih =>
    simpa [reversePath, List.map_reverse, List.map_map, Function.comp_def] using
      congrArg (List.cons c) ih

/-- Crossing to the opposite corner keeps the alternating pattern. Crossing one
or three edges interchanges the positive and negative pairs. -/
def Corner.turnPol {A : Type*} (c : Corner A) (positive : Bool) : Bool :=
  match c with
  | .middle .. => positive
  | _ => !positive

def Corner.slots {A : Type*} (c : Corner A) (tip : A) : A × A × A :=
  match c with
  | .left m r => (tip,m,r)
  | .middle l r => (l,tip,r)
  | .right l m => (l,m,tip)

section Kinematics
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V)

def vertex (positive : Bool) (p : V × V × V) : K :=
  if positive then -2 * B p.1 p.2.2 else 2 * B p.2.1 (p.1+p.2.1+p.2.2)

def outgoing (p : V × V × V) : V := -(p.1+p.2.1+p.2.2)

/-- The old propagator momentum reverses after re-rooting. The other external
momenta and the source mass can be arbitrary. -/
theorem outgoing_turn (c : Corner V) (tip : V) :
    outgoing (c.turn.slots (outgoing (c.slots tip))) = tip := by
  cases c <;> simp only [outgoing, Corner.slots, Corner.turn] <;> abel

theorem vertex_turn (symm : ∀ x y, B x y = B y x) (c : Corner V) (positive : Bool) (tip : V) :
    vertex B (c.turnPol positive) (c.turn.slots (outgoing (c.slots tip))) =
      vertex B positive (c.slots tip) := by
  cases c <;> cases positive <;>
    simp only [Corner.turnPol, Corner.turn, Corner.slots, outgoing, vertex,
      Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false,
      LinearMap.map_add, LinearMap.map_neg, LinearMap.add_apply, LinearMap.neg_apply] <;>
    simp only [symm] <;> ring

theorem vertex_actual {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix ι ι K)
    (symmetric : g.IsSymm) (im : K) (phase : im^2 = -1)
    (positive : Bool) (l m r : List (ι → K)) :
    QTDSQuarticAction238.quarticActionVertex g im [l,m,r] (!positive) =
      vertex (Matrix.toBilin' g) positive (l.sum,m.sum,r.sum) := by
  cases positive with
  | false =>
    change QTDSQuarticAction238.quarticActionVertex g im [l,m,r] true = _
    rw [QTDSQuarticAction238.quarticActionVertex_minus_kernel symmetric phase]
    simp [vertex, CayleyTrees.total, List.sum_append, add_assoc]
  | true =>
    change QTDSQuarticAction238.quarticActionVertex g im [l,m,r] false = _
    rw [QTDSQuarticAction238.quarticActionVertex_plus_kernel symmetric phase]
    rfl
end Kinematics

end PionProjection.HiddenZeros.Spine
