import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace PionProjection.FiniteEdges

open scoped BigOperators

def indicator {ι K : Type*} [DecidableEq ι] [Field K] (a x : ι) : K :=
  if x = a then 1 else 0

def edge {ι K : Type*} [DecidableEq ι] [Field K] (a b x y : ι) : K :=
  indicator a x * indicator b y + indicator b x * indicator a y

theorem indicator_sum {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (a : ι) (f : ι → K) : ∑ x, f x * indicator a x = f a := by
  simp [indicator, mul_ite]

theorem edge_sum {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (a b x : ι) : ∑ y, (edge a b x y : K) = indicator a x + indicator b x := by
  simp only [edge, Finset.sum_add_distrib, indicator_sum]

theorem edge_symm {ι K : Type*} [DecidableEq ι] [Field K]
    (a b x y : ι) : (edge a b x y : K) = edge a b y x := by
  unfold edge
  ring

theorem edge_diag {ι K : Type*} [DecidableEq ι] [Field K]
    {a b : ι} (hab : a ≠ b) (x : ι) : (edge a b x x : K) = 0 := by
  by_cases h : x = a
  · subst x
    simp [edge, indicator, hab]
  · simp [edge, indicator, h]

end PionProjection.FiniteEdges
