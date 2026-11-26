import YMEYM.FixedSumConstraints
import YMEYM.LinearElimination
import YMEYM.QuadricCut
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The two-momentum fixed-sum ideal in explicit adapted coordinates

Paper v1.14 `lem:fixed-sum`. For null total momentum choose a hyperbolic
pair (u,t), total (1,0), and transverse form Q. The two actual mass-shell
equations are 2ut+Q and 2(u-1)t+Q. For non-null total momentum (2a,0),
the equations are t^2+Q and (2a-t)^2+Q. Their defining ideals are prime,
not merely their zero sets. The transverse split form has rank at least three.

`TwoMomentumGeometry` subsequently constructs the coordinates from every
original nondegenerate metric. The all-particle fixed-sum fibers remain
separate from these two-particle charts.
-/

namespace YMEYM.TwoMomentumCut

noncomputable section

open Polynomial

variable {R : Type*} [CommRing R]

theorem span_pair_linear_difference (F L c h : R) (hc : c*h=1) :
    Ideal.span ({F,F-c*L} : Set R) = Ideal.span ({L,F} : Set R) := by
  rw [Ideal.span_pair_sub_right', FixedSumConstraints.span_pair_unit_right F L c h hc,
    Set.pair_comm]

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [Nonempty ι]

/-- Full ambient chart for nonzero null total momentum. -/
def nullTotalFirst : Polynomial (MvPolynomial (QuadricCut.Var ι Unit) K) :=
  2*C (MvPolynomial.X (QuadricCut.wVar ()))*X+C (QuadricCut.splitQuadric 0)

def nullTotalSecond : Polynomial (MvPolynomial (QuadricCut.Var ι Unit) K) :=
  2*(C (MvPolynomial.X (QuadricCut.wVar ()))-1)*X+C (QuadricCut.splitQuadric 0)

def nullTotalIdeal : Ideal (Polynomial (MvPolynomial (QuadricCut.Var ι Unit) K)) :=
  Ideal.span {nullTotalFirst,nullTotalSecond}

omit [Nonempty ι] in
theorem null_total_ideal_elimination :
    nullTotalIdeal (K := K) (ι := ι) =
      Ideal.span ({X,nullTotalFirst} : Set (Polynomial (MvPolynomial (QuadricCut.Var ι Unit) K))) := by
  have hc : (2 : Polynomial (MvPolynomial (QuadricCut.Var ι Unit) K))*
      C (MvPolynomial.C (1/2:K))=1 := by
    have h : (2:K)*(1/2)=1 := by norm_num
    have hm := congrArg (fun x : K => (C (MvPolynomial.C x) :
      Polynomial (MvPolynomial (QuadricCut.Var ι Unit) K))) h
    simpa only [map_mul, map_one, map_ofNat] using hm
  have hs : nullTotalSecond (K := K) (ι := ι) = nullTotalFirst-2*X := by
    unfold nullTotalFirst nullTotalSecond
    ring
  rw [nullTotalIdeal, hs]
  exact span_pair_linear_difference _ _ _ _ hc

/-- The null-total two-particle scheme is integral on this adapted chart. -/
theorem null_total_isPrime : (nullTotalIdeal (K := K) (ι := ι)).IsPrime := by
  rw [null_total_ideal_elimination]
  have h := LinearElimination.prime_span_pair
    (0 : MvPolynomial (QuadricCut.Var ι Unit) K) (nullTotalFirst (K := K) (ι := ι))
    (by simpa [nullTotalFirst] using (QuadricCut.span_splitQuadric_isPrime
      (K := K) (ι := ι) (κ := Unit) 0))
  simpa using h

variable {κ : Type*}

def nonNullTotalFirst : Polynomial (MvPolynomial (QuadricCut.Var ι κ) K) :=
  X^2+C (QuadricCut.splitQuadric 0)

def nonNullTotalSecond (a : K) : Polynomial (MvPolynomial (QuadricCut.Var ι κ) K) :=
  (2*C (MvPolynomial.C a)-X)^2+C (QuadricCut.splitQuadric 0)

def nonNullTotalIdeal (a : K) : Ideal (Polynomial (MvPolynomial (QuadricCut.Var ι κ) K)) :=
  Ideal.span {nonNullTotalFirst,nonNullTotalSecond a}

omit [Nonempty ι] in
theorem nonnull_total_ideal_elimination (a : K) (ha : a ≠ 0) :
    nonNullTotalIdeal (ι := ι) (κ := κ) a =
      Ideal.span ({X-C (MvPolynomial.C a),nonNullTotalFirst} :
        Set (Polynomial (MvPolynomial (QuadricCut.Var ι κ) K))) := by
  have hc : (4*C (MvPolynomial.C a) : Polynomial (MvPolynomial (QuadricCut.Var ι κ) K))*
      C (MvPolynomial.C ((4*a)⁻¹))=1 := by
    have h : (4*a)*(4*a)⁻¹=1 := mul_inv_cancel₀ (mul_ne_zero (by norm_num) ha)
    have hm := congrArg (fun x : K => (C (MvPolynomial.C x) :
      Polynomial (MvPolynomial (QuadricCut.Var ι κ) K))) h
    simpa only [map_mul, map_one, map_ofNat] using hm
  have hs : nonNullTotalSecond (ι := ι) (κ := κ) a =
      nonNullTotalFirst-4*C (MvPolynomial.C a)*(X-C (MvPolynomial.C a)) := by
    unfold nonNullTotalFirst nonNullTotalSecond
    ring
  rw [nonNullTotalIdeal, hs]
  exact span_pair_linear_difference _ _ _ _ hc

omit [CharZero K] [Nonempty ι] in
theorem nonnull_evaluated_quadric (a : K) :
    (nonNullTotalFirst (ι := ι) (κ := κ) (K := K)).eval (MvPolynomial.C a) =
      QuadricCut.splitQuadric (a^2) := by
  simp only [nonNullTotalFirst, eval_add, eval_pow, eval_X, eval_C]
  simp only [QuadricCut.splitQuadric_eq, map_zero, map_pow]
  ring

/-- The non-null-total scheme is integral, including its affine constant term. -/
theorem nonnull_total_isPrime (a : K) (ha : a ≠ 0) :
    (nonNullTotalIdeal (ι := ι) (κ := κ) a).IsPrime := by
  rw [nonnull_total_ideal_elimination a ha]
  apply LinearElimination.prime_span_pair
  rw [nonnull_evaluated_quadric]
  exact QuadricCut.span_splitQuadric_isPrime (a^2)

omit [CharZero K] in
/-- At zero total momentum the two equations coincide, leaving the null cone.
Its dimension differs from the nonzero-total fiber; primeness still holds. -/
theorem zero_total_isPrime :
    (Ideal.span ({QuadricCut.splitQuadric (ι := ι) (κ := κ) (0:K),
      QuadricCut.splitQuadric 0} : Set (MvPolynomial (QuadricCut.Var ι κ) K))).IsPrime := by
  simpa using (QuadricCut.span_splitQuadric_isPrime (K := K) (ι := ι) (κ := κ) 0)

end

end YMEYM.TwoMomentumCut
