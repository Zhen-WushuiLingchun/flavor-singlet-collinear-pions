import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic

/-!
# Equal-split double-soft operators in arbitrary dimension

The rational operators are those of paper v1.14, `eq:double-soft-leading`
and `eq:double-soft-subleading`. Their equal-null cancellation and the exact
propagator factor are proved here. The theorem that these are the first two
terms of the NLSM amplitude is a separate physical input, not encoded as a
definition of an amplitude. Denominator hypotheses specify the regular locus.
-/

namespace YMEYM.DoubleSoftAlgebra

noncomputable section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def denominator (g : LinearMap.BilinForm K V) (k a b : V) : K :=
  g k (a+b) + g a b

def leading (g : LinearMap.BilinForm K V) (L R a b : V) : K :=
  ((g L (a-b) + g a b)/denominator g L a b +
   (g R (b-a) + g a b)/denominator g R a b)/2

omit [CharZero K] in
theorem leading_equal_null (g : LinearMap.BilinForm K V) (L R Q : V) (s : K)
    (hQ : g Q Q = 0)
    (_hL : denominator g L (s • Q) (s • Q) ≠ 0)
    (_hR : denominator g R (s • Q) (s • Q) ≠ 0) :
    leading g L R (s • Q) (s • Q) = 0 := by
  simp [leading, map_smul, hQ, smul_eq_mul]

def angular {ι : Type*} [Fintype ι] (a b : ι → K) (J : ι → ι → K) : K :=
  ∑ i, ∑ j, a i * b j * J i j

/-- The antisymmetric contraction vanishes for any finite number of components. -/
theorem angular_equal_zero {ι : Type*} [Fintype ι]
    (q : ι → K) (J : ι → ι → K) (hJ : ∀ i j, J i j = -J j i) :
    angular q q J = 0 := by
  have h : angular q q J = -angular q q J := by
    unfold angular
    calc
      (∑ i, ∑ j, q i * q j * J i j) = ∑ j, ∑ i, q i * q j * J i j :=
        Finset.sum_comm
      _ = ∑ i, ∑ j, -(q i * q j * J i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hJ j i]
        ring
      _ = -(∑ i, ∑ j, q i * q j * J i j) := by simp
  have ht : (2 : K) * angular q q J = 0 := by linear_combination h
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

def subleading {ι : Type*} [Fintype ι]
    (a b : ι → K) (JL JR : ι → ι → K) (dL dR : K) : K :=
  angular a b JL / dL + angular b a JR / dR

theorem subleading_equal_zero {ι : Type*} [Fintype ι]
    (q : ι → K) (JL JR : ι → ι → K) (dL dR : K)
    (hL : ∀ i j, JL i j = -JL j i) (hR : ∀ i j, JR i j = -JR j i)
    (_hdL : dL ≠ 0) (_hdR : dR ≠ 0) :
    subleading q q JL JR dL dR = 0 := by
  simp [subleading, angular_equal_zero q JL hL, angular_equal_zero q JR hR]

omit [CharZero K] in
/-- This is the actual bilinear denominator before any soft expansion. -/
theorem soft_propagator_factor (g : LinearMap.BilinForm K V)
    (hsym : ∀ u v, g u v = g v u) (k p q : V) (e : K)
    (hk : g k k = 0) (hp : g p p = 0) (hq : g q q = 0) :
    g (k + e • (p+q)) (k + e • (p+q)) =
      e * (2*g k (p+q) + 2*e*g p q) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [hk, hp, hq, hsym p k, hsym q k, hsym q p]
  ring

omit [CharZero K] in
theorem equal_split_propagator (g : LinearMap.BilinForm K V)
    (hsym : ∀ u v, g u v = g v u) (k Q : V) (e : K)
    (hk : g k k = 0) (hQ : g Q Q = 0) :
    g (k + e • Q) (k + e • Q) = e * (2*g k Q) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [hk, hQ, hsym Q k]
  ring

end

end YMEYM.DoubleSoftAlgebra
