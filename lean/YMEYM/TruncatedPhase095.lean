import Mathlib

/-! Finite characteristic-zero phase algebra in `K[X]/(X^4)` and `K[X]/(X^3)`. -/
set_option autoImplicit false

namespace YMEYM.TruncatedPhase095

noncomputable section
open Polynomial

variable (K : Type*) [Field K] [CharZero K]

def I4 : Ideal K[X] := Ideal.span {(Polynomial.X : K[X]) ^ 4}
def I3 : Ideal K[X] := Ideal.span {(Polynomial.X : K[X]) ^ 3}

abbrev R4 := K[X] ⧸ I4 K
abbrev R3 := K[X] ⧸ I3 K

def z4 : R4 K := (Ideal.Quotient.mk (I4 K)) Polynomial.X
def z3 : R3 K := (Ideal.Quotient.mk (I3 K)) Polynomial.X
def const4 (w : K) : R4 K := (Ideal.Quotient.mk (I4 K)) (Polynomial.C w)
def const3 (w : K) : R3 K := (Ideal.Quotient.mk (I3 K)) (Polynomial.C w)

omit [CharZero K] in
theorem z4_pow_four : z4 K ^ 4 = 0 := by
  change ((Ideal.Quotient.mk (I4 K)) Polynomial.X) ^ 4 = 0
  rw [← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton _)

omit [CharZero K] in
theorem z3_pow_three : z3 K ^ 3 = 0 := by
  change ((Ideal.Quotient.mk (I3 K)) Polynomial.X) ^ 3 = 0
  rw [← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton _)

def qPoly (w : K) : K[X] :=
  1 + Polynomial.C w * Polynomial.X +
    Polynomial.C (w ^ 2 / 2) * Polynomial.X ^ 2 +
    Polynomial.C (w ^ 3 / 6) * Polynomial.X ^ 3

def q3Poly (w : K) : K[X] :=
  1 + Polynomial.C w * Polynomial.X +
    Polynomial.C (w ^ 2 / 2) * Polynomial.X ^ 2

def cPoly (w : K) : K[X] :=
  1 + Polynomial.C (w ^ 2 / 2) * Polynomial.X ^ 2

def sPoly (w : K) : K[X] :=
  Polynomial.C w + Polynomial.C (w ^ 3 / 6) * Polynomial.X ^ 2

def q4 (w : K) : R4 K := Ideal.Quotient.mk (I4 K) (qPoly K w)
def q3 (w : K) : R3 K := Ideal.Quotient.mk (I3 K) (q3Poly K w)
def C3 (w : K) : R3 K := Ideal.Quotient.mk (I3 K) (cPoly K w)
def S3 (w : K) : R3 K := Ideal.Quotient.mk (I3 K) (sPoly K w)

omit [CharZero K] in
theorem q4_expansion (w : K) :
    q4 K w = 1 + const4 K w * z4 K +
      const4 K (w ^ 2 / 2) * z4 K ^ 2 +
      const4 K (w ^ 3 / 6) * z4 K ^ 3 := by
  simp only [q4, qPoly, const4, z4, map_add, map_mul, map_pow, map_one]

omit [CharZero K] in
theorem C3_expansion (w : K) :
    C3 K w = 1 + const3 K (w ^ 2 / 2) * z3 K ^ 2 := by
  simp only [C3, cPoly, const3, z3, map_add, map_mul, map_pow, map_one]

omit [CharZero K] in
theorem S3_expansion (w : K) :
    S3 K w = const3 K w + const3 K (w ^ 3 / 6) * z3 K ^ 2 := by
  simp only [S3, sPoly, const3, z3, map_add, map_mul, map_pow]

omit [CharZero K] in
theorem I4_le_I3 : I4 K ≤ I3 K := by
  apply Ideal.span_le.mpr
  intro x hx
  simp only [Set.mem_singleton_iff] at hx
  subst x
  apply Ideal.mem_span_singleton.mpr
  refine ⟨Polynomial.X, ?_⟩
  ring

def reduce : R4 K →+* R3 K := Ideal.Quotient.factor (I4_le_I3 K)

omit [CharZero K] in
theorem reduce_z : reduce K (z4 K) = z3 K :=
  Ideal.Quotient.factor_mk (I4_le_I3 K) Polynomial.X

omit [CharZero K] in
theorem reduce_const (w : K) : reduce K (const4 K w) = const3 K w :=
  Ideal.Quotient.factor_mk (I4_le_I3 K) (Polynomial.C w)

theorem qPoly_add_sub_mul (u v : K) :
    qPoly K (u + v) - qPoly K u * qPoly K v =
      (Polynomial.X : K[X]) ^ 4 *
        -((Polynomial.C u * Polynomial.C (v ^ 3 / 6) +
          Polynomial.C (u ^ 2 / 2) * Polynomial.C (v ^ 2 / 2) +
          Polynomial.C (u ^ 3 / 6) * Polynomial.C v) +
         Polynomial.X * (Polynomial.C (u ^ 2 / 2) * Polynomial.C (v ^ 3 / 6) +
           Polynomial.C (u ^ 3 / 6) * Polynomial.C (v ^ 2 / 2)) +
         Polynomial.X ^ 2 * (Polynomial.C (u ^ 3 / 6) * Polynomial.C (v ^ 3 / 6))) := by
  have h2 : (u + v) ^ 2 / 2 = u ^ 2 / 2 + u * v + v ^ 2 / 2 := by ring
  have h3 : (u + v) ^ 3 / 6 =
      u ^ 3 / 6 + u ^ 2 * v / 2 + u * v ^ 2 / 2 + v ^ 3 / 6 := by ring
  have hu : u ^ 2 * v / 2 = (u ^ 2 / 2) * v := by ring
  have hv : u * v ^ 2 / 2 = u * (v ^ 2 / 2) := by ring
  simp only [qPoly, h2, h3, hu, hv]
  simp only [map_add, map_mul]
  ring

theorem q4_add (u v : K) : q4 K (u + v) = q4 K u * q4 K v := by
  change (Ideal.Quotient.mk (I4 K)) (qPoly K (u + v)) =
    (Ideal.Quotient.mk (I4 K)) (qPoly K u * qPoly K v)
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  rw [qPoly_add_sub_mul]
  exact dvd_mul_right _ _

omit [CharZero K] in
theorem q4_zero : q4 K 0 = 1 := by
  simp [q4, qPoly]

theorem q4_neg_mul (w : K) : q4 K w * q4 K (-w) = 1 := by
  simpa [q4_zero] using q4_add K w (-w) |>.symm

theorem q4_neg_mul_rev (w : K) : q4 K (-w) * q4 K w = 1 := by
  rw [mul_comm]
  exact q4_neg_mul K w

theorem q4_isUnit (w : K) : IsUnit (q4 K w) := by
  apply isUnit_iff_exists_inv.mpr
  exact ⟨q4 K (-w), q4_neg_mul K w⟩

omit [CharZero K] in
theorem reduce_q4 (w : K) : reduce K (q4 K w) =
    (Ideal.Quotient.mk (I3 K)) (qPoly K w) := by
  exact Ideal.Quotient.factor_mk (I4_le_I3 K) (qPoly K w)

omit [CharZero K] in
theorem reduce_q4_eq_q3 (w : K) : reduce K (q4 K w) = q3 K w := by
  rw [reduce_q4]
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  change (Polynomial.X : K[X]) ^ 3 ∣ qPoly K w - q3Poly K w
  have h : qPoly K w - q3Poly K w =
      (Polynomial.X : K[X]) ^ 3 * Polynomial.C (w ^ 3 / 6) := by
    simp only [qPoly, q3Poly]
    ring
  rw [h]
  exact dvd_mul_right _ _

theorem qPoly_even_sum (w : K) :
    qPoly K w + qPoly K (-w) = Polynomial.C (2 : K) * cPoly K w := by
  have h2 : (-w) ^ 2 / 2 = w ^ 2 / 2 := by ring
  have h3 : (-w) ^ 3 / 6 = -(w ^ 3 / 6) := by ring
  simp only [qPoly, cPoly, h2, h3, map_neg, map_ofNat]
  ring

theorem qPoly_odd_diff (w : K) :
    qPoly K w - qPoly K (-w) =
      Polynomial.C (2 : K) * Polynomial.X * sPoly K w := by
  have h2 : (-w) ^ 2 / 2 = w ^ 2 / 2 := by ring
  have h3 : (-w) ^ 3 / 6 = -(w ^ 3 / 6) := by ring
  simp only [qPoly, sPoly, h2, h3, map_neg, map_ofNat]
  ring

def cInvPoly (w : K) : K[X] :=
  1 - Polynomial.C (w ^ 2 / 2) * Polynomial.X ^ 2

omit [CharZero K] in
theorem cPoly_mul_cInvPoly (w : K) :
    cPoly K w * cInvPoly K w - 1 =
      (Polynomial.X : K[X]) ^ 3 *
        (-Polynomial.X * Polynomial.C (w ^ 2 / 2) ^ 2) := by
  simp only [cPoly, cInvPoly]
  ring

omit [CharZero K] in
theorem C3_mul_inv (w : K) :
    C3 K w * (Ideal.Quotient.mk (I3 K)) (cInvPoly K w) = 1 := by
  change (Ideal.Quotient.mk (I3 K)) (cPoly K w * cInvPoly K w) =
    (Ideal.Quotient.mk (I3 K)) 1
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  rw [cPoly_mul_cInvPoly]
  exact dvd_mul_right _ _

omit [CharZero K] in
theorem C3_isUnit (w : K) : IsUnit (C3 K w) := by
  apply isUnit_iff_exists_inv.mpr
  exact ⟨(Ideal.Quotient.mk (I3 K)) (cInvPoly K w), C3_mul_inv K w⟩

theorem sPoly_sub_identity (d p : K) :
    sPoly K (d - p) - (sPoly K d * cPoly K p - cPoly K d * sPoly K p) =
      (Polynomial.X : K[X]) ^ 4 *
        (Polynomial.C (d ^ 2 / 2) * Polynomial.C (p ^ 3 / 6) -
         Polynomial.C (d ^ 3 / 6) * Polynomial.C (p ^ 2 / 2)) := by
  have hc : (d - p) ^ 3 / 6 =
      d ^ 3 / 6 - (d ^ 2 / 2) * p + d * (p ^ 2 / 2) - p ^ 3 / 6 := by ring
  simp only [sPoly, cPoly, hc]
  simp only [map_sub, map_add, map_mul]
  ring

theorem S3_sub (d p : K) :
    S3 K (d - p) = S3 K d * C3 K p - C3 K d * S3 K p := by
  change (Ideal.Quotient.mk (I3 K)) (sPoly K (d - p)) =
    (Ideal.Quotient.mk (I3 K))
      (sPoly K d * cPoly K p - cPoly K d * sPoly K p)
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  rw [sPoly_sub_identity]
  refine ⟨Polynomial.X *
    (Polynomial.C (d ^ 2 / 2) * Polynomial.C (p ^ 3 / 6) -
     Polynomial.C (d ^ 3 / 6) * Polynomial.C (p ^ 2 / 2)), ?_⟩
  ring

theorem two_cancel_I4 {P : K[X]}
    (h : Polynomial.C (2 : K) * P ∈ I4 K) : P ∈ I4 K := by
  have hhalf : Polynomial.C (1 / 2 : K) * Polynomial.C (2 : K) = 1 := by
    rw [← Polynomial.C_mul]
    norm_num
  have h' := Ideal.mul_mem_left (I4 K) (Polynomial.C (1 / 2 : K)) h
  simpa only [← mul_assoc, hhalf, one_mul] using h'

omit [CharZero K] in
theorem X_mul_zero_descends (P : K[X])
    (h : (Ideal.Quotient.mk (I4 K)) (Polynomial.X * P) = 0) :
    (Ideal.Quotient.mk (I3 K)) P = 0 := by
  have hdiv4 : (Polynomial.X : K[X]) ^ 4 ∣ Polynomial.X * P :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hdiv3 : (Polynomial.X : K[X]) ^ 3 ∣ P := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro d hd
    have hcoeff := (Polynomial.X_pow_dvd_iff.mp hdiv4) (d + 1) (by omega)
    simpa only [Polynomial.coeff_X_mul] using hcoeff
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr hdiv3

/-- The even phase equation loses no order. The odd phase equation loses exactly
one coefficient: cancellation is performed in the polynomial domain before
passing from `X^4` to `X^3`, never by inverting the nilpotent quotient class. -/
theorem paired_phase_sums_imply_CS3
    {J : Type*} [Fintype J] (p : J → K) (F : J → R4 K)
    (hplus : (∑ j, q4 K (p j) * F j) = 0)
    (hminus : (∑ j, q4 K (-(p j)) * F j) = 0) :
    (∑ j, C3 K (p j) * reduce K (F j) = 0) ∧
    (∑ j, S3 K (p j) * reduce K (F j) = 0) := by
  classical
  let P : J → K[X] := fun j =>
    Classical.choose (Ideal.Quotient.mk_surjective (F j))
  have hP (j : J) : (Ideal.Quotient.mk (I4 K)) (P j) = F j :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective (F j))
  let A : K[X] := ∑ j, qPoly K (p j) * P j
  let B : K[X] := ∑ j, qPoly K (-(p j)) * P j
  let Tc : K[X] := ∑ j, cPoly K (p j) * P j
  let Ts : K[X] := ∑ j, sPoly K (p j) * P j
  have hA : (Ideal.Quotient.mk (I4 K)) A = 0 := by
    calc
      (Ideal.Quotient.mk (I4 K)) A = ∑ j, q4 K (p j) * F j := by
        simp [A, q4, hP]
      _ = 0 := hplus
  have hB : (Ideal.Quotient.mk (I4 K)) B = 0 := by
    calc
      (Ideal.Quotient.mk (I4 K)) B = ∑ j, q4 K (-(p j)) * F j := by
        simp [B, q4, hP]
      _ = 0 := hminus
  have hcosAlg : A + B = Polynomial.C (2 : K) * Tc := by
    dsimp [A, B, Tc]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← add_mul, qPoly_even_sum]
    ring
  have hsinAlg : A - B = Polynomial.C (2 : K) * Polynomial.X * Ts := by
    dsimp [A, B, Ts]
    rw [← Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← sub_mul, qPoly_odd_diff]
    ring
  have hAmem : A ∈ I4 K := Ideal.Quotient.eq_zero_iff_mem.mp hA
  have hBmem : B ∈ I4 K := Ideal.Quotient.eq_zero_iff_mem.mp hB
  have hTcmem : Tc ∈ I4 K := by
    apply two_cancel_I4 K
    rw [← hcosAlg]
    exact Ideal.add_mem _ hAmem hBmem
  have hXTsmem : Polynomial.X * Ts ∈ I4 K := by
    apply two_cancel_I4 K
    rw [← mul_assoc, ← hsinAlg]
    exact Ideal.sub_mem _ hAmem hBmem
  have hTs3 : (Ideal.Quotient.mk (I3 K)) Ts = 0 :=
    X_mul_zero_descends K Ts (Ideal.Quotient.eq_zero_iff_mem.mpr hXTsmem)
  have hTc3 : (Ideal.Quotient.mk (I3 K)) Tc = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((I4_le_I3 K) hTcmem)
  constructor
  · calc
      ∑ j, C3 K (p j) * reduce K (F j) =
          (Ideal.Quotient.mk (I3 K)) Tc := by
            simp [Tc, C3, ← hP, reduce, Ideal.Quotient.factor_mk]
      _ = 0 := hTc3
  · calc
      ∑ j, S3 K (p j) * reduce K (F j) =
          (Ideal.Quotient.mk (I3 K)) Ts := by
            simp [Ts, S3, ← hP, reduce, Ideal.Quotient.factor_mk]
      _ = 0 := hTs3

end
end YMEYM.TruncatedPhase095
