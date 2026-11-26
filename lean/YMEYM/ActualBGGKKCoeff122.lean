import YMEYM.ActualBGGKK122

/-! Coefficient extraction for the actual finite generalized KK relation. -/
set_option autoImplicit false

namespace YMEYM.ActualBGGKK122

open Polynomial TruncatedPhase095 DiskPeriodBG BraidedPhaseDictionary111
open DiskAmputatedWard110 BraidedShuffleCoefficient102

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
local instance propDecidableCoeff122 (p : Prop) : Decidable p := Classical.propDecidable p

theorem q3_add (u v : K) : q3 K (u + v) = q3 K u * q3 K v := by
  have h := congrArg (reduce K) (q4_add K u v)
  simpa only [map_mul, reduce_q4_eq_q3] using h

omit [CharZero K] in
/-- Equality modulo `X³` retains the literal coefficient of `X²`. -/
theorem coeff_two_of_quotient_eq {P Q : K[X]}
    (h : (Ideal.Quotient.mk (I3 K)) P =
      (Ideal.Quotient.mk (I3 K)) Q) :
    P.coeff 2 = Q.coeff 2 := by
  have hm : P - Q ∈ I3 K := Ideal.Quotient.eq.mp h
  have hd : (Polynomial.X : K[X]) ^ 3 ∣ P - Q :=
    Ideal.mem_span_singleton.mp hm
  have hz := (Polynomial.X_pow_dvd_iff.mp hd) 2 (by omega)
  simpa only [Polynomial.coeff_sub, sub_eq_zero] using hz

omit [CharZero K] in
theorem coeff_two_normal (u v w : K) :
    (Polynomial.C u + Polynomial.C v * Polynomial.X +
      Polynomial.C w * Polynomial.X ^ 2).coeff 2 = w := by
  simp

theorem coeff_two_phase_actual (p u v : K) :
    (q3Poly K p *
      (Polynomial.C u - Polynomial.X ^ 2 * Polynomial.C (v / 6))).coeff 2 =
      p ^ 2 * u / 2 - v / 6 := by
  have hrewrite : q3Poly K p *
      (Polynomial.C u - Polynomial.X ^ 2 * Polynomial.C (v / 6)) =
      q3Poly K p * Polynomial.C u -
        (q3Poly K p * Polynomial.X ^ 2) * Polynomial.C (v / 6) := by ring
  rw [hrewrite, Polynomial.coeff_sub, Polynomial.coeff_mul_C,
    Polynomial.coeff_mul_C]
  have hp2 : (q3Poly K p).coeff 2 = p ^ 2 / 2 := by
    simp [q3Poly, Polynomial.coeff_one]
  have h0 : (q3Poly K p * Polynomial.X ^ 2).coeff 2 = 1 := by
    rw [show (2 : ℕ) = 0 + 2 by omega, Polynomial.coeff_mul_X_pow]
    simp [q3Poly, Polynomial.coeff_one]
  rw [hp2, h0]
  ring

omit [CharZero K] in
theorem coeff_two_list_sum {α : Type*} (xs : List α) (F : α → K[X]) :
    ((xs.map F).sum).coeff 2 = (xs.map fun x => (F x).coeff 2).sum := by
  induction xs with
  | nil => simp
  | cons x ys ih => simp [ih]

def actualPoly (u v : K) : K[X] :=
  Polynomial.C u - Polynomial.X ^ 2 * Polynomial.C (v / 6)

def phaseActualPoly (p u v : K) : K[X] :=
  q3Poly K p * actualPoly u v

omit [CharZero K] in
theorem map_actualPoly (u v : K) :
    (Ideal.Quotient.mk (I3 K)) (actualPoly u v) =
      const3 K u - z3 K ^ 2 * const3 K (v / 6) := by
  simp only [actualPoly, map_sub, map_mul, map_pow]
  rfl

omit [CharZero K] in
theorem map_phaseActualPoly (p u v : K) :
    (Ideal.Quotient.mk (I3 K)) (phaseActualPoly p u v) =
      q3 K p * (const3 K u - z3 K ^ 2 * const3 K (v / 6)) := by
  rw [phaseActualPoly, map_mul, map_actualPoly]
  rfl

omit [CharZero K] in
theorem coeff_two_actualPoly (u v : K) :
    (actualPoly u v).coeff 2 = -(v / 6) := by
  simp [actualPoly]

theorem coeff_two_phaseActualPoly (p u v : K) :
    (phaseActualPoly p u v).coeff 2 = p ^ 2 * u / 2 - v / 6 := by
  exact coeff_two_phase_actual p u v

omit [CharZero K] in
theorem map_poly_list_sum {α : Type*} (xs : List α) (F : α → K[X]) :
    (Ideal.Quotient.mk (I3 K)) ((xs.map F).sum) =
      (xs.map fun x => (Ideal.Quotient.mk (I3 K)) (F x)).sum := by
  induction xs with
  | nil => simp
  | cons x ys ih => simp [ih]

omit [CharZero K] in
theorem map_neg_one_pow (n : ℕ) :
    (Ideal.Quotient.mk (I3 K)) (Polynomial.C ((-1 : K) ^ n)) =
      (-1 : R3 K) ^ n := by
  simp only [map_pow, map_neg, map_one]

/-- The literal degree-two coefficient of the finite generalized KK row.
This is a generic quotient-ring extraction lemma; the physical hypotheses
enter only when the actual 029 row is supplied below. -/
theorem finite_gkk_second_coefficient {α : Type*} (n : ℕ) (xs : List α)
    (p u v : α → K) (u₀ v₀ : K)
    (h : const3 K u₀ - z3 K ^ 2 * const3 K (v₀ / 6) =
      (-1 : R3 K) ^ n *
        (xs.map fun x => q3 K (p x) *
          (const3 K (u x) - z3 K ^ 2 * const3 K (v x / 6))).sum) :
    v₀ = (-1 : K) ^ n *
      (xs.map fun x => v x - 3 * (p x) ^ 2 * u x).sum := by
  let P := actualPoly u₀ v₀
  let Q := Polynomial.C ((-1 : K) ^ n) *
    (xs.map fun x => phaseActualPoly (p x) (u x) (v x)).sum
  have hq : (Ideal.Quotient.mk (I3 K)) P =
      (Ideal.Quotient.mk (I3 K)) Q := by
    calc
      (Ideal.Quotient.mk (I3 K)) P =
          const3 K u₀ - z3 K ^ 2 * const3 K (v₀ / 6) :=
        map_actualPoly u₀ v₀
      _ = _ := h
      _ = (Ideal.Quotient.mk (I3 K)) Q := by
        simp only [Q, map_mul, map_poly_list_sum,
          map_phaseActualPoly, map_neg_one_pow]
  have hc := coeff_two_of_quotient_eq hq
  have heq : -(v₀ / 6) = (-1 : K) ^ n *
      (xs.map fun x => p x ^ 2 * u x / 2 - v x / 6).sum := by
    simpa only [P, Q, coeff_two_actualPoly,
      Polynomial.coeff_C_mul, coeff_two_list_sum,
      List.map_map, Function.comp_def, coeff_two_phaseActualPoly] using hc
  have hs (ys : List α) :
      (ys.map fun x => p x ^ 2 * u x / 2 - v x / 6).sum =
        -((ys.map fun x => v x - 3 * p x ^ 2 * u x).sum) / 6 := by
    induction ys with
    | nil => simp
    | cons x zs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        ring
  rw [hs xs] at heq
  have h6 : (6 : K) ≠ 0 := by norm_num
  field_simp at heq
  linear_combination -heq

/-- The literal `z²` coefficient of generalized KK for the actual 029
amputated BG numerator. No abstract Ward premise occurs in this theorem.
The coefficient 3 follows from the `-N₂/6` definition and the `q3` square
term; all sums are finite positional permutation/shuffle sums. -/
theorem actual_BG_N2_generalized_KK (s : ℕ → ℕ → K) (a : ℕ)
    (B L U V : List ℕ) (hL : L.Nodup) (ha : a ∈ L)
    (haway : YMEYM.DiskLeadingInsertion.Regular s (L.erase a))
    (hproper : YMEYM.DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0)
    (hword : (U ++ [a] ++ V).Perm L) :
    (numer s (U ++ [a] ++ V) B).2 =
      (-1 : K) ^ V.length *
        (((L.erase a).permutations'.filter fun P =>
            IsListShuffle U V.reverse P).map fun P =>
          (numer s (P ++ [a]) B).2 -
            3 * ((V.map (sp s a)).sum + inversionExponent s P U V) ^ 2 *
              (numer s (P ++ [a]) B).1).sum := by
  let xs := (L.erase a).permutations'.filter fun P =>
    IsListShuffle U V.reverse P
  let w : K := (V.map (sp s a)).sum
  let F : List ℕ → R3 K := fun P =>
    const3 K (numer s (P ++ [a]) B).1 -
      z3 K ^ 2 * const3 K ((numer s (P ++ [a]) B).2 / 6)
  have hsum (ys : List (List ℕ)) :
      q3 K w * (ys.map fun P => q3 K (inversionExponent s P U V) * F P).sum =
      (ys.map fun P => q3 K (w + inversionExponent s P U V) * F P).sum := by
    induction ys with
    | nil => simp
    | cons P Ps ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        rw [ih, q3_add]
        ring
  have hR3 := actual_BG_generalized_KK_explicit s a B L U V
    hL ha haway hproper hroot hword
  have hR3' :
      const3 K (numer s (U ++ [a] ++ V) B).1 -
        z3 K ^ 2 * const3 K ((numer s (U ++ [a] ++ V) B).2 / 6) =
      (-1 : R3 K) ^ V.length *
        (xs.map fun P => q3 K (w + inversionExponent s P U V) * F P).sum := by
    calc
      _ = ((-1 : R3 K) ^ V.length * q3 K w) *
          (xs.map fun P => q3 K (inversionExponent s P U V) * F P).sum := by
            simpa only [xs, w, F] using hR3
      _ = (-1 : R3 K) ^ V.length *
          (q3 K w * (xs.map fun P =>
            q3 K (inversionExponent s P U V) * F P).sum) := by ring
      _ = _ := by rw [hsum]
  have hc := finite_gkk_second_coefficient V.length xs
    (fun P => w + inversionExponent s P U V)
    (fun P => (numer s (P ++ [a]) B).1)
    (fun P => (numer s (P ++ [a]) B).2)
    (numer s (U ++ [a] ++ V) B).1
    (numer s (U ++ [a] ++ V) B).2 hR3'
  simpa only [xs, w] using hc

omit [CharZero K] in
/-- If the two BG words order the same distinct labels, proper regularity of
the fixed second word supplies the away-from-anchor KLT domain required by
109. The whole-word mass is not used and may be zero. -/
theorem regular_erased_of_proper_perm (s : ℕ → ℕ → K) (a : ℕ)
    (B L : List ℕ) (hBL : B.Perm L) (ha : a ∈ L)
    (hproper : YMEYM.DiskAmputatedSine085.ProperRegular s B) :
    YMEYM.DiskLeadingInsertion.Regular s (L.erase a) := by
  have haB : a ∈ B := hBL.mem_iff.mpr ha
  have hsub : (B.erase a).Sublist B := List.erase_sublist
  have hlen : (B.erase a).length < B.length := by
    have hn : B ≠ [] := by intro he; subst B; simp at haB
    have hpos := List.length_pos_iff.mpr hn
    rw [List.length_erase_of_mem haB]
    omega
  have hrB : YMEYM.DiskLeadingInsertion.Regular s (B.erase a) :=
    hproper (B.erase a) hsub hlen
  have hperm : (L.erase a).Perm (B.erase a) := (hBL.erase a).symm
  exact YMEYM.BraidedLastLetter109.regular_of_subpermRegular
    s (B.erase a) (L.erase a)
    (YMEYM.BraidedLastLetter109.subpermRegular_of_regular s (B.erase a) hrB)
    hperm.subperm

/-- Physical-order specialization: the second BG word is a permutation of
the first-label set. Proper subchannels and the zero root are the only
regularity/mass hypotheses; no full-root division is performed. -/
theorem actual_BG_N2_generalized_KK_proper (s : ℕ → ℕ → K) (a : ℕ)
    (B L U V : List ℕ) (hL : L.Nodup) (ha : a ∈ L)
    (hBL : B.Perm L)
    (hproper : YMEYM.DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0)
    (hword : (U ++ [a] ++ V).Perm L) :
    (numer s (U ++ [a] ++ V) B).2 =
      (-1 : K) ^ V.length *
        (((L.erase a).permutations'.filter fun P =>
            IsListShuffle U V.reverse P).map fun P =>
          (numer s (P ++ [a]) B).2 -
            3 * ((V.map (sp s a)).sum + inversionExponent s P U V) ^ 2 *
              (numer s (P ++ [a]) B).1).sum := by
  exact actual_BG_N2_generalized_KK s a B L U V hL ha
    (regular_erased_of_proper_perm s a B L hBL ha hproper)
    hproper hroot hword

end
end YMEYM.ActualBGGKK122
