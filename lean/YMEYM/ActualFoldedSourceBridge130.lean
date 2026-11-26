import YMEYM.ActualBGCoefficient128
import YMEYM.DiskAmputatedLeading105

/-! Component 130: the quotient bridge from the 128 polynomial representative
`foldedPoly` to the literal 126 folded source `actualFoldedR3Source`, the
low-order coefficient preservation modulo `X³`, the 105-derived leading-cut
zero, and the resulting `z²`/`ξ³` coefficient dictionary.

Scope: every statement is about the literal frozen objects of 095/105/110/
122/126/128. Nothing here identifies the canonical 029 `η/E` phase, suffix
support, fixed parity or the split-cut row; no paper statement is proved. -/
set_option autoImplicit false

namespace YMEYM.ActualFoldedSourceBridge130

open Polynomial TruncatedPhase095 ActualBGGKK122 ActualBGFolded126
open ActualBGCoefficient128 DiskPeriodBG DiskAmputatedWard110
open CayleyRowIdentity DiskAmputatedLeading105

variable {K : Type*} [Field K] [CharZero K]
noncomputable section

/-! ### A1. Quotient image of the polynomial representative -/

omit [CharZero K] in
/-- The `R3` image of the actual 110 numerator `actualF` is the quotient
class of the 122 polynomial `actualPoly`, for every word `W`. -/
theorem reduce_actualF_eq_mk_actualPoly (s : ℕ → ℕ → K) (B W : List ℕ) :
    reduce K (actualF s B W) =
      Ideal.Quotient.mk (I3 K)
        (actualPoly (numer s W B).1 (numer s W B).2) := by
  rw [map_actualPoly, actualF, map_sub, map_mul, map_pow, reduce_z,
    reduce_const, reduce_const]

omit [CharZero K] in
/-- Empty inserted word: `cuts [] = [([],[])]`, `prefixQ s a [] = 0` and
`sPoly K 0 = 0`, so the representative is the zero polynomial. -/
theorem foldedPoly_nil (s : ℕ → ℕ → K) (a : ℕ) (B : List ℕ) (L : K) :
    foldedPoly s a B [] L = 0 := by
  simp [foldedPoly, cuts_nil, prefixQ, sPoly]

omit [CharZero K] in
/-- Empty inserted word: `cuts1 [] = []`, so the literal 126 source is zero. -/
theorem actualFoldedR3Source_nil (s : ℕ → ℕ → K) (a : ℕ) (B : List ℕ)
    (L : K) : actualFoldedR3Source s a B [] L = 0 := by
  simp [actualFoldedR3Source, cuts1_nil]

omit [CharZero K] in
/-- One cut of the representative maps to the corresponding cut of the
normalized sine row in `R3`. -/
theorem mk_folded_cut (s : ℕ → ℕ → K) (a : ℕ) (B : List ℕ)
    (c : List ℕ × List ℕ) :
    Ideal.Quotient.mk (I3 K)
        (sPoly K (prefixQ s a c.1) *
          actualPoly (numer s (c.1 ++ [a] ++ c.2) B).1
            (numer s (c.1 ++ [a] ++ c.2) B).2) =
      S3 K (prefixQ s a c.1) *
        reduce K (actualF s B (c.1 ++ [a] ++ c.2)) := by
  rw [map_mul, reduce_actualF_eq_mk_actualPoly]
  rfl

/-- The quotient class of the 128 representative is the literal 126 folded
source, for every inserted word `I` including the empty word. The premises
are exactly those of 126 `actual_BG_folded_R3_zero`. The proof does not use
126 `actual_BG_folded_R3_zero` / `actual_BG_sine_R3_zero` for this row, but
the nonempty case inherits, through 128 `actualFoldedR3Source_factor_nonempty`
-> 126 `actual_BG_weightedT_eq` -> 122 `actual_BG_generalized_KK_R3` ->
122 `actual_BG_two_sign_Ward`, the 110 two-sign Ward identity, whose proof
uses 105 `cut_numer_zero_on_zero_root` and 085 `actual_amputated_sine_zero`. -/
theorem mk_foldedPoly_eq_actualFoldedR3Source (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K)
    (hI : I.Nodup) (haI : a ∉ I) (hB : B.Perm (I ++ [a]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    Ideal.Quotient.mk (I3 K) (foldedPoly s a B I L) =
      actualFoldedR3Source s a B I L := by
  by_cases hne : I = []
  · subst hne
    rw [foldedPoly_nil, actualFoldedR3Source_nil, map_zero]
  · rw [actualFoldedR3Source_factor_nonempty s a B I L hI haI hB hproper
      hroot hne, foldedPoly, map_mul, map_poly_list_sum]
    simp only [mk_folded_cut]
    rfl

/-! ### A2. Low-order coefficient preservation modulo `X³` -/

omit [CharZero K] in
/-- Equality modulo `X³` retains every coefficient of degree `< 3`
(generalizes 122 `coeff_two_of_quotient_eq`). -/
theorem coeff_of_quotient_eq_of_lt {P Q : K[X]}
    (h : Ideal.Quotient.mk (I3 K) P = Ideal.Quotient.mk (I3 K) Q)
    {n : ℕ} (hn : n < 3) : P.coeff n = Q.coeff n := by
  have hm : P - Q ∈ I3 K := Ideal.Quotient.eq.mp h
  have hd : (Polynomial.X : K[X]) ^ 3 ∣ P - Q :=
    Ideal.mem_span_singleton.mp hm
  have hz := (Polynomial.X_pow_dvd_iff.mp hd) n hn
  simpa only [Polynomial.coeff_sub, sub_eq_zero] using hz

/-- Any polynomial representative of the literal 126 folded source has the
same coefficients of degree `< 3` as the 128 representative `foldedPoly`. -/
theorem coeff_eq_foldedPoly_of_mk_eq (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K)
    (hI : I.Nodup) (haI : a ∉ I) (hB : B.Perm (I ++ [a]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) (P : K[X])
    (hP : Ideal.Quotient.mk (I3 K) P = actualFoldedR3Source s a B I L)
    {n : ℕ} (hn : n < 3) :
    P.coeff n = (foldedPoly s a B I L).coeff n :=
  coeff_of_quotient_eq_of_lt
    (hP.trans (mk_foldedPoly_eq_actualFoldedR3Source s a B I L hI haI hB
      hproper hroot).symm) hn

/-! ### A3. Leading Ward from 105 (no root division, no 126 zero) -/

omit [CharZero K] in
/-- `leadingCut` is literally the 105 cut row with the prefix mass written
in the `sp s i a` orientation and the word as `c.1 ++ a :: c.2`. -/
theorem leadingCut_eq_cut_numer (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) :
    leadingCut s a B I =
      ((cuts I).map fun p =>
        (p.1.map fun i => sp s i a).sum *
          (numer s (p.1 ++ a :: p.2) B).1).sum := by
  unfold leadingCut
  congr 1
  apply List.map_congr_left
  intro p _
  rw [prefixQ, prefix_mass_orientation s a p.1, List.append_assoc,
    List.singleton_append]

omit [CharZero K] in
/-- The leading cut row vanishes on the proper-regular zero-root domain,
from 105 `cut_numer_zero_on_zero_root`. Only `hproper` and `hroot` enter. -/
theorem leadingCut_zero (s : ℕ → ℕ → K) (a : ℕ) (B I : List ℕ)
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    leadingCut s a B I = 0 := by
  rw [leadingCut_eq_cut_numer]
  exact cut_numer_zero_on_zero_root s a B I hproper hroot

/-! ### A4. Coefficient dictionary with the leading correction removed -/

theorem coeff_zero_foldedPoly_zero_root (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K)
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    (foldedPoly s a B I L).coeff 0 = 0 := by
  rw [coeff_zero_foldedPoly, leadingCut_zero s a B I hproper hroot]

theorem coeff_one_foldedPoly_zero_root (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K)
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    (foldedPoly s a B I L).coeff 1 = 0 := by
  rw [coeff_one_foldedPoly, leadingCut_zero s a B I hproper hroot, mul_zero]

/-- The `z²` coefficient of the representative is minus the literal
normalized cubic cut row. No zero of the cubic row is used. -/
theorem coeff_two_foldedPoly_zero_root (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K)
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    (foldedPoly s a B I L).coeff 2 = -(actualFoldedCubicCoeff s a B I) := by
  rw [coeff_two_foldedPoly, leadingCut_zero s a B I hproper hroot, mul_zero,
    zero_sub]

/-! ### A5. Consistency cross-check through the quotient

This route uses A1 and 126 `actual_BG_folded_R3_zero`. The latter goes through
126 `actual_BG_sine_R3_zero`, i.e. 110 `actual_ward_plus/minus`, whose
`actual_four_coefficients` itself invokes 085 `actual_amputated_sine_zero`
(A1 reaches the same theorem through 122 `actual_BG_two_sign_Ward`).
Hence this is a consistency check between two proof routes, not a logically
independent derivation of the cubic zero. -/

/-- The representative has zero coefficients of degree `< 3`. -/
theorem foldedPoly_coeff_zero_of_lt (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K)
    (hI : I.Nodup) (haI : a ∉ I) (hB : B.Perm (I ++ [a]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) {n : ℕ} (hn : n < 3) :
    (foldedPoly s a B I L).coeff n = 0 := by
  have h : Ideal.Quotient.mk (I3 K) (foldedPoly s a B I L) =
      Ideal.Quotient.mk (I3 K) 0 := by
    rw [mk_foldedPoly_eq_actualFoldedR3Source s a B I L hI haI hB hproper
      hroot, actual_BG_folded_R3_zero s a B I L hI haI hB hproper hroot,
      map_zero]
  simpa only [Polynomial.coeff_zero] using coeff_of_quotient_eq_of_lt h hn

/-- The normalized cubic cut row vanishes, obtained from the `n = 2` case and
A4. Agrees with 126 `actualFoldedCubicCoeff_zero`. -/
theorem actualFoldedCubicCoeff_zero_of_quotient (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ)
    (hI : I.Nodup) (haI : a ∉ I) (hB : B.Perm (I ++ [a]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    actualFoldedCubicCoeff s a B I = 0 := by
  have h2 := foldedPoly_coeff_zero_of_lt s a B I 0 hI haI hB hproper hroot
    (n := 2) (by norm_num)
  rw [coeff_two_foldedPoly_zero_root s a B I 0 hproper hroot] at h2
  exact neg_eq_zero.mp h2

/-! ### A6. The `z = iξ` dictionary as polynomial algebra -/

omit [CharZero K] in
/-- For `i² = -1`, the `ξ³` coefficient of `ξ · P(iξ)` is `-[z²]P`. -/
theorem coeff_three_X_mul_comp (P : K[X]) (i : K) (hi : i ^ 2 = -1) :
    (X * P.comp (C i * X)).coeff 3 = -(P.coeff 2) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, coeff_X_mul, comp_C_mul_X_coeff, hi,
    mul_neg_one]

/-- The `ξ³` coefficient of `ξ · foldedPoly(iξ)` is the literal normalized
cubic cut row. Requires a square root of `-1` in `K`; uses only the
105-derived leading zero, not a zero of the cubic row. -/
theorem xi_cubic_coefficient (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K)
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) (i : K) (hi : i ^ 2 = -1) :
    (X * (foldedPoly s a B I L).comp (C i * X)).coeff 3 =
      actualFoldedCubicCoeff s a B I := by
  rw [coeff_three_X_mul_comp _ i hi,
    coeff_two_foldedPoly_zero_root s a B I L hproper hroot, neg_neg]

end
end YMEYM.ActualFoldedSourceBridge130
