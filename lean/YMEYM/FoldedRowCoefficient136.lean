import YMEYM.ActualFoldedSourceBridge130

/-! Literal signed shuffle coefficient of the actual 126 BG folded source.
The representative is taken before the generalized-KK telescope. It uses
the actual 029 numerators; no period-cut equation or canonical phase match
is an input. The final Ward zero retains the 126/110/085 dependency. -/
set_option autoImplicit false
namespace YMEYM.FoldedRowCoefficient136
open Polynomial TruncatedPhase095 ActualBGGKK122 ActualBGFolded126
open ActualBGCoefficient128 ActualFoldedSourceBridge130
open DiskPeriodBG DiskKernelRows DiskAmputatedWard110 CayleyRowIdentity
open BraidedPhaseDictionary111

variable {K : Type*} [Field K] [CharZero K]
noncomputable section

def rowPhase (s : ℕ → ℕ → K) (a : ℕ) (L : K)
    (A : List ℕ) (x : ℕ) (V P : List ℕ) : K :=
  L - 2 * prefixQ s a A - sp s a x +
    inversionExponent s (P ++ [x]) A (x :: V)

def rowPoly (s : ℕ → ℕ → K) (a : ℕ) (B I : List ℕ) (L : K) : K[X] :=
  ((cuts1 I).map fun c => C ((-1 : K) ^ c.2.2.length) *
    ((shuffles c.1 c.2.2.reverse).map fun P =>
      q3Poly K (rowPhase s a L c.1 c.2.1 c.2.2 P) *
        sPoly K (sp s a c.2.1) *
        actualPoly (numer s (P ++ [c.2.1, a]) B).1
          (numer s (P ++ [c.2.1, a]) B).2).sum).sum

/-- The literal sine/exponential cubic row on the actual BG numerators. -/
def cubicRow (s : ℕ → ℕ → K) (a : ℕ) (B I : List ℕ) (L : K) : K :=
  ((cuts1 I).map fun c => (-1 : K) ^ c.2.2.length *
    ((shuffles c.1 c.2.2.reverse).map fun P =>
      (-sp s a c.2.1 * (rowPhase s a L c.1 c.2.1 c.2.2 P) ^ 2 / 2 -
          (sp s a c.2.1) ^ 3 / 6) * (numer s (P ++ [c.2.1, a]) B).1 +
        sp s a c.2.1 * (numer s (P ++ [c.2.1, a]) B).2 / 6).sum).sum

theorem mk_row_term (s : ℕ → ℕ → K) (a : ℕ) (B A : List ℕ)
    (x : ℕ) (V P : List ℕ) (L : K) :
    Ideal.Quotient.mk (I3 K)
      (q3Poly K (rowPhase s a L A x V P) * sPoly K (sp s a x) *
        actualPoly (numer s (P ++ [x, a]) B).1 (numer s (P ++ [x, a]) B).2) =
    (S3 K (sp s a x) * q3 K (L - 2 * prefixQ s a A - sp s a x)) *
      (q3 K (inversionExponent s (P ++ [x]) A (x :: V)) *
        reduce K (actualF s B (P ++ [x, a]))) := by
  rw [map_mul, map_mul, ← reduce_actualF_eq_mk_actualPoly]
  change q3 K (rowPhase s a L A x V P) * S3 K (sp s a x) * _ = _
  rw [rowPhase, q3_add]
  ring

/-- Direct quotient dictionary, without regularity or a Ward premise. -/
theorem mk_rowPoly (s : ℕ → ℕ → K) (a : ℕ) (B I : List ℕ) (L : K) :
    Ideal.Quotient.mk (I3 K) (rowPoly s a B I L) =
      actualFoldedR3Source s a B I L := by
  unfold rowPoly actualFoldedR3Source
  rw [map_poly_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  rw [map_mul, map_neg_one_pow, map_poly_list_sum]
  simp only [mk_row_term]
  rw [List.sum_map_mul_left]
  unfold weightedR
  ring

private theorem sum_neg_map {α : Type*} (xs : List α) (f : α → K) :
    (xs.map fun x => -f x).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_comm]

theorem coeff_two_rowPoly (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K) :
    (rowPoly s a B I L).coeff 2 = -cubicRow s a B I L := by
  unfold rowPoly cubicRow
  rw [coeff_two_list_sum, ← sum_neg_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  rw [coeff_C_mul, coeff_two_list_sum, ← mul_neg, ← sum_neg_map]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro P _
  rw [coeff_two_folded_term]
  ring

/-- A finite actual-object Ward row. The separate canonical interval and
actual period residue identities are not asserted by this theorem. -/
theorem cubicRow_zero (s : ℕ → ℕ → K) (a : ℕ) (B I : List ℕ) (L : K)
    (hI : I.Nodup) (haI : a ∉ I) (hB : B.Perm (I ++ [a]))
    (hproper : DiskAmputatedSine085.ProperRegular s B) (hroot : sA s B = 0) :
    cubicRow s a B I L = 0 := by
  have h : Ideal.Quotient.mk (I3 K) (rowPoly s a B I L) =
      Ideal.Quotient.mk (I3 K) 0 := by
    rw [mk_rowPoly, actual_BG_folded_R3_zero s a B I L hI haI hB hproper hroot,
      map_zero]
  have h2 := coeff_two_of_quotient_eq h
  rw [coeff_two_rowPoly, Polynomial.coeff_zero] at h2
  exact neg_eq_zero.mp h2

end
end YMEYM.FoldedRowCoefficient136
