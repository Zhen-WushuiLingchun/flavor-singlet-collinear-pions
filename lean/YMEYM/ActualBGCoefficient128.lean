import YMEYM.ActualFoldedTelescope126
import YMEYM.ActualBGFolded126

/-! The literal degree-two coefficient of the actual finite folded BG source. -/
set_option autoImplicit false

namespace YMEYM.ActualBGCoefficient128

open Polynomial TruncatedPhase095 ActualBGGKK122 ActualBGFolded126
open DiskPeriodBG DiskAmputatedWard110 CayleyRowIdentity

variable {K : Type*} [Field K] [CharZero K]
noncomputable section

theorem folded_term_expansion (p q u v : K) :
    q3Poly K p * sPoly K q * actualPoly u v =
      q3Poly K p * C (q * u) +
        (q3Poly K p * X ^ 2) * C ((q ^ 3 / 6) * u - q * (v / 6)) -
        (q3Poly K p * X ^ 4) * C ((q ^ 3 / 6) * (v / 6)) := by
  simp only [sPoly, actualPoly, map_mul, map_sub]
  ring

theorem coeff_zero_folded_term (p q u v : K) :
    (q3Poly K p * sPoly K q * actualPoly u v).coeff 0 = q * u := by
  rw [folded_term_expansion, coeff_sub, coeff_add,
    coeff_mul_C, coeff_mul_C, coeff_mul_C]
  simp [Polynomial.coeff_mul_X_pow', q3Poly, Polynomial.coeff_one]

theorem coeff_one_folded_term (p q u v : K) :
    (q3Poly K p * sPoly K q * actualPoly u v).coeff 1 = p * q * u := by
  rw [folded_term_expansion, coeff_sub, coeff_add,
    coeff_mul_C, coeff_mul_C, coeff_mul_C]
  simp [Polynomial.coeff_mul_X_pow', q3Poly, Polynomial.coeff_one]
  ring

/-- Coefficient of one folded cut before summation. -/
theorem coeff_two_folded_term (p q u v : K) :
    (q3Poly K p * sPoly K q * actualPoly u v).coeff 2 =
      p ^ 2 * q * u / 2 + q ^ 3 * u / 6 - q * v / 6 := by
  rw [folded_term_expansion, coeff_sub, coeff_add,
    coeff_mul_C, coeff_mul_C, coeff_mul_C]
  have hp2 : (q3Poly K p).coeff 2 = p ^ 2 / 2 := by
    simp [q3Poly, Polynomial.coeff_one]
  have hx2 : (q3Poly K p * X ^ 2).coeff 2 = 1 := by
    rw [show (2 : ℕ) = 0 + 2 by omega, Polynomial.coeff_mul_X_pow]
    simp [q3Poly, Polynomial.coeff_one]
  have hx4 : (q3Poly K p * X ^ 4).coeff 2 = 0 := by
    rw [Polynomial.coeff_mul_X_pow']
    simp
  rw [hp2, hx2, hx4]
  ring

/-- A polynomial representative of the literal 126 folded source, after
the actual BG generalized-KK rewrite. No Ward zero enters this definition. -/
def foldedPoly (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K) : K[X] :=
  q3Poly K (L - prefixQ s a I) *
    ((cuts I).map fun c =>
      sPoly K (prefixQ s a c.1) *
        actualPoly (numer s (c.1 ++ [a] ++ c.2) B).1
          (numer s (c.1 ++ [a] ++ c.2) B).2).sum

/-- The coefficient of the leading actual amputated BG cut row. -/
def leadingCut (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) : K :=
  ((cuts I).map fun c =>
    prefixQ s a c.1 * (numer s (c.1 ++ [a] ++ c.2) B).1).sum

theorem coeff_zero_foldedPoly (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K) :
    (foldedPoly s a B I L).coeff 0 = leadingCut s a B I := by
  unfold foldedPoly leadingCut
  induction cuts I with
  | nil => simp
  | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, coeff_add] at ih ⊢
      simp only [← mul_assoc] at ih ⊢
      rw [coeff_zero_folded_term, ih]

theorem coeff_one_foldedPoly (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K) :
    (foldedPoly s a B I L).coeff 1 =
      (L - prefixQ s a I) * leadingCut s a B I := by
  unfold foldedPoly leadingCut
  induction cuts I with
  | nil => simp
  | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, coeff_add] at ih ⊢
      simp only [← mul_assoc] at ih ⊢
      rw [coeff_one_folded_term, ih]

theorem coeff_two_foldedPoly (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K) :
    (foldedPoly s a B I L).coeff 2 =
      (L - prefixQ s a I) ^ 2 / 2 * leadingCut s a B I -
        actualFoldedCubicCoeff s a B I := by
  unfold foldedPoly leadingCut actualFoldedCubicCoeff
  induction cuts I with
  | nil => simp
  | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, coeff_add] at ih ⊢
      simp only [← mul_assoc] at ih ⊢
      rw [coeff_two_folded_term, ih]
      simp only [prefixQ]
      ring

/-- Source-level factorization before either the leading or cubic Ward zero.
The premises are exactly the actual-BG generalized-KK domain used in 126. -/
theorem actualFoldedR3Source_factor_nonempty (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K)
    (hI : I.Nodup) (haI : a ∉ I) (hB : B.Perm (I ++ [a]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) (hne : I ≠ []) :
    actualFoldedR3Source s a B I L =
      q3 K (L - prefixQ s a I) *
        ((cuts I).map fun c =>
          S3 K (prefixQ s a c.1) *
            reduce K (actualF s B (c.1 ++ [a] ++ c.2))).sum := by
  have hL : (I ++ [a]).Nodup := by
    simp only [List.nodup_append, hI, List.nodup_singleton,
      true_and, List.mem_singleton]
    intro z hz y hy hzy
    subst y
    exact haI (hzy ▸ hz)
  have haL : a ∈ I ++ [a] := by simp
  let f : List ℕ → R3 K := fun W => reduce K (actualF s B W)
  have hpoint : ∀ c ∈ cuts I,
      weightedT s a f c.1 c.2 =
        q3 K (-prefixQ s a c.2) * f (c.1 ++ [a] ++ c.2) := by
    intro c hc
    have hcut : c.1 ++ c.2 = I := (mem_cuts.mp hc)
    have hword : (c.1 ++ [a] ++ c.2).Perm (I ++ [a]) := by
      have hmove : ([a] ++ c.2).Perm (c.2 ++ [a]) :=
        List.perm_append_comm
      have hh := List.Perm.append_left c.1 hmove
      rw [← hcut]
      simpa only [List.append_assoc] using hh
    exact actual_BG_weightedT_eq s a B (I ++ [a]) c.1 c.2
      hL haL hB hproper hroot hword
  have hsum : ((cuts I).map fun c =>
      foldPotential s a L c.1 * weightedT s a f c.1 c.2).sum =
      q3 K (L - prefixQ s a I) *
        ((cuts I).map fun c =>
          S3 K (prefixQ s a c.1) *
            f (c.1 ++ [a] ++ c.2)).sum := by
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    have hcut : c.1 ++ c.2 = I := (mem_cuts.mp hc)
    have hQ : prefixQ s a c.1 + prefixQ s a c.2 =
        prefixQ s a I := by
      rw [← hcut]
      simp [prefixQ, List.map_append, List.sum_append]
    have hphase : q3 K (L - prefixQ s a c.1) *
        q3 K (-prefixQ s a c.2) =
        q3 K (L - prefixQ s a I) := by
      have hargs : (L - prefixQ s a c.1) +
          (-prefixQ s a c.2) = L - prefixQ s a I := by
        linear_combination -hQ
      exact (ActualBGGKK122.q3_add
        (L - prefixQ s a c.1) (-prefixQ s a c.2)).symm.trans
          (congrArg (q3 K) hargs)
    calc
      foldPotential s a L c.1 * weightedT s a f c.1 c.2 =
          S3 K (prefixQ s a c.1) *
            (q3 K (L - prefixQ s a c.1) *
              q3 K (-prefixQ s a c.2)) *
              f (c.1 ++ [a] ++ c.2) := by
                rw [foldPotential, hpoint c hc]
                ring
      _ = q3 K (L - prefixQ s a I) *
            (S3 K (prefixQ s a c.1) *
              f (c.1 ++ [a] ++ c.2)) := by
              rw [hphase]
              ring
  calc
    actualFoldedR3Source s a B I L =
        ((cuts I).map fun c =>
          foldPotential s a L c.1 * weightedT s a f c.1 c.2).sum := by
            simpa only [actualFoldedR3Source, f] using
              weighted_folded_telescope s a L f I hI hne
    _ = _ := hsum

end
end YMEYM.ActualBGCoefficient128
