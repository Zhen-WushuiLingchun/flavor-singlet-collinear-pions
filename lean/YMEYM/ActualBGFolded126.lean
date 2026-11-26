import YMEYM.ActualBGGKKCoeff122
import YMEYM.ShuffleMomentTelescope114
import YMEYM.ShuffleBridge126

/-! Finite positional pieces of the actual BG folded cubic Ward row. -/
set_option autoImplicit false

namespace YMEYM.ActualBGFolded126

open DiskKernelRows CayleyShuffleTail CayleyRowIdentity
open DiskInsertionMoments DiskWeightedInsertion
open DiskPeriodBG DiskAmputatedSine085 DiskProperForced085

/-- The interior last-letter split in 096 CUT-REDUCTION (8), including the
relative minus sign of the two consecutive endpoint sums. Multiplicities of
the positional shuffle generator are preserved. -/
theorem signed_shuffle_last {R : Type*} [CommRing R]
    (A B : List ℕ) (x y : ℕ) (F : List ℕ → R) :
    (-1 : R) ^ (B.length + 1) *
      ((shuffles (A ++ [x]) (y :: B).reverse).map F).sum =
    (-1 : R) ^ (B.length + 1) *
      ((shuffles A (y :: B).reverse).map fun r => F (r ++ [x])).sum -
    (-1 : R) ^ B.length *
      ((shuffles (A ++ [x]) B.reverse).map fun r => F (r ++ [y])).sum := by
  have h := sum_shuffles_last A B.reverse x y F
  simp only [List.reverse_cons] at h ⊢
  rw [h, mul_add, pow_succ]
  ring

variable {K : Type*} [Field K] [CharZero K]

/-- The actual `N₂`/`N₀` coefficient of the right-hand folded current in
096 CUT-REDUCTION (11), in its literal positional cut form. -/
def actualCubicCut (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) : K :=
  ((cuts I).map fun p =>
    let Q := (p.1.map (sp s a)).sum
    Q * (numer s (p.1 ++ [a] ++ p.2) B).2 -
      Q ^ 3 * (numer s (p.1 ++ [a] ++ p.2) B).1).sum

omit [CharZero K] in
/-- The folded-current cubic coefficient is the actual 085 amputated sine
row, before any use of its zero theorem. -/
theorem actualCubicCut_eq_amputatedSine (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) :
    actualCubicCut s a B I = amputatedSine s a B I := by
  unfold actualCubicCut amputatedSine
  rw [weighted_cuts, moment3_cuts]
  induction cuts I with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp only [List.append_assoc, List.singleton_append]
      ring

omit [CharZero K] in
/-- Actual BG folded-current cubic coefficient vanishes on the regular
proper-channel, zero-root domain. This does not identify the current with
the literal canonical `K₃R₀+K₁R₂/6` row. -/
theorem actualCubicCut_zero (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ)
    (hproper : ProperRegular s B) (hroot : sA s B = 0) :
    actualCubicCut s a B I = 0 := by
  rw [actualCubicCut_eq_amputatedSine]
  exact actual_amputated_sine_zero s a B I hproper hroot

/-- The literal `ξ³` coefficient after (11), with its factor `1/6`
retained. The outer constant phase is immaterial once the full singleton
row vanishes, but it is not included in this definition. -/
def actualFoldedCubicCoeff (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) : K :=
  ((cuts I).map fun p =>
    let Q := (p.1.map (sp s a)).sum
    Q * (numer s (p.1 ++ [a] ++ p.2) B).2 / 6 -
      Q ^ 3 * (numer s (p.1 ++ [a] ++ p.2) B).1 / 6).sum

theorem actualFoldedCubicCoeff_eq (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) :
    actualFoldedCubicCoeff s a B I = actualCubicCut s a B I / 6 := by
  unfold actualFoldedCubicCoeff actualCubicCut
  induction cuts I with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- The normalized actual BG cubic coefficient vanishes, with no division
by the zero root mass. -/
theorem actualFoldedCubicCoeff_zero (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ)
    (hproper : ProperRegular s B) (hroot : sA s B = 0) :
    actualFoldedCubicCoeff s a B I = 0 := by
  rw [actualFoldedCubicCoeff_eq, actualCubicCut_zero s a B I hproper hroot]
  norm_num

/-- Rewrite 122's finite generalized KK theorem with the literal 029
positional shuffle generator, preserving each shuffle once. -/
theorem actual_BG_GKK_shuffles (s : ℕ → ℕ → K) (a : ℕ)
    (B L U V : List ℕ) (hL : L.Nodup) (ha : a ∈ L)
    (hBL : B.Perm L)
    (hproper : ProperRegular s B) (hroot : sA s B = 0)
    (hword : (U ++ [a] ++ V).Perm L) :
    TruncatedPhase095.reduce K
      (DiskAmputatedWard110.actualF s B (U ++ [a] ++ V)) =
      ((-1 : TruncatedPhase095.R3 K) ^ V.length *
        TruncatedPhase095.q3 K ((V.map (sp s a)).sum)) *
        ((shuffles U V.reverse).map fun P =>
          TruncatedPhase095.q3 K
            (BraidedPhaseDictionary111.inversionExponent s P U V) *
          TruncatedPhase095.reduce K
            (DiskAmputatedWard110.actualF s B (P ++ [a]))).sum := by
  have hrot : (U ++ V ++ [a]).Perm (U ++ [a] ++ V) := by
    have h := List.perm_append_comm (l₁ := V) (l₂ := [a])
    simpa only [List.append_assoc, List.singleton_append] using
      (List.Perm.append_left U h)
  have hErase : (U ++ V).Perm (L.erase a) :=
    ActualBGGKK122.anchor_perm_erase L (U ++ V) a ha
      (hrot.trans hword)
  have hPerm : (U ++ V.reverse).Perm (L.erase a) :=
    (List.Perm.append_left U (List.reverse_perm V)).trans hErase
  have hShuffles := filtered_permutations_perm_shuffles
    (L.erase a) U V.reverse (hL.erase a) hPerm
  have hsum := (hShuffles.map (fun P =>
    TruncatedPhase095.q3 K
      (BraidedPhaseDictionary111.inversionExponent s P U V) *
    TruncatedPhase095.reduce K
      (DiskAmputatedWard110.actualF s B (P ++ [a])))).sum_eq
  rw [ActualBGGKK122.actual_BG_generalized_KK_R3 s a B L U V hL ha
    (ActualBGGKK122.regular_erased_of_proper_perm s a B L hBL ha hproper)
    hproper hroot hword]
  rw [hsum]

end YMEYM.ActualBGFolded126
