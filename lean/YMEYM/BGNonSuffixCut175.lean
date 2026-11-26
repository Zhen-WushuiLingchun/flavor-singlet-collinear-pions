import YMEYM.BGIntervalLocality172
import YMEYM.BGSuffixCutSupport174

/-! Actual BG numerator on a marked channel absent from every proper interval. -/
set_option autoImplicit false

namespace YMEYM.BGNonSuffixCut175

open DiskPeriodBG BGRightCut140 CayleySoftRegular ChiralSoftRegular BGIntervalLocality172
  BGSuffixCutSupport174

noncomputable section
variable {K : Type*} [Field K]

/-- If the marked labels do not form a suffix before the terminal label,
the actual BG numerator has zero scaled specialization in both components.
The second word is unrestricted. -/
theorem non_suffix_scaled_numer_specializes_zero
    (s : ℕ → ℕ → PowerSeries K) (d : LaurentSeries K)
    (U : PowerSeries K) (B₀ I₀ C : List ℕ) (a : ℕ)
    (hnodup : (B₀ ++ [a]).Nodup)
    (hnosuffix : ¬ ∃ X R, B₀ = X ++ R ∧ R.Perm I₀)
    (hcut : d = inclusion (PowerSeries.X * U))
    (hother : ∀ T : List ℕ, T.IsInfix (B₀ ++ [a]) →
      2 ≤ T.length → T.length < (B₀ ++ [a]).length →
      ¬ T.Perm (I₀ ++ [a]) → sA (endpointTable s) T ≠ 0) :
    SpecPair
      (scaledPair d (numer (laurentTable s) (B₀ ++ [a]) C))
      (0, 0) := by
  have hnone := no_infix_perm_of_no_suffix B₀ I₀ a hnodup hnosuffix
  apply scaled_numer_specializes_zero s d U (I₀ ++ [a])
    (B₀ ++ [a]) C hcut
  · intro T hT _ _ hp
    exact hnone ⟨T, hT, hp⟩
  · exact hother

/-- A sublist-domain endpoint condition is sufficient, since every
contiguous interval is a sublist of the first word. -/
theorem non_suffix_scaled_numer_specializes_zero_of_sublist
    (s : ℕ → ℕ → PowerSeries K) (d : LaurentSeries K)
    (U : PowerSeries K) (B₀ I₀ C : List ℕ) (a : ℕ)
    (hnodup : (B₀ ++ [a]).Nodup)
    (hnosuffix : ¬ ∃ X R, B₀ = X ++ R ∧ R.Perm I₀)
    (hcut : d = inclusion (PowerSeries.X * U))
    (hother : ∀ T : List ℕ, T.Sublist (B₀ ++ [a]) →
      2 ≤ T.length → T.length < (B₀ ++ [a]).length →
      ¬ T.Perm (I₀ ++ [a]) → sA (endpointTable s) T ≠ 0) :
    SpecPair
      (scaledPair d (numer (laurentTable s) (B₀ ++ [a]) C))
      (0, 0) := by
  apply non_suffix_scaled_numer_specializes_zero s d U B₀ I₀ C a
    hnodup hnosuffix hcut
  intro T hT hT2 hTp hnot
  exact hother T hT.sublist hT2 hTp hnot

end
end YMEYM.BGNonSuffixCut175
