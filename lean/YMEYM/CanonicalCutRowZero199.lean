import YMEYM.CanonicalFoldedRow139

/-! The literal canonical cubic cut row vanishes for every nonempty marked
hard-label subalphabet, including interval and unsupported cases. -/
set_option autoImplicit false
namespace YMEYM.CanonicalCutRowZero199
noncomputable section
open DiskPeriodBG DiskKernelRows CanonicalRowSupport132
open CanonicalIntervalPhase133 CanonicalSuffixSupport139 CanonicalFoldedRow139

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem cutRow_perm (n : ℕ) (s : ℕ → ℕ → K)
    (B β I J : List ℕ) (hIJ : I.Perm J) :
    cutRow n s B β I = cutRow n s B β J := by
  unfold cutRow
  exact (hIJ.permutations'.map _).sum_eq

private theorem exterior_subset_of_interval_perm (n u v : ℕ)
    (hu : 2 ≤ u) (huv : u ≤ v) (_hv : v ≤ n - 2)
    (β I : List ℕ) (hI : I.Perm (interval u v))
    (hβhard : β ⊆ hardLabels n)
    (hβdis : ∀ x ∈ β, x ∉ I) :
    β ⊆ outerLow u ++ outerHigh n v := by
  intro x hx
  have hh := (mem_hardLabels_iff n x).mp (hβhard hx)
  have hnot : x ∉ interval u v := by
    intro hxi
    exact hβdis x hx (hI.mem_iff.mpr hxi)
  simp only [interval, List.mem_range'_1] at hnot
  simp only [outerLow, outerHigh, List.mem_append, List.mem_reverse,
    List.mem_range'_1]
  by_cases hxu : x < u
  · left
    constructor <;> omega
  · right
    constructor <;> omega

/-- The actual canonical cubic row is zero for every nonempty duplicate-free
hard suffix with a complementary exterior permutation.  The only kinematic
input is the original proper-regular zero-root BG Ward domain. -/
theorem cutRow_zero (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (s : ℕ → ℕ → K) (B β I : List ℕ)
    (hI : I.Nodup) (hne : I ≠ [])
    (_hIsub : I.Subperm (hardLabels n))
    (hβ : β.Perm ((hardLabels n).diff I))
    (hB : B.Perm (I ++ [n - 1]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    cutRow n s B β I = 0 := by
  by_cases hs : ∃ u v, 2 ≤ u ∧ u ≤ v ∧ v ≤ n - 2 ∧ I.Perm (interval u v)
  · obtain ⟨u, v, hu, huv, hv, hp⟩ := hs
    have hH : (hardLabels n).Nodup := List.nodup_range'
    have hβhard : β ⊆ hardLabels n := by
      intro x hx
      exact List.diff_subset _ _ ((hβ.mem_iff).mp hx)
    have hβdis : ∀ x ∈ β, x ∉ I := by
      intro x hx
      exact ((hH.mem_sdiff_iff).mp ((hβ.mem_iff).mp hx)).2
    rw [cutRow_perm n s B β I (interval u v) hp]
    exact cutRow_interval_zero_all_exterior n u v hn hn4 hu huv hv s B β
      (exterior_subset_of_interval_perm n u v hu huv hv β I hp hβhard hβdis)
      (hB.trans (hp.append_right _)) hproper hroot
  · apply cutRow_zero_of_noninterval n s B β I hI hne
    intro u v hu huv hv hp
    exact hs ⟨u, v, hu, huv, hv, hp⟩

/-- Expanded literal `K₃ N₀ + K₁ N₂/6` sum, suitable for source-cut
contractions without unfolding the row definition at the call site. -/
theorem cutRow_zero_literal (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (s : ℕ → ℕ → K) (B β I : List ℕ)
    (hI : I.Nodup) (hne : I ≠ [])
    (hIsub : I.Subperm (hardLabels n))
    (hβ : β.Perm ((hardLabels n).diff I))
    (hB : B.Perm (I ++ [n - 1]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    (I.permutations'.map fun τ =>
      K3row n s (β ++ τ) * (numer s (τ ++ [n - 1]) B).1 +
      K1row n s (β ++ τ) * (numer s (τ ++ [n - 1]) B).2 / 6).sum = 0 := by
  exact cutRow_zero n hn hn4 s B β I hI hne hIsub hβ hB hproper hroot

end
end YMEYM.CanonicalCutRowZero199
