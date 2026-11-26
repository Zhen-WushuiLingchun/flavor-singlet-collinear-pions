import YMEYM.CutHyperplaneSeparation188
import YMEYM.FiniteLinearAvoidance189
import YMEYM.GenericZeroRootDeformation147
import Mathlib.Data.List.Sublists

set_option autoImplicit false
namespace YMEYM.GenericCutDeformation191
noncomputable section
open DiskPeriodBG DiskLeadingDuality ActualPeriodCutPath146
open DiskActualPeriodSpecialization ChiralSoftRegular BGRightCut140
variable {K : Type*} [Field K] [CharZero K]

/-- A single actual table direction preserves both the full-root and marked
cut equations and separates every other proper channel simultaneously. -/
theorem cut_direction_exists (A C : List ℕ) (hA : A.Nodup)
    (hC : C.Subperm A) (hC2 : 2 ≤ C.length) (hCA : C.length < A.length) :
    ∃ t : ℕ → ℕ → K, sA t A = 0 ∧ sA t C = 0 ∧
      ∀ T, T.Subperm A → 2 ≤ T.length → T.length < A.length →
        ¬ T.Perm C → sA t T ≠ 0 := by
  classical
  let L := A.sublists.filter (fun T =>
    decide (2 ≤ T.length ∧ T.length < A.length ∧ ¬ T.Perm C))
  have hw : ∀ T ∈ L, ∃ t : ℕ → ℕ → K,
      sA t A = 0 ∧ sA t C = 0 ∧ sA t T ≠ 0 := by
    intro T hT
    have hm := List.mem_filter.mp hT
    have hs := List.mem_sublists.mp hm.1
    have hc : 2 ≤ T.length ∧ T.length < A.length ∧ ¬ T.Perm C :=
      of_decide_eq_true hm.2
    exact CutHyperplaneSeparation188.cut_hyperplane_separation
      A C T hA hC hC2 hCA hs.subperm hc.1 hc.2.1 hc.2.2
  obtain ⟨t, htA, htC, ht⟩ :=
    FiniteLinearAvoidance189.two_mass_kernel_list_avoidance A C L hw
  refine ⟨t, htA, htC, ?_⟩
  intro T hT hT2 hTA hne
  obtain ⟨U, hp, hU⟩ := hT
  have hlen := hp.length_eq
  have hU2 : 2 ≤ U.length := by omega
  have hUA : U.length < A.length := by omega
  have hUC : ¬ U.Perm C := fun h => hne (hp.symm.trans h)
  have hUL : U ∈ L := List.mem_filter.mpr
    ⟨List.mem_sublists.mpr hU, decide_eq_true ⟨hU2, hUA, hUC⟩⟩
  have hmass := sA_perm t hp
  exact fun hz => ht U hUL (hmass.trans hz)

/-- Every endpoint on the two actual mass hyperplanes admits an affine
Laurent path regular on all other proper channels, without any endpoint
regularity assumption. -/
theorem cut_affine_path_exists (s : ℕ → ℕ → K) (A C : List ℕ)
    (hA : A.Nodup) (hC : C.Subperm A) (hC2 : 2 ≤ C.length)
    (hCA : C.length < A.length) (hsA : sA s A = 0) (hsC : sA s C = 0) :
    ∃ t : ℕ → ℕ → K, ∃ p : ℕ → ℕ → PowerSeries K,
      p = affineTable s t ∧ endpointTable p = s ∧
      sA (laurentTable p) A = 0 ∧ sA (laurentTable p) C = 0 ∧
      ∀ T, T.Subperm A → 2 ≤ T.length → T.length < A.length →
        ¬ T.Perm C → sA (laurentTable p) T ≠ 0 := by
  obtain ⟨t, htA, htC, ht⟩ := cut_direction_exists (K := K) A C hA hC hC2 hCA
  refine ⟨t, affineTable s t, rfl, endpoint_affine s t, ?_, ?_, ?_⟩
  · rw [mass_affine, hsA, htA]
    simp
  · rw [mass_affine, hsC, htC]
    simp
  · intro T hT hT2 hTA hne
    exact GenericZeroRootDeformation147.mass_affine_ne_zero s t T
      (ht T hT hT2 hTA hne)

/-- Actual period-column version: one path handles every ordering of the
hard labels, including endpoint tables with degenerate exterior channels. -/
theorem column_cut_path_exists (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (I : List ℕ) (hI : I ≠ []) (hsub : I.Subperm (DiskKernelRows.hardLabels n))
    (hroot : sA s (1 :: DiskKernelRows.hardLabels n ++ [n - 1]) = 0)
    (hcut : sA s (I ++ [n - 1]) = 0) :
    ∃ p : ℕ → ℕ → PowerSeries K, endpointTable p = s ∧
      (∀ β ∈ DiskKernelRows.columns n,
        sA (laurentTable p) (1 :: β ++ [n - 1]) = 0) ∧
      sA (laurentTable p) (I ++ [n - 1]) = 0 ∧
      ∀ δ ∈ DiskKernelRows.columns n, ∀ T,
        T.Sublist (1 :: δ ++ [n - 1]) → 2 ≤ T.length →
        T.length < (1 :: δ ++ [n - 1]).length →
        ¬ T.Perm (I ++ [n - 1]) → sA (laurentTable p) T ≠ 0 := by
  let H := DiskKernelRows.hardLabels n
  let A := 1 :: H ++ [n - 1]
  have h1 : 1 ∉ H := by
    intro h
    have hh := List.mem_range'_1.mp h
    omega
  have ha : n - 1 ∉ H := by
    intro h
    have hh := List.mem_range'_1.mp h
    omega
  have hH : H.Nodup := List.nodup_range'
  have hA : A.Nodup := by
    change (1 :: (H ++ [n - 1])).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_, hH.append (by simp) (by simpa using ha)⟩
    simp only [List.mem_append, List.mem_singleton]
    exact not_or.mpr ⟨h1, by omega⟩
  have hC : (I ++ [n - 1]).Subperm A :=
    (hsub.append (List.Subperm.refl [n - 1])).trans
      (List.sublist_cons_self 1 (H ++ [n - 1])).subperm
  have hC2 : 2 ≤ (I ++ [n - 1]).length := by
    have hi := List.length_pos_of_ne_nil hI
    simp only [List.length_append, List.length_singleton]
    omega
  have hCA : (I ++ [n - 1]).length < A.length := by
    have hi := hsub.length_le
    dsimp [A, H]
    simp only [List.length_cons, List.length_append, List.length_singleton]
    omega
  obtain ⟨t, p, _, hep, hpA, hpC, hp⟩ :=
    cut_affine_path_exists s A (I ++ [n - 1]) hA hC hC2 hCA hroot hcut
  have hperm : ∀ β ∈ DiskKernelRows.columns n, (1 :: β ++ [n - 1]).Perm A := by
    intro β hβ
    exact ((List.mem_permutations'.mp hβ).append_right [n - 1]).cons 1
  refine ⟨p, hep, ?_, hpC, ?_⟩
  · intro β hβ
    rw [sA_perm _ (hperm β hβ)]
    exact hpA
  · intro δ hδ T hT hT2 hTlen hne
    have hd := hperm δ hδ
    apply hp T (hT.subperm.trans hd.subperm) hT2
    · rw [← hd.length_eq]
      exact hTlen
    · exact hne

end
end YMEYM.GenericCutDeformation191
