import YMEYM.ActualPeriodFoldedBoundary149
import YMEYM.AnchorStarDeformation150

set_option autoImplicit false
namespace YMEYM.ActualPeriodAnchorExtension151
open DiskPeriodBG DiskKernelRows DiskActualPeriodSpecialization DiskPionWeightedLimit
open BGRightCut140 ChiralSoftRegular CayleySoftRegular DiskAmputatedSine085
open ActualPeriodCutPath146 AnchorStarDeformation150
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem affine_mass_ne_zero (s t : ℕ → ℕ → K) (T : List ℕ)
    (ht : sA t T ≠ 0) : sA (laurentTable (affineTable s t)) T ≠ 0 := by
  rw [mass_affine]
  intro hz
  have hp : PowerSeries.C (sA s T) + PowerSeries.X * PowerSeries.C (sA t T) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).mp hz
  have hh := congrArg (PowerSeries.coeff 1) hp
  simp at hh
  exact ht hh

theorem column_right_nodup (n : ℕ) (hn : 4 ≤ n) (r : List ℕ)
    (hr : r ∈ columns n) : (r ++ [n-1]).Nodup ∧ 1 ∉ r ++ [n-1] := by
  have hnd := DiskActualPeriodRepresentative.column_nodup n r hr
  have h1 := DiskActualPeriodRepresentative.row_no_anchor n r hr
  have ha : n-1 ∉ r := by
    intro hh
    have hp := List.mem_permutations'.mp hr
    have hm := List.mem_range'_1.mp (hp.mem_iff.mp hh)
    omega
  have hnd' : ((n-1)::r).Nodup := List.nodup_cons.mpr ⟨ha, hnd⟩
  have hp : ((n-1)::r).Perm (r++[n-1]) := by
    simpa using (List.perm_append_comm (l₁ := [n-1]) (l₂ := r))
  refine ⟨hp.nodup_iff.mp hnd', ?_⟩
  simp only [List.mem_append, List.mem_singleton, not_or]
  exact ⟨h1, by omega⟩

theorem actual_weighted_right_block_zero_without_anchor_regular
    (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (s : ℕ → ℕ → K)
    (C : List ℕ) (hC : C.Perm (hardLabels n))
    (hroot : sA s (1 :: hardLabels n ++ [n-1]) = 0)
    (hcut : sA s (hardLabels n ++ [n-1]) = 0)
    (hproper : ProperRegular s (hardLabels n ++ [n-1])) :
    weightedLower n s (actualPeriod K n s)
      (fun r => (numer s (r ++ [n-1]) ((n-1)::C)).1) = 0 := by
  let I := hardLabels n ++ [n-1]
  let t : ℕ → ℕ → K := star 1 2 (I.length : K)
  let p := affineTable s t
  have hH : hardLabels n ∈ columns n := List.mem_permutations'.mpr (List.Perm.refl _)
  obtain ⟨hI, h1⟩ := column_right_nodup n hn4 (hardLabels n) hH
  have h2 : 2 ∈ I := by
    simp only [I, List.mem_append]
    left
    simp only [hardLabels, List.mem_range'_1]
    omega
  have he : endpointTable p = s := endpoint_affine s t
  have htroot : sA t (1::I) = 0 := star_mass_whole 1 2 (by omega) I hI h1 h2
  have htcut : sA t I = 0 := star_mass_without_anchor 1 2 (by omega) _ I hI h1
  have hpRoot : sA (laurentTable p) (1 :: hardLabels n ++ [n-1]) = 0 := by
    rw [mass_affine, hroot]
    change inclusion (PowerSeries.C 0 + PowerSeries.X * PowerSeries.C (sA t (1::I))) = 0
    rw [htroot]
    simp
  have hpCut : sA (laurentTable p) I = 0 := by
    rw [mass_affine, hcut, htcut]
    simp
  have hperm : ∀ r ∈ columns n, (r++[n-1]).Perm I := by
    intro r hr
    exact (List.mem_permutations'.mp hr).append_right [n-1]
  have hrProper : ∀ r ∈ columns n, ProperRegular s (r++[n-1]) := by
    intro r hr
    exact ActualPeriodReconstruction137.proper_regular_perm s (hperm r hr).symm hproper
  have hother : ∀ r ∈ columns n, ∀ T, T.Sublist (1 :: r ++ [n-1]) →
      2 ≤ T.length → T.length < (1 :: r ++ [n-1]).length →
      ¬ T.Perm (r ++ [n-1]) → sA (laurentTable p) T ≠ 0 := by
    intro r hr T hT hT2 hlen hnot
    obtain ⟨hrnd, hr1⟩ := column_right_nodup n hn4 r hr
    have hTnd : T.Nodup := (List.nodup_cons.mpr ⟨hr1,hrnd⟩).sublist hT
    by_cases hTa : 1 ∈ T
    · apply affine_mass_ne_zero s t T
      apply star_mass_proper_with_anchor_ne_zero 1 2 (by omega) I.length T hTnd hTa hT2
      have hl := (hperm r hr).length_eq
      simp only [List.length_append, List.length_cons] at hlen hl
      omega
    · have hTI : T.Sublist (r++[n-1]) := by
        rcases List.sublist_cons_iff.mp hT with hh | ⟨L, rfl, _⟩
        · exact hh
        · exact (hTa (by simp)).elim
      have hlt : T.length < (r++[n-1]).length := by
        have hle := hTI.length_le
        by_contra hh
        have heq := hTI.eq_of_length (by omega)
        exact hnot (heq ▸ List.Perm.refl _)
      apply ActualPeriodRootCut145.specializes_ne_zero (sA_specializes p T)
      rw [he]
      exact hrProper r hr T hTI hlt T (List.Sublist.refl T) hT2
  have hz := ActualPeriodFoldedBoundary149.actual_weighted_right_block_zero n hn hn4
    (laurentTable p) C hC hpRoot hpCut hother
  have hpair : ∀ i j, Specializes (laurentTable p i j) (s i j) := by
    intro i j
    have hh : Specializes (laurentTable p i j) (endpointTable p i j) := ⟨p i j,rfl,rfl⟩
    simpa only [he] using hh
  have hnum : ∀ r ∈ columns n, Specializes
      (numer (laurentTable p) (r++[n-1]) ((n-1)::C)).1
      (numer s (r++[n-1]) ((n-1)::C)).1 := by
    intro r hr
    have hh := numerAux_specializes p (phi (laurentTable p)) (phi (endpointTable p))
      (r++[n-1]) ((n-1)::C) (fun U V hU hlen =>
        phi_specializes_of_regular p U V (by
          change DiskLeadingInsertion.Regular (endpointTable p) U
          rw [he]
          exact hrProper r hr U hU hlen))
    simpa only [DiskPeriodBG.numer, he] using hh.1
  have hsource := DiskShiftFamily.diskSourceCanonical_specializes n (laurentTable p) s
    (actualPeriod (LaurentSeries K) n (laurentTable p)) (actualPeriod K n s)
    (fun r => (numer (laurentTable p) (r++[n-1]) ((n-1)::C)).1)
    (fun r => (numer s (r++[n-1]) ((n-1)::C)).1) hpair
    (fun r _ v _ => actual_period_specializes n _ _ hpair r v) hnum
  change CayleySoftRegular.Specializes (2 * weightedLower n (laurentTable p)
    (actualPeriod (LaurentSeries K) n (laurentTable p))
    (fun r => (numer (laurentTable p) (r++[n-1]) ((n-1)::C)).1))
    (2 * weightedLower n s (actualPeriod K n s)
      (fun r => (numer s (r++[n-1]) ((n-1)::C)).1)) at hsource
  rw [hz, mul_zero] at hsource
  have hh := BGRightCut140.specializes_unique hsource (specializes_zero (K := K))
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

end YMEYM.ActualPeriodAnchorExtension151
