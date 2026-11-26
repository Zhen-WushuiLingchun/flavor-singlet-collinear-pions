import YMEYM.ActualPeriodDegenerateCut193
import YMEYM.CanonicalLeadingCutRow194
import YMEYM.CanonicalCutRowZero199

set_option autoImplicit false
namespace YMEYM.CanonicalPeriodCutContraction197
noncomputable section
open DiskPeriodBG DiskKernelRows ActualPeriodCutSlice183
open ActualCutSpecialization190 ActualCutFixedLabels192
open ActualPeriodDegenerateCut193 DiskActualPeriodSpecialization BGLabelTransport144
open CanonicalSuffixSupport139
variable {K : Type*} [Field K] [CharZero K]

/-- Literal canonical source contraction with one actual right BG column. -/
def bgCutContraction (s : ℕ → ℕ → K) (n : ℕ) (I J eta : List ℕ) : K :=
  ((I.permutations').map fun tau =>
    K3row n s (eta ++ tau) * (numer s (tau ++ [n - 1]) J).1).sum +
  (1 / 6 : K) * ((columns n).map fun beta =>
    K1row n s beta * cutSlice s n beta I J eta).sum

private theorem append_lower_factor (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (I J rho eta : List ℕ) (hI : I ≠ []) (hsub : I.Subperm (hardLabels n))
    (hJ : J.Perm (I ++ [n - 1]))
    (hrho : rho.Perm ((hardLabels n).diff I))
    (heta : eta.Perm ((hardLabels n).diff I))
    (hroot : sA s (1 :: hardLabels n ++ [n - 1]) = 0)
    (hcut : sA s (I ++ [n - 1]) = 0)
    (hright : DiskAmputatedSine085.ProperRegular s (I ++ [n - 1])) :
    ∃ ell : K, ∀ tau ∈ I.permutations',
      cutSlice s n (rho ++ tau) I J eta =
        (numer s (tau ++ [n - 1]) J).1 * ell +
        (numer s (tau ++ [n - 1]) J).2 * (if rho = eta then 1 else 0) := by
  let E := (hardLabels n).diff I
  have hH : (hardLabels n).Nodup := List.nodup_range'
  have h1H : 1 ∉ hardLabels n := by
    intro h
    have hh := List.mem_range'_1.mp h
    omega
  have hq : n ∉ 1 :: hardLabels n ++ [n - 1] := by
    intro h
    rcases List.mem_cons.mp h with he | hm
    · omega
    · rcases List.mem_append.mp hm with hm | he
      · have hi := List.mem_range'_1.mp hm
        omega
      · have hi := List.mem_singleton.mp he
        omega
  have h1E : 1 ∉ E := fun h => h1H (List.diff_subset _ _ h)
  have hqE : n ∉ 1 :: E := by
    intro h
    apply hq
    apply List.mem_append_left
    rcases List.mem_cons.mp h with he | hm
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (List.diff_subset _ _ hm))
  obtain ⟨e, r, d, he, he1, heq, heE, hrmem, hdmem, hrmap, hdmap⟩ :=
    exterior_words_fixed E rho eta n hH.diff h1E hqE hrho heta
  refine ⟨actualPeriod K (E.length + 3)
    (pullback e (BGRightCut140.collapsedTable s (I ++ [n - 1]) n)) r d, ?_⟩
  intro tau htau
  have htp := List.mem_permutations'.mp htau
  have hbeta : (rho ++ tau) ∈ columns n :=
    List.mem_permutations'.mpr ((SuffixColumnSum178.append_perm_iff_diff_perm hsub htp).mpr hrho)
  have hlen : (rho ++ tau).length - I.length = rho.length := by
    simp only [List.length_append, htp.length_eq, Nat.add_sub_cancel]
  have ht : (rho ++ tau).take ((rho ++ tau).length - I.length) = rho := by
    rw [hlen, List.take_left]
  have hd : (rho ++ tau).drop ((rho ++ tau).length - I.length) = tau := by
    rw [hlen, List.drop_left]
  have hc := supported_cut_fixed s n hn (rho ++ tau) I J eta n hbeta hI hsub hJ heta
    (by simpa only [hd] using htp) hq hroot hcut hright e r d he he1 heq heE hrmem hdmem
    (by simpa only [ht] using hrmap) hdmap
  simpa only [identifiedRHS, ht, hd] using hc

/-- The actual period term reduces to the literal cubic canonical cut row.
The lower-period contribution vanishes by the proved leading canonical row. -/
theorem contraction_eq_cutRow (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (I J eta : List ℕ) (hInodup : I.Nodup) (hI : I ≠ [])
    (hsub : I.Subperm (hardLabels n)) (hJ : J.Perm (I ++ [n - 1]))
    (heta : eta.Perm ((hardLabels n).diff I))
    (hroot : sA s (1 :: hardLabels n ++ [n - 1]) = 0)
    (hcut : sA s (I ++ [n - 1]) = 0)
    (hright : DiskAmputatedSine085.ProperRegular s (I ++ [n - 1])) :
    bgCutContraction s n I J eta = cutRow n s J eta I := by
  let E := (hardLabels n).diff I
  let S : List ℕ → K := fun rho => ((I.permutations').map fun tau =>
    K1row n s (rho ++ tau) * (numer s (tau ++ [n - 1]) J).2).sum
  have hrJ : DiskAmputatedSine085.ProperRegular s J :=
    ActualPeriodReconstruction137.proper_regular_perm s hJ.symm hright
  have hzJ : sA s J = 0 := by rw [DiskLeadingDuality.sA_perm s hJ, hcut]
  have hinner : ∀ rho ∈ E.permutations',
      ((I.permutations').map fun tau =>
        K1row n s (rho ++ tau) * cutSlice s n (rho ++ tau) I J eta).sum =
        if rho = eta then S rho else 0 := by
    intro rho hrho
    have hrhop := List.mem_permutations'.mp hrho
    obtain ⟨ell, hell⟩ := append_lower_factor s n hn I J rho eta hI hsub hJ
      hrhop heta hroot hcut hright
    have hl := CanonicalLeadingCutRow194.canonicalLeadingRow_zero_of_exterior_perm
      n hn s J rho I hInodup hI hsub hrhop hJ hrJ hzJ
    calc
      _ = ((I.permutations').map fun tau =>
        K1row n s (rho ++ tau) *
          ((numer s (tau ++ [n - 1]) J).1 * ell +
          (numer s (tau ++ [n - 1]) J).2 * (if rho = eta then 1 else 0))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro tau htau
        rw [hell tau htau]
      _ = (((I.permutations').map fun tau =>
        K1row n s (rho ++ tau) * (numer s (tau ++ [n - 1]) J).1).sum) * ell +
        S rho * (if rho = eta then 1 else 0) := by
        simp only [S, mul_add, ← mul_assoc, List.sum_map_add, List.sum_map_mul_right]
      _ = _ := by
        rw [hl]
        split_ifs <;> simp
  have hsum : ((columns n).map fun beta =>
      K1row n s beta * cutSlice s n beta I J eta).sum = S eta := by
    have hs : ((columns n).map fun beta =>
        K1row n s beta * cutSlice s n beta I J eta).sum =
        (((hardLabels n).permutations').map fun beta =>
          if (beta.drop (beta.length - I.length)).Perm I then
            K1row n s (beta.take (beta.length - I.length) ++ beta.drop (beta.length - I.length)) *
              cutSlice s n (beta.take (beta.length - I.length) ++ beta.drop (beta.length - I.length)) I J eta
          else 0).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro beta hbeta
      by_cases hsup : (beta.drop (beta.length - I.length)).Perm I
      · simp only [ite_eq_left hsup, List.take_append_drop]
      · rw [nonsupported_cut_zero s n hn beta I J eta hbeta hI hsub hJ heta
          hsup hroot hcut hright]
        simp only [ite_eq_right hsup, mul_zero]
    rw [hs, SuffixColumnSum178.suffix_column_sum (hardLabels n) I List.nodup_range' hsub
      (fun rho tau => K1row n s (rho ++ tau) * cutSlice s n (rho ++ tau) I J eta)]
    have he : (((hardLabels n).diff I).permutations'.map fun rho =>
        ((I.permutations').map fun tau =>
          K1row n s (rho ++ tau) * cutSlice s n (rho ++ tau) I J eta).sum).sum =
        (E.permutations'.map fun rho => if rho = eta then S rho else 0).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      exact hinner
    rw [he]
    have hEn : E.Nodup := (List.nodup_range' : (hardLabels n).Nodup).diff
    have hPn : E.permutations'.Nodup :=
      (List.permutations_perm_permutations' E).nodup (List.nodup_permutations E hEn)
    rw [← List.sum_toFinset _ hPn]
    have het : eta.Perm E := heta
    simp [List.mem_toFinset, het]
  unfold bgCutContraction
  rw [hsum]
  simp only [cutRow, S, div_eq_mul_inv, List.sum_map_add, List.sum_map_mul_right]
  ring

/-- The canonical source cut contraction vanishes on every marked hard
subalphabet, using the actual period cut and actual BG Ward rows. -/
theorem canonical_BG_cut_contraction (s : ℕ → ℕ → K) (n : ℕ)
    (hn : Even n) (hn4 : 4 ≤ n) (I J eta : List ℕ)
    (hInodup : I.Nodup) (hI : I ≠ []) (hsub : I.Subperm (hardLabels n))
    (hJ : J.Perm (I ++ [n - 1])) (heta : eta.Perm ((hardLabels n).diff I))
    (hroot : sA s (1 :: hardLabels n ++ [n - 1]) = 0)
    (hcut : sA s (I ++ [n - 1]) = 0)
    (hright : DiskAmputatedSine085.ProperRegular s (I ++ [n - 1])) :
    bgCutContraction s n I J eta = 0 := by
  rw [contraction_eq_cutRow s n hn4 I J eta hInodup hI hsub hJ heta hroot hcut hright]
  apply CanonicalCutRowZero199.cutRow_zero n hn hn4 s J eta I hInodup hI hsub heta hJ
  · exact ActualPeriodReconstruction137.proper_regular_perm s hJ.symm hright
  · rw [DiskLeadingDuality.sA_perm s hJ, hcut]

end
end YMEYM.CanonicalPeriodCutContraction197
