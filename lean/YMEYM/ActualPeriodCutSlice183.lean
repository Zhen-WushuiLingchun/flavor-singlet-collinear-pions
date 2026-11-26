import YMEYM.ActualCutColumnSum181
import YMEYM.GeneralCutEndpoint179
import YMEYM.CollapsedExteriorDomain182
import YMEYM.ActualCutMatrixInverse180

set_option autoImplicit false
namespace YMEYM.ActualPeriodCutSlice183
noncomputable section
open DiskPeriodBG DiskKernelRows DiskActualPeriodSpecialization BGRightCut140
open ActualPeriodGeneralCut176 ActualCutColumnSum181
variable {K : Type*} [Field K] [CharZero K]

def cutSlice (s : ℕ → ℕ → K) (n : ℕ) (β I J X : List ℕ) : K :=
  ((I.permutations').map fun R => actualPeriod K n s β (X ++ R) *
    (numer s (R ++ [n - 1]) J).1).sum

/-- Literal lower BG numerator/kernel contraction on a named label set. -/
def leftPeriodBG (t : ℕ → ℕ → K) (E rho η : List ℕ) (q : ℕ) : K :=
  ((E.permutations').map fun γ =>
    (numer t ((1 :: rho) ++ [q]) (q :: 1 :: γ)).2 * (-Srec t γ η)).sum

private theorem right_word_perm (n : ℕ) (β I J γ : List ℕ)
    (hβ : β ∈ columns n) (hI : I.Subperm (hardLabels n))
    (hJ : J.Perm (I ++ [n - 1])) (hγ : γ.Perm ((hardLabels n).diff I)) :
    (J ++ (1 :: γ)).Perm (1 :: β ++ [n - 1]) := by
  have hp : (γ ++ I).Perm (hardLabels n) :=
    (SuffixColumnSum178.append_perm_iff_diff_perm hI (List.Perm.refl I)).mpr hγ
  have hb := hp.trans (List.mem_permutations'.mp hβ).symm
  have hfull : ((1 :: γ) ++ (I ++ [n - 1])).Perm (1 :: β ++ [n - 1]) := by
    simpa only [List.cons_append, List.append_assoc] using
      (hb.append_right [n - 1]).cons 1
  exact (hJ.append (List.Perm.refl (1 :: γ))).trans
    (List.perm_append_comm.trans hfull)

/-- The actual endpoint period equation on the exterior leading basis. -/
theorem endpoint_grouped (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β I J γ : List ℕ) (q : ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (hsub : I.Subperm (hardLabels n)) (h1I : 1 ∉ I)
    (hJ : J.Perm (I ++ [n - 1])) (hγ : γ.Perm ((hardLabels n).diff I))
    (hq : q ∉ 1 :: β ++ [n - 1])
    (hroot : sA s (1 :: β ++ [n - 1]) = 0)
    (hcut : sA s (I ++ [n - 1]) = 0)
    (hother : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n - 1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n - 1]).length →
      ¬ T.Perm (I ++ [n - 1]) → sA s T ≠ 0) :
    (cutNumer s I J (1 :: γ) (1 :: β) (n - 1) q).2 =
      ((((hardLabels n).diff I).permutations').map fun X =>
        cutSlice s n β I J X *
          (numer (collapsedTable s (I ++ [n - 1]) q)
            ((1 :: X) ++ [q]) (q :: 1 :: γ)).1).sum := by
  rw [GeneralCutEndpoint179.actual_period_cut_reconstruction_of_endpoint s n hn
    β I J (1 :: γ) q hβ hI h1I (by simp) hJ
    (right_word_perm n β I J γ hβ hsub hJ hγ) hq hroot hcut hother]
  exact weighted_cut_sum s (hardLabels n) I J (1 :: γ) 1 (n - 1) q
    List.nodup_range' hsub (actualPeriod K n s β)

private theorem exterior_domain (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β I : List ℕ) (q : ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (hsub : I.Subperm (hardLabels n))
    (hq : q ∉ 1 :: β ++ [n - 1])
    (hother : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n - 1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n - 1]).length →
      ¬ T.Perm (I ++ [n - 1]) → sA s T ≠ 0) :
    let E := (hardLabels n).diff I
    E.Nodup ∧ 1 ∉ E ∧ q ∉ 1 :: E ∧
      ∀ γ ∈ E.permutations', DiskLeadingInsertion.Regular
        (collapsedTable s (I ++ [n - 1]) q) (1 :: γ) := by
  have h1 : 1 ∉ hardLabels n := by
    intro h
    have hm := List.mem_range'_1.mp h
    omega
  have ha : n - 1 ∉ 1 :: hardLabels n := by
    intro h
    rcases List.mem_cons.mp h with he | hm
    · omega
    · have hh := List.mem_range'_1.mp hm
      omega
  have hp : (1 :: hardLabels n ++ [n - 1]).Perm (1 :: β ++ [n - 1]) :=
    ((List.mem_permutations'.mp hβ).symm.append_right [n - 1]).cons 1
  have hqH : q ∉ (1 :: hardLabels n) ++ [n - 1] :=
    fun h => hq (hp.mem_iff.mp h)
  have hH : (hardLabels n).Nodup := List.nodup_range'
  refine ⟨hH.diff, ?_, ?_, ?_⟩
  · exact fun h => h1 (List.diff_subset _ _ h)
  · intro h
    apply hqH
    apply List.mem_append_left
    rcases List.mem_cons.mp h with he | hm
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (List.diff_subset _ _ hm))
  · intro γ hγ
    exact CollapsedExteriorDomain182.collapsed_exterior_regular s (hardLabels n)
      I γ (n - 1) q List.nodup_range' h1 ha hqH hsub hI
      (List.mem_permutations'.mp hγ) hother

/-- Cancel the actual exterior leading BG matrix. Every remaining factor
on the right is an explicitly defined lower BG numerator and kernel. -/
theorem actual_period_slice_extracted (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β I J η : List ℕ) (q : ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (hsub : I.Subperm (hardLabels n)) (h1I : 1 ∉ I)
    (hJ : J.Perm (I ++ [n - 1])) (hη : η.Perm ((hardLabels n).diff I))
    (hq : q ∉ 1 :: β ++ [n - 1])
    (hroot : sA s (1 :: β ++ [n - 1]) = 0)
    (hcut : sA s (I ++ [n - 1]) = 0)
    (hother : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n - 1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n - 1]).length →
      ¬ T.Perm (I ++ [n - 1]) → sA s T ≠ 0) :
    cutSlice s n β I J η =
      ((((hardLabels n).diff I).permutations').map fun γ =>
        (cutNumer s I J (1 :: γ) (1 :: β) (n - 1) q).2 *
          (-Srec (collapsedTable s (I ++ [n - 1]) q) γ η)).sum := by
  obtain ⟨hE, h1E, hqE, hr⟩ := exterior_domain s n hn β I q hβ hI hsub hq hother
  rw [← ActualCutMatrixInverse180.actual_numer_coefficient_extract
    (collapsedTable s (I ++ [n - 1]) q) ((hardLabels n).diff I) q
    hE h1E hqE hr (cutSlice s n β I J) η (List.mem_permutations'.mpr hη)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro γ hγ
  rw [← endpoint_grouped s n hn β I J γ q hβ hI hsub h1I hJ
    (List.mem_permutations'.mp hγ) hq hroot hcut hother]

/-- One-sided cut of the actual large polynomial period, with the lower
factor displayed as its literal BG/KLT contraction on exterior labels. -/
theorem actual_period_one_sided_cut_BG (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β I J η : List ℕ) (q : ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (hsub : I.Subperm (hardLabels n)) (h1I : 1 ∉ I)
    (hJ : J.Perm (I ++ [n - 1])) (hη : η.Perm ((hardLabels n).diff I))
    (hq : q ∉ 1 :: β ++ [n - 1])
    (hroot : sA s (1 :: β ++ [n - 1]) = 0)
    (hcut : sA s (I ++ [n - 1]) = 0)
    (hother : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n - 1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n - 1]).length →
      ¬ T.Perm (I ++ [n - 1]) → sA s T ≠ 0) :
    cutSlice s n β I J η =
      if (β.drop (β.length - I.length)).Perm I then
        (numer s (β.drop (β.length - I.length) ++ [n - 1]) J).1 *
          leftPeriodBG (collapsedTable s (I ++ [n - 1]) q)
            ((hardLabels n).diff I) (β.take (β.length - I.length)) η q +
        (numer s (β.drop (β.length - I.length) ++ [n - 1]) J).2 *
          (if β.take (β.length - I.length) = η then 1 else 0)
      else 0 := by
  have hlen : I.length ≤ β.length := by
    have hi := hsub.length_le
    have hb := (List.mem_permutations'.mp hβ).length_eq
    omega
  rw [actual_period_slice_extracted s n hn β I J η q hβ hI hsub h1I hJ hη
    hq hroot hcut hother]
  by_cases hs : (β.drop (β.length - I.length)).Perm I
  · have hrho : (β.take (β.length - I.length)).Perm ((hardLabels n).diff I) :=
      (SuffixColumnSum178.append_perm_iff_diff_perm hsub hs).mp
        (by simpa only [List.take_append_drop] using (List.mem_permutations'.mp hβ))
    obtain ⟨hE, h1E, hqE, hr⟩ := exterior_domain s n hn β I q hβ hI hsub hq hother
    have hm := ActualCutMatrixInverse180.actual_numer_mul_neg_kernel
      (collapsedTable s (I ++ [n - 1]) q) ((hardLabels n).diff I) q
      hE h1E hqE hr (β.take (β.length - I.length)) η
      (List.mem_permutations'.mpr hrho) (List.mem_permutations'.mpr hη)
    simp_rw [cutNumer_cons s I J _ β 1 (n - 1) q hlen,
      ite_eq_left hs, truncatedProduct, add_mul, mul_assoc,
      List.sum_map_add, List.sum_map_mul_left]
    rw [hm]
    unfold leftPeriodBG
    ring
  · simp_rw [cutNumer_cons s I J _ β 1 (n - 1) q hlen,
      ite_eq_right hs]
    simp

end
end YMEYM.ActualPeriodCutSlice183
