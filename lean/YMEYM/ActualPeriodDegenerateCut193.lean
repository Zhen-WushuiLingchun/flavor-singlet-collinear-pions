import YMEYM.GenericCutDeformation191
import YMEYM.ActualCutSpecialization190
import YMEYM.ActualCutFixedLabels192

set_option autoImplicit false
namespace YMEYM.ActualPeriodDegenerateCut193
noncomputable section
open DiskPeriodBG DiskKernelRows DiskActualPeriodSpecialization
open BGRightCut140 BGLabelTransport144 ActualPeriodCutSlice183
open ActualCutSpecialization190 ActualCutFixedLabels192 CayleySoftRegular
variable {K : Type*} [Field K] [CharZero K]

private theorem one_not_hard (n : ℕ) : 1 ∉ hardLabels n := by
  intro h
  have hh := List.mem_range'_1.mp h
  omega

private theorem last_not_hard (n : ℕ) (hn : 4 ≤ n) : n - 1 ∉ 1 :: hardLabels n := by
  intro h
  rcases List.mem_cons.mp h with he | hm
  · omega
  · have hh := List.mem_range'_1.mp hm
    omega

private theorem column_root_perm (n : ℕ) (β : List ℕ) (hβ : β ∈ columns n) :
    (1 :: β ++ [n - 1]).Perm (1 :: hardLabels n ++ [n - 1]) :=
  ((List.mem_permutations'.mp hβ).append_right [n - 1]).cons 1

/-- Actual supported cut with labels fixed before deformation. Only the
proper right-block channels must be regular at the endpoint; no exterior
or other large-word endpoint nonvanishing condition remains. -/
theorem supported_cut_fixed (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β I J eta : List ℕ) (q : ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (hsub : I.Subperm (hardLabels n))
    (hJ : J.Perm (I ++ [n - 1])) (heta : eta.Perm ((hardLabels n).diff I))
    (hsupp : (β.drop (β.length - I.length)).Perm I)
    (hq : q ∉ 1 :: hardLabels n ++ [n - 1])
    (hroot : sA s (1 :: hardLabels n ++ [n - 1]) = 0)
    (hcut : sA s (I ++ [n - 1]) = 0)
    (hright : DiskAmputatedSine085.ProperRegular s (I ++ [n - 1]))
    (e : ℕ → ℕ) (r d : List ℕ) (he : Function.Injective e) (he1 : e 1 = 1)
    (heq : e (((hardLabels n).diff I).length + 2) = q)
    (heE : (hardLabels (((hardLabels n).diff I).length + 3)).map e = (hardLabels n).diff I)
    (hrmem : r ∈ columns (((hardLabels n).diff I).length + 3))
    (hdmem : d ∈ columns (((hardLabels n).diff I).length + 3))
    (hrmap : r.map e = β.take (β.length - I.length)) (hdmap : d.map e = eta) :
    cutSlice s n β I J eta =
      identifiedRHS s n (((hardLabels n).diff I).length + 3)
        (β.drop (β.length - I.length)) J I (β.take (β.length - I.length)) eta q e r d := by
  obtain ⟨p, hep, hproot, hpcut, hpother⟩ :=
    GenericCutDeformation191.column_cut_path_exists s n hn I hI hsub hroot hcut
  have hpentries : ∀ i j, Specializes (laurentTable p i j) (s i j) := by
    intro i j
    rw [← hep]
    exact ⟨p i j, rfl, rfl⟩
  have h1I : 1 ∉ I := fun h => one_not_hard n (hsub.subset h)
  have hqβ : q ∉ 1 :: β ++ [n - 1] :=
    fun h => hq ((column_root_perm n β hβ).mem_iff.mp h)
  have hrho : (β.take (β.length - I.length)).Perm ((hardLabels n).diff I) :=
    (SuffixColumnSum178.append_perm_iff_diff_perm hsub hsupp).mp
      (by simpa only [List.take_append_drop] using (List.mem_permutations'.mp hβ))
  have hreg : DiskLeadingInsertion.Regular
      (collapsedTable (laurentTable p) (I ++ [n - 1]) q)
      (1 :: β.take (β.length - I.length)) :=
    CollapsedExteriorDomain182.collapsed_exterior_regular (laurentTable p)
      (hardLabels n) I (β.take (β.length - I.length)) (n - 1) q
      List.nodup_range' (one_not_hard n) (last_not_hard n hn) hq hsub hI hrho hpother
  have hv := lower_period_fixed_labels
    (collapsedTable (laurentTable p) (I ++ [n - 1]) q) ((hardLabels n).diff I)
    (β.take (β.length - I.length)) eta q e r d he he1 heq heE hrmem hdmem
    hrmap hdmap hrho heta hreg
  have hc := actual_period_one_sided_cut_BG (laurentTable p) n hn β I J eta q
    hβ hI hsub h1I hJ heta hqβ (hproot β hβ) hpcut hpother
  rw [if_pos hsupp, hv] at hc
  have htau : DiskAmputatedSine085.ProperRegular s
      (β.drop (β.length - I.length) ++ [n - 1]) :=
    ActualPeriodReconstruction137.proper_regular_perm s
      (hsupp.symm.append_right [n - 1]) hright
  apply endpoint_eq_of_laurent_eq (laurentTable p) s hpentries n
    (((hardLabels n).diff I).length + 3) β I J eta
    (β.drop (β.length - I.length)) (β.take (β.length - I.length)) q e r d
  · intro R hR
    exact ActualPeriodReconstruction137.proper_regular_perm s
      ((List.mem_permutations'.mp hR).symm.append_right [n - 1]) hright
  · exact htau
  · exact hc

/-- The actual non-supported period slice vanishes even when arbitrary
exterior channels vanish at the endpoint. -/
theorem nonsupported_cut_zero (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β I J eta : List ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (hsub : I.Subperm (hardLabels n))
    (hJ : J.Perm (I ++ [n - 1])) (heta : eta.Perm ((hardLabels n).diff I))
    (hsupp : ¬ (β.drop (β.length - I.length)).Perm I)
    (hroot : sA s (1 :: hardLabels n ++ [n - 1]) = 0)
    (hcut : sA s (I ++ [n - 1]) = 0)
    (hright : DiskAmputatedSine085.ProperRegular s (I ++ [n - 1])) :
    cutSlice s n β I J eta = 0 := by
  obtain ⟨p, hep, hproot, hpcut, hpother⟩ :=
    GenericCutDeformation191.column_cut_path_exists s n hn I hI hsub hroot hcut
  have h1I : 1 ∉ I := fun h => one_not_hard n (hsub.subset h)
  have hq : n ∉ 1 :: β ++ [n - 1] := by
    intro h
    have hh := (column_root_perm n β hβ).mem_iff.mp h
    rcases List.mem_cons.mp hh with he | hm
    · omega
    · rcases List.mem_append.mp hm with hm | he
      · have hi := List.mem_range'_1.mp hm
        omega
      · have hi := List.mem_singleton.mp he
        omega
  have hc := actual_period_one_sided_cut_BG (laurentTable p) n hn β I J eta n
    hβ hI hsub h1I hJ heta hq (hproot β hβ) hpcut hpother
  rw [if_neg hsupp] at hc
  have hrp : DiskAmputatedSine085.ProperRegular (endpointTable p) (I ++ [n - 1]) := by
    simpa only [hep] using hright
  have hspec := cutSlice_specializes_powerSeries p n β I J eta hrp
  rw [hep, hc] at hspec
  exact specializes_unique hspec specializes_zero

/-- Supported endpoint formula for the actual large and smaller periods.
The table, generic deformation, label injection, and standard words are
all concrete or constructed; no cut equality is an input. -/
theorem actual_period_supported_cut (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β I J eta : List ℕ) (q : ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (hsub : I.Subperm (hardLabels n))
    (hJ : J.Perm (I ++ [n - 1])) (heta : eta.Perm ((hardLabels n).diff I))
    (hsupp : (β.drop (β.length - I.length)).Perm I)
    (hq : q ∉ 1 :: hardLabels n ++ [n - 1])
    (hroot : sA s (1 :: hardLabels n ++ [n - 1]) = 0)
    (hcut : sA s (I ++ [n - 1]) = 0)
    (hright : DiskAmputatedSine085.ProperRegular s (I ++ [n - 1])) :
    let E := (hardLabels n).diff I
    let rho := β.take (β.length - I.length)
    let tau := β.drop (β.length - I.length)
    let t := collapsedTable s (I ++ [n - 1]) q
    ∃ e : ℕ → ℕ, ∃ r d : List ℕ,
      Function.Injective e ∧ e 1 = 1 ∧ e (E.length + 2) = q ∧
      (hardLabels (E.length + 3)).map e = E ∧
      r ∈ columns (E.length + 3) ∧ d ∈ columns (E.length + 3) ∧
      r.map e = rho ∧ d.map e = eta ∧
      cutSlice s n β I J eta =
        (numer s (tau ++ [n - 1]) J).1 *
          actualPeriod K (E.length + 3) (pullback e t) r d +
        (numer s (tau ++ [n - 1]) J).2 * (if rho = eta then 1 else 0) := by
  let E := (hardLabels n).diff I
  let rho := β.take (β.length - I.length)
  have hH : (hardLabels n).Nodup := List.nodup_range'
  have h1E : 1 ∉ E := fun h => one_not_hard n (List.diff_subset _ _ h)
  have hqE : q ∉ 1 :: E := by
    intro h
    apply hq
    apply List.mem_append_left
    rcases List.mem_cons.mp h with he | hm
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (List.diff_subset _ _ hm))
  have hrho : rho.Perm E :=
    (SuffixColumnSum178.append_perm_iff_diff_perm hsub hsupp).mp
      (by simpa only [rho, List.take_append_drop] using (List.mem_permutations'.mp hβ))
  obtain ⟨e, r, d, he, he1, heq, heE, hrmem, hdmem, hrmap, hdmap⟩ :=
    exterior_words_fixed E rho eta q hH.diff h1E hqE hrho heta
  refine ⟨e, r, d, he, he1, heq, heE, hrmem, hdmem, hrmap, hdmap, ?_⟩
  exact supported_cut_fixed s n hn β I J eta q hβ hI hsub hJ heta hsupp hq
    hroot hcut hright e r d he he1 heq heE hrmem hdmem hrmap hdmap

end
end YMEYM.ActualPeriodDegenerateCut193
