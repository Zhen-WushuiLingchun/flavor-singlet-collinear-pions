import YMEYM.ActualPeriodCutSlice183
import YMEYM.LowerPeriodLabels184
import YMEYM.ExteriorLabelEquivalence185
import YMEYM.LowerPeriodThreePoint187

set_option autoImplicit false
namespace YMEYM.ActualLowerPeriodIdentification186
noncomputable section
open DiskPeriodBG DiskKernelRows DiskActualPeriodSpecialization BGLabelTransport144
open ActualPeriodCutSlice183
variable {K : Type*} [Field K] [CharZero K]

/-- The actual lower BG/KLT factor on any nonempty exterior label set is
the actual polynomial period at standard labels. The relabeling and both
standard words are constructed, not assumed. -/
theorem lower_period_standard_labels (t : ℕ → ℕ → K)
    (E rho eta : List ℕ) (q : ℕ) (hE : E.Nodup) (hne : E ≠ [])
    (h1 : 1 ∉ E) (hq : q ∉ 1 :: E) (hrho : rho.Perm E) (heta : eta.Perm E)
    (hr : DiskLeadingInsertion.Regular t (1 :: rho)) :
    ∃ e : ℕ → ℕ, ∃ r d : List ℕ,
      Function.Injective e ∧ e 1 = 1 ∧ e (E.length + 2) = q ∧
      (hardLabels (E.length + 3)).map e = E ∧
      r ∈ columns (E.length + 3) ∧ d ∈ columns (E.length + 3) ∧
      r.map e = rho ∧ d.map e = eta ∧
      leftPeriodBG t E rho eta q =
        actualPeriod K (E.length + 3) (pullback e t) r d := by
  obtain ⟨e, he, he1, heq, heE⟩ :=
    ExteriorLabelEquivalence185.exterior_label_injection E hE h1 q hq
  have hmap : (hardLabels (E.length + 3)).map e = E := by
    simpa only [hardLabels, Nat.add_sub_cancel] using heE
  have hperms : (columns (E.length + 3)).map (List.map e) = E.permutations' := by
    simpa only [columns, List.map_permutations'] using congrArg List.permutations' hmap
  have hR : rho ∈ (columns (E.length + 3)).map (List.map e) := by
    rw [hperms]
    exact List.mem_permutations'.mpr hrho
  have hD : eta ∈ (columns (E.length + 3)).map (List.map e) := by
    rw [hperms]
    exact List.mem_permutations'.mpr heta
  obtain ⟨r, hrmem, hrmap⟩ := List.mem_map.mp hR
  obtain ⟨d, hdmem, hdmap⟩ := List.mem_map.mp hD
  refine ⟨e, r, d, he, he1, heq, hmap, hrmem, hdmem, hrmap, hdmap, ?_⟩
  have hm : 4 ≤ E.length + 3 := by
    have hp := List.length_pos_of_ne_nil hne
    omega
  have hqe : q = e (E.length + 3 - 1) := by
    simpa only [show E.length + 3 - 1 = E.length + 2 by omega] using heq.symm
  have hr' : DiskLeadingInsertion.Regular t ((1 :: r).map e) := by
    simpa only [List.map_cons, he1, hrmap] using hr
  have hdict := LowerPeriodLabels184.actual_period_lower_label_dictionary
    e he he1 t (E.length + 3) hm r d hrmem hdmem E hmap q hqe hr'
  simpa only [hrmap, hdmap, leftPeriodBG, List.cons_append] using hdict.symm

/-- Identification with the actual smaller period for every exterior set,
including its three-point empty-basis boundary. -/
theorem lower_period_standard_labels_all (t : ℕ → ℕ → K)
    (E rho eta : List ℕ) (q : ℕ) (hE : E.Nodup)
    (h1 : 1 ∉ E) (hq : q ∉ 1 :: E) (hrho : rho.Perm E) (heta : eta.Perm E)
    (hr : DiskLeadingInsertion.Regular t (1 :: rho)) :
    ∃ e : ℕ → ℕ, ∃ r d : List ℕ,
      Function.Injective e ∧ e 1 = 1 ∧ e (E.length + 2) = q ∧
      (hardLabels (E.length + 3)).map e = E ∧
      r ∈ columns (E.length + 3) ∧ d ∈ columns (E.length + 3) ∧
      r.map e = rho ∧ d.map e = eta ∧
      leftPeriodBG t E rho eta q =
        actualPeriod K (E.length + 3) (pullback e t) r d := by
  by_cases hnil : E = []
  · subst E
    have hrnil : rho = [] := List.perm_nil.mp hrho
    have hdnil : eta = [] := List.perm_nil.mp heta
    subst rho
    subst eta
    obtain ⟨e, he, he1, heq, _⟩ :=
      ExteriorLabelEquivalence185.exterior_label_injection [] hE h1 q hq
    refine ⟨e, [], [], he, he1, heq, ?_, ?_, ?_, rfl, rfl, ?_⟩
    · simp [hardLabels]
    · simp [columns, hardLabels]
    · simp [columns, hardLabels]
    · simp [leftPeriodBG, LowerPeriodThreePoint187.numer_two_snd_zero,
        LowerPeriodThreePoint187.actual_period_three_empty_zero]
  · exact lower_period_standard_labels t E rho eta q hE hnil h1 hq hrho heta hr

/-- Supported one-sided cut with the actual smaller polynomial period.
All standard labels and words are produced by the theorem, including the
three-point case. -/
theorem actual_period_supported_cut (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β I J eta : List ℕ) (q : ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (hsub : I.Subperm (hardLabels n)) (h1I : 1 ∉ I)
    (hJ : J.Perm (I ++ [n - 1])) (heta : eta.Perm ((hardLabels n).diff I))
    (hs : (β.drop (β.length - I.length)).Perm I)
    (hq : q ∉ 1 :: β ++ [n - 1])
    (hroot : sA s (1 :: β ++ [n - 1]) = 0)
    (hcut : sA s (I ++ [n - 1]) = 0)
    (hother : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n - 1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n - 1]).length →
      ¬ T.Perm (I ++ [n - 1]) → sA s T ≠ 0) :
    let E := (hardLabels n).diff I
    let rho := β.take (β.length - I.length)
    let tau := β.drop (β.length - I.length)
    let t := BGRightCut140.collapsedTable s (I ++ [n - 1]) q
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
  let t := BGRightCut140.collapsedTable s (I ++ [n - 1]) q
  have hH : (hardLabels n).Nodup := List.nodup_range'
  have hE : E.Nodup := hH.diff
  have h1H : 1 ∉ hardLabels n := by
    intro h
    have hh := List.mem_range'_1.mp h
    omega
  have haH : n - 1 ∉ 1 :: hardLabels n := by
    intro h
    rcases List.mem_cons.mp h with he | hm
    · omega
    · have hh := List.mem_range'_1.mp hm
      omega
  have hp : (1 :: hardLabels n ++ [n - 1]).Perm (1 :: β ++ [n - 1]) :=
    ((List.mem_permutations'.mp hβ).symm.append_right [n - 1]).cons 1
  have hqH : q ∉ (1 :: hardLabels n) ++ [n - 1] :=
    fun h => hq (hp.mem_iff.mp h)
  have h1E : 1 ∉ E := fun h => h1H (List.diff_subset _ _ h)
  have hqE : q ∉ 1 :: E := by
    intro h
    apply hqH
    apply List.mem_append_left
    rcases List.mem_cons.mp h with he | hm
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (List.diff_subset _ _ hm))
  have hrho : rho.Perm E :=
    (SuffixColumnSum178.append_perm_iff_diff_perm hsub hs).mp
      (by simpa only [rho, List.take_append_drop] using (List.mem_permutations'.mp hβ))
  have hr : DiskLeadingInsertion.Regular t (1 :: rho) :=
    CollapsedExteriorDomain182.collapsed_exterior_regular s (hardLabels n) I rho
      (n - 1) q hH h1H haH hqH hsub hI hrho hother
  obtain ⟨e, r, d, he, he1, heq, heE, hrmem, hdmem, hrmap, hdmap, hvalue⟩ :=
    lower_period_standard_labels_all t E rho eta q hE h1E hqE hrho heta hr
  refine ⟨e, r, d, he, he1, heq, heE, hrmem, hdmem, hrmap, hdmap, ?_⟩
  have hc := actual_period_one_sided_cut_BG s n hn β I J eta q hβ hI hsub h1I
    hJ heta hq hroot hcut hother
  rw [ite_eq_left hs] at hc
  rw [← hvalue]
  exact hc

end
end YMEYM.ActualLowerPeriodIdentification186
