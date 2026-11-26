import YMEYM.ActualLowerPeriodIdentification186

set_option autoImplicit false
namespace YMEYM.ActualCutFixedLabels192
noncomputable section
open DiskPeriodBG DiskKernelRows DiskActualPeriodSpecialization BGLabelTransport144
open ActualPeriodCutSlice183
variable {K : Type*} [Field K] [CharZero K]

/-- The smaller actual period dictionary uses labels fixed independently of
the scalar table. This includes the three-point empty exterior boundary. -/
theorem lower_period_fixed_labels (t : ℕ → ℕ → K)
    (E rho eta : List ℕ) (q : ℕ) (e : ℕ → ℕ) (r d : List ℕ)
    (he : Function.Injective e) (he1 : e 1 = 1) (heq : e (E.length + 2) = q)
    (hmap : (hardLabels (E.length + 3)).map e = E)
    (hrmem : r ∈ columns (E.length + 3)) (hdmem : d ∈ columns (E.length + 3))
    (hrmap : r.map e = rho) (hdmap : d.map e = eta)
    (hrho : rho.Perm E) (heta : eta.Perm E)
    (hr : DiskLeadingInsertion.Regular t (1 :: rho)) :
    leftPeriodBG t E rho eta q =
      actualPeriod K (E.length + 3) (pullback e t) r d := by
  by_cases hnil : E = []
  · subst E
    have hrnil : rho = [] := List.perm_nil.mp hrho
    have hdnil : eta = [] := List.perm_nil.mp heta
    have hr0 : r = [] := List.map_eq_nil_iff.mp (hrmap.trans hrnil)
    have hd0 : d = [] := List.map_eq_nil_iff.mp (hdmap.trans hdnil)
    subst rho
    subst eta
    subst r
    subst d
    simp [leftPeriodBG, LowerPeriodThreePoint187.numer_two_snd_zero,
      LowerPeriodThreePoint187.actual_period_three_empty_zero]
  · have hm : 4 ≤ E.length + 3 := by
      have hp := List.length_pos_of_ne_nil hnil
      omega
    have hqe : q = e (E.length + 3 - 1) := by
      simpa only [show E.length + 3 - 1 = E.length + 2 by omega] using heq.symm
    have hr' : DiskLeadingInsertion.Regular t ((1 :: r).map e) := by
      simpa only [List.map_cons, he1, hrmap] using hr
    have hdict := LowerPeriodLabels184.actual_period_lower_label_dictionary
      e he he1 t (E.length + 3) hm r d hrmem hdmem E hmap q hqe hr'
    simpa only [hrmap, hdmap, leftPeriodBG, List.cons_append] using hdict.symm

/-- Standard labels and words can be chosen before any kinematic table or
formal deformation is specified. -/
theorem exterior_words_fixed (E rho eta : List ℕ) (q : ℕ) (hE : E.Nodup)
    (h1 : 1 ∉ E) (hq : q ∉ 1 :: E) (hrho : rho.Perm E) (heta : eta.Perm E) :
    ∃ e : ℕ → ℕ, ∃ r d : List ℕ,
      Function.Injective e ∧ e 1 = 1 ∧ e (E.length + 2) = q ∧
      (hardLabels (E.length + 3)).map e = E ∧
      r ∈ columns (E.length + 3) ∧ d ∈ columns (E.length + 3) ∧
      r.map e = rho ∧ d.map e = eta := by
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
  exact ⟨e, r, d, he, he1, heq, hmap, hrmem, hdmem, hrmap, hdmap⟩

end
end YMEYM.ActualCutFixedLabels192
