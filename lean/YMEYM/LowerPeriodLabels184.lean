import YMEYM.BGLabelTransport144

/-! Identify the relabelled smaller period with the lower hard-label permutation sum. -/
set_option autoImplicit false

namespace YMEYM.LowerPeriodLabels184

open DiskPeriodBG DiskKernelRows DiskActualPeriodSpecialization BGLabelTransport144

variable {K : Type*} [Field K] [CharZero K]

/-- On the explicit regular domain, the lower relabelled BG/KLT contraction
is the actual smaller period.  This theorem covers `m ≥ 4`. -/
theorem actual_period_lower_label_dictionary
    (e : ℕ → ℕ) (he : Function.Injective e) (h1 : e 1 = 1)
    (s : ℕ → ℕ → K) (m : ℕ) (hm : 4 ≤ m)
    (β δ : List ℕ) (hβ : β ∈ columns m) (hδ : δ ∈ columns m)
    (E : List ℕ) (hE : (hardLabels m).map e = E)
    (q : ℕ) (hq : q = e (m - 1))
    (hr : DiskLeadingInsertion.Regular s ((1 :: β).map e)) :
    actualPeriod K m (pullback e s) β δ =
      (E.permutations'.map fun γ =>
        (numer s (1 :: β.map e ++ [q]) (q :: 1 :: γ)).2 *
          (-Srec s γ (δ.map e))).sum := by
  subst q
  rw [actual_period_relabel_on_regular e he h1 s m hm β δ hβ hδ hr]
  have hperm : (columns m).map (List.map e) = E.permutations' := by
    simpa only [columns, List.map_permutations'] using congrArg List.permutations' hE
  rw [← hperm]
  simp only [List.map_map, Function.comp_def]

end YMEYM.LowerPeriodLabels184
