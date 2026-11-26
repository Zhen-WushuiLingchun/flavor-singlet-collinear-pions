import YMEYM.ActualPeriodCutPath146
import YMEYM.CanonicalFoldedRow139

set_option autoImplicit false
namespace YMEYM.ActualPeriodFoldedBoundary149
open DiskPeriodBG DiskKernelRows DiskActualPeriodSpecialization DiskPionWeightedLimit
open CanonicalSuffixSupport139 CanonicalFoldedRow139 CanonicalIntervalPhase133
open DiskAmputatedSine085
variable {K : Type*} [Field K] [CharZero K]

theorem actual_weighted_right_block_zero (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (s : ℕ → ℕ → K) (C : List ℕ) (hC : C.Perm (hardLabels n))
    (hroot : sA s (1 :: hardLabels n ++ [n-1]) = 0)
    (hcut : sA s (hardLabels n ++ [n-1]) = 0)
    (hother : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n-1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n-1]).length →
      ¬ T.Perm (δ ++ [n-1]) → sA s T ≠ 0) :
    weightedLower n s (actualPeriod K n s)
      (fun r => (numer s (r ++ [n-1]) ((n-1)::C)).1) = 0 := by
  have hH : hardLabels n ∈ columns n := List.mem_permutations'.mpr (List.Perm.refl _)
  have hp : ∀ r ∈ columns n, r.Perm (hardLabels n) := by
    intro r hr
    exact List.mem_permutations'.mp hr
  have hrec : ∀ r ∈ columns n,
      (numer s (r ++ [n-1]) ((n-1)::C)).2 =
        ((columns n).map fun t => actualPeriod K n s r t *
          (numer s (t ++ [n-1]) ((n-1)::C)).1).sum := by
    intro r hr
    have hri := DiskLeadingDuality.sA_perm s ((hp r hr).append_right [n-1])
    have hra := DiskLeadingDuality.sA_perm s (((hp r hr).cons 1).append_right [n-1])
    exact ActualPeriodCutPath146.actual_period_root_cut_of_endpoint s n hn4 r C hr
      (hC.trans (hp r hr).symm) (hra.trans hroot) (hri.trans hcut) hother
  have hproper : ProperRegular s (hardLabels n ++ [n-1]) := by
    intro U hU hlen T hT hT2
    have hsub := (hT.trans hU).trans (List.sublist_cons_self 1 (hardLabels n ++ [n-1]))
    have hlt : T.length < (hardLabels n ++ [n-1]).length :=
      lt_of_le_of_lt hT.length_le hlen
    apply hother (hardLabels n) hH T hsub hT2
      (by simp only [List.length_append, List.length_cons] at *; omega)
    intro ht
    have he := ht.length_eq
    omega
  have hB : ((n-1)::C).Perm (hardLabels n ++ [n-1]) := by
    exact (hC.cons (n-1)).trans (by
      simpa using (List.perm_append_comm (l₁ := [n-1]) (l₂ := hardLabels n)))
  have hproperB := ActualPeriodReconstruction137.proper_regular_perm s hB.symm hproper
  have hrootB := (DiskLeadingDuality.sA_perm s hB).trans hcut
  have hI : interval 2 (n-2) = hardLabels n := by
    unfold interval hardLabels
    congr 1
  have hzero := cutRow_interval_zero n 2 (n-2) hn hn4 (by omega) (by omega)
    (by omega) s ((n-1)::C) [] (by simp [outerLow, outerHigh])
    (by simpa only [hI] using hB) hproperB hrootB
  rw [hI] at hzero
  calc
    _ = ((columns n).map fun r => K3row n s r *
          (numer s (r ++ [n-1]) ((n-1)::C)).1).sum +
        (1/6 : K) * ((columns n).map fun r => K1row n s r *
          (numer s (r ++ [n-1]) ((n-1)::C)).2).sum := by
      unfold weightedLower
      congr 2
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hr
      rw [← hrec r hr]
    _ = cutRow n s ((n-1)::C) [] (hardLabels n) := by
      simp only [cutRow, List.nil_append, columns, List.sum_map_add,
        div_eq_mul_inv, List.sum_map_mul_right]
      ring
    _ = 0 := hzero

end YMEYM.ActualPeriodFoldedBoundary149
