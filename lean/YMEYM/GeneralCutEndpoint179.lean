import YMEYM.ActualPeriodGeneralCut176
import YMEYM.ActualPeriodCutPath146

/-! Construct the formal path for a general marked channel at an actual endpoint. -/
set_option autoImplicit false

namespace YMEYM.GeneralCutEndpoint179

open DiskPeriodBG DiskKernelRows BGRightCut140 ChiralSoftRegular
open ActualPeriodGeneralCut176 ActualPeriodCutPath146
  DiskActualPeriodSpecialization

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem full_column_nodup (n : ℕ) (hn : 4 ≤ n)
    (β : List ℕ) (hβ : β ∈ columns n) :
    (1 :: β ++ [n - 1]).Nodup := by
  have hnd := DiskActualPeriodRepresentative.column_nodup n β hβ
  have hno := DiskActualPeriodRepresentative.row_no_anchor n β hβ
  have hlast : n - 1 ∉ β := by
    intro h
    have hm := List.mem_range'_1.mp ((List.mem_permutations'.mp hβ).mem_iff.mp h)
    omega
  change (1 :: (β ++ [n - 1])).Nodup
  exact List.nodup_cons.mpr ⟨by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hno h
    · have he := List.mem_singleton.mp h
      omega,
    hnd.append (by simp) (by simpa using hlast)⟩

/-- Actual endpoint version of the general marked-channel reconstruction.
The marked channel need not be a suffix of the integration row. -/
theorem actual_period_cut_reconstruction_of_endpoint
    (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β I J Y : List ℕ) (q : ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (h1I : 1 ∉ I) (hY : Y ≠ [])
    (hJ : J.Perm (I ++ [n - 1]))
    (hC : (J ++ Y).Perm (1 :: β ++ [n - 1]))
    (hq : q ∉ 1 :: β ++ [n - 1])
    (hroot : sA s (1 :: β ++ [n - 1]) = 0)
    (hcut : sA s (I ++ [n - 1]) = 0)
    (hother : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n - 1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n - 1]).length →
      ¬ T.Perm (I ++ [n - 1]) → sA s T ≠ 0) :
    (cutNumer s I J Y (1 :: β) (n - 1) q).2 =
      ((columns n).map fun δ => actualPeriod K n s β δ *
        (cutNumer s I J Y (1 :: δ) (n - 1) q).1).sum := by
  let A := 1 :: β ++ [n - 1]
  have hA : A.Nodup := full_column_nodup n hn β hβ
  have hA2 : 2 ≤ A.length := by
    dsimp [A]
    simp only [List.length_cons, List.length_append]
    omega
  have hJsub : J.Subperm A :=
    (List.sublist_append_left J Y).subperm.trans hC.subperm
  have hcutSub : (I ++ [n - 1]).Subperm A :=
    hJ.symm.subperm.trans hJsub
  obtain ⟨T, hTp, hTsub⟩ := hcutSub
  have hT2 : 2 ≤ T.length := by
    have hlen := hTp.length_eq
    have hIpos := List.length_pos_of_ne_nil hI
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  have hTA : T.length < A.length := by
    have hlen := hTp.length_eq
    have hJlen := hJ.length_eq
    have hClen := hC.length_eq
    have hYpos := List.length_pos_of_ne_nil hY
    dsimp [A]
    simp only [List.length_append, List.length_cons] at *
    omega
  have hcutT : sA s T = 0 := by
    rw [DiskLeadingDuality.sA_perm s hTp]
    exact hcut
  obtain ⟨p, U, hep, hU, hpRoot, hpCutT⟩ :=
    adjacent_cut_path_exists s A T hA hA2 hTsub hT2 hTA
      (by simpa only [A] using hroot) hcutT
  have hpCut : sA (laurentTable p) (I ++ [n - 1]) =
      inclusion (PowerSeries.X * U) := by
    calc
      sA (laurentTable p) (I ++ [n - 1]) =
          sA (laurentTable p) T :=
        (DiskLeadingDuality.sA_perm (laurentTable p) hTp).symm
      _ = inclusion (PowerSeries.X * U) := hpCutT
  have ho : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n - 1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n - 1]).length →
      ¬ T.Perm (I ++ [n - 1]) → sA (endpointTable p) T ≠ 0 := by
    simpa only [hep] using hother
  have hr := actual_period_cut_reconstruction p n hn β I J Y q hβ
    hI h1I hY hJ hC hq U hU hpCut
    (by simpa only [A] using hpRoot) ho
  simpa only [hep] using hr

end
end YMEYM.GeneralCutEndpoint179
