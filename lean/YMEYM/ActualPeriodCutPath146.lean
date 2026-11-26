import YMEYM.ActualPeriodRootCut145
import YMEYM.ProperZeroRootDomain135

set_option autoImplicit false
namespace YMEYM.ActualPeriodCutPath146
open DiskPeriodBG DiskKernelRows BGRightCut140 ChiralSoftRegular
open DiskActualPeriodSpecialization ActualPeriodRootCut145
variable {K L : Type*} [Field K] [Field L]

noncomputable def affineTable (s t : ℕ → ℕ → K) : ℕ → ℕ → PowerSeries K :=
  fun i j => PowerSeries.C (s i j) + PowerSeries.X * PowerSeries.C (t i j)

theorem endpoint_affine (s t : ℕ → ℕ → K) : endpointTable (affineTable s t) = s := by
  funext i j
  simp [endpointTable, affineTable]

theorem sp_linear_map (f : K →+* L) (z : L) (s t : ℕ → ℕ → K) (i j : ℕ) :
    sp (fun a b => f (s a b) + z * f (t a b)) i j =
      f (sp s i j) + z * f (sp t i j) := by
  unfold sp
  split <;> rfl

theorem mass_linear_map (f : K →+* L) (z : L) (s t : ℕ → ℕ → K) (A : List ℕ) :
    sA (fun a b => f (s a b) + z * f (t a b)) A =
      f (sA s A) + z * f (sA t A) := by
  induction A with
  | nil => simp [sA]
  | cons i A ih =>
    simp only [sA, sp_linear_map, ih, List.sum_map_add,
      List.sum_map_mul_left, map_add, map_list_sum, List.map_map, Function.comp_def]
    ring

theorem mass_affine (s t : ℕ → ℕ → K) (A : List ℕ) :
    sA (laurentTable (affineTable s t)) A =
      inclusion (PowerSeries.C (sA s A) + PowerSeries.X * PowerSeries.C (sA t A)) := by
  have he : laurentTable (affineTable s t) =
      fun i j => (inclusion.comp PowerSeries.C) (s i j) +
        inclusion (PowerSeries.X : PowerSeries K) * (inclusion.comp PowerSeries.C) (t i j) := by
    funext i j
    simp [laurentTable, affineTable]
  rw [he, mass_linear_map]
  simp

variable [CharZero K]

/-- A direction in the actual zero-root hyperplane that crosses the selected
proper channel; the rational witness is used only as a deformation direction. -/
theorem zero_root_cut_direction (A I : List ℕ) (hA : A.Nodup) (hA2 : 2 ≤ A.length)
    (hI : I.Sublist A) (hI2 : 2 ≤ I.length) (hIA : I.length < A.length) :
    ∃ t : ℕ → ℕ → K, sA t A = 0 ∧ sA t I ≠ 0 := by
  obtain ⟨r, hr, hroot⟩ := ProperZeroRootDomain135.proper_regular_zero_root_exists A hA hA2
  let t := DiskPeriodFunctorial.mapTable (algebraMap ℚ K) r
  refine ⟨t, ?_, ?_⟩
  · change sA (DiskPeriodFunctorial.mapTable _ r) A = 0
    rw [DiskPeriodFunctorial.sA_map, hroot, map_zero]
  · change sA (DiskPeriodFunctorial.mapTable _ r) I ≠ 0
    rw [DiskPeriodFunctorial.sA_map]
    exact (map_ne_zero (algebraMap ℚ K)).mpr (hr I hI hIA I (List.Sublist.refl I) hI2)

theorem adjacent_cut_path_exists (s : ℕ → ℕ → K) (A I : List ℕ)
    (hA : A.Nodup) (hA2 : 2 ≤ A.length) (hI : I.Sublist A)
    (hI2 : 2 ≤ I.length) (hIA : I.length < A.length)
    (hroot : sA s A = 0) (hcut : sA s I = 0) :
    ∃ p : ℕ → ℕ → PowerSeries K, ∃ U : PowerSeries K,
      endpointTable p = s ∧ PowerSeries.constantCoeff U ≠ 0 ∧
      sA (laurentTable p) A = 0 ∧
      sA (laurentTable p) I = inclusion (PowerSeries.X * U) := by
  obtain ⟨t, htroot, htcut⟩ := zero_root_cut_direction (K := K) A I hA hA2 hI hI2 hIA
  refine ⟨affineTable s t, PowerSeries.C (sA t I), endpoint_affine s t, ?_, ?_, ?_⟩
  · simpa using htcut
  · rw [mass_affine, hroot, htroot]
    simp
  · rw [mass_affine, hcut]
    simp

/-- The actual period identity at every simple-root cut endpoint in the
explicit non-cut regular domain. The required formal path is constructed. -/
theorem actual_period_root_cut_of_endpoint (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β C : List ℕ) (hβ : β ∈ columns n) (hC : C.Perm β)
    (hroot : sA s (1 :: β ++ [n-1]) = 0)
    (hcut : sA s (β ++ [n-1]) = 0)
    (hother : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n-1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n-1]).length →
      ¬ T.Perm (δ ++ [n-1]) → sA s T ≠ 0) :
    (numer s (β ++ [n-1]) ((n-1)::C)).2 =
      ((columns n).map fun δ => actualPeriod K n s β δ *
        (numer s (δ ++ [n-1]) ((n-1)::C)).1).sum := by
  have hβnd := DiskActualPeriodRepresentative.column_nodup n β hβ
  have hβ1 := DiskActualPeriodRepresentative.row_no_anchor n β hβ
  have hβlast : n-1 ∉ β := by
    intro hh
    have hp := List.mem_permutations'.mp hβ
    have hm := List.mem_range'_1.mp (hp.mem_iff.mp hh)
    omega
  have hA : (1 :: β ++ [n-1]).Nodup := by
    have he : ((n-1)::1::β).Nodup := by
      apply List.nodup_cons.mpr
      constructor
      · simp only [List.mem_cons, not_or]
        exact ⟨by omega, hβlast⟩
      · exact List.nodup_cons.mpr ⟨hβ1, hβnd⟩
    have hp : ((n-1)::1::β).Perm (1 :: β ++ [n-1]) := by
      simpa using (List.perm_append_comm (l₁ := [n-1]) (l₂ := 1::β))
    exact hp.nodup_iff.mp he
  have hβlen := (List.mem_permutations'.mp hβ).length_eq
  simp only [hardLabels, List.length_range'] at hβlen
  obtain ⟨p, U, hep, hU, hpRoot, hpCut⟩ := adjacent_cut_path_exists s
    (1 :: β ++ [n-1]) (β ++ [n-1]) hA
    (by simp only [List.length_append, List.length_cons]; omega)
    (List.sublist_cons_self 1 _)
    (by simp only [List.length_append, List.length_singleton]; omega)
    (by simp only [List.length_append, List.length_cons]; omega)
    hroot hcut
  have ho : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n-1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n-1]).length →
      ¬ T.Perm (δ ++ [n-1]) → sA (endpointTable p) T ≠ 0 := by
    simpa only [hep] using hother
  simpa only [hep] using actual_period_root_cut p n hn β C hβ hC U hU hpCut hpRoot ho

end YMEYM.ActualPeriodCutPath146
