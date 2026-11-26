import YMEYM.ActualPeriodAnchorExtension151
import YMEYM.ActualPionBoundary142

set_option autoImplicit false
namespace YMEYM.ActualPeriodSecondCut155
open DiskPeriodBG DiskKernelRows DiskActualPeriodSpecialization DiskPionWeightedLimit
open BGRightCut140 ChiralSoftRegular CayleySoftRegular DiskAmputatedSine085
variable {K : Type*} [Field K] [CharZero K]

theorem weighted_scale (n : ℕ) (s : ℕ → ℕ → K)
    (P : List ℕ → List ℕ → K) (N : List ℕ → K) (c : K) :
    weightedLower n s P (fun r => c * N r) = c * weightedLower n s P N := by
  unfold weightedLower
  have hh (a b : K) : a * (c * b) = c * (a*b) := by ring
  simp_rw [hh, sum_scale]
  simp_rw [hh, sum_scale]
  ring

omit [CharZero K] in
theorem proper_regular_right_along_cut (p : ℕ → ℕ → PowerSeries K)
    (I : List ℕ) (a : ℕ) (U : PowerSeries K)
    (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable p) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (I++[a]) → 2 ≤ T.length →
      T.length < (I++[a]).length → ¬T.Perm I → sA (endpointTable p) T ≠ 0) :
    ProperRegular (laurentTable p) (I++[a]) := by
  intro A hA hlen T hT hT2
  by_cases hp : T.Perm I
  · rw [DiskLeadingDuality.sA_perm _ hp]
    exact cut_channel_ne_zero p I U hU hcut
  · exact ActualPeriodRootCut145.specializes_ne_zero (sA_specializes p T)
      (hother T (hT.trans hA) hT2 (lt_of_le_of_lt hT.length_le hlen) hp)

/-- The second actual BG cut turns the proven weighted right-block identity
into the weighted identity for actual lower BAS columns. -/
theorem actual_weighted_lower_zero_along_cut
    (p : ℕ → ℕ → PowerSeries K) (n : ℕ) (hn : Even n) (hn5 : 5 ≤ n)
    (C : List ℕ) (hC : C.Perm (hardLabels n))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable p) (hardLabels n) = inclusion (PowerSeries.X * U))
    (hroot : sA (laurentTable p) (1 :: hardLabels n ++ [n-1]) = 0)
    (hright : sA (laurentTable p) (hardLabels n ++ [n-1]) = 0)
    (hother : ∀ r ∈ columns n, ∀ T, T.Sublist (r++[n-1]) →
      2 ≤ T.length → T.length < (r++[n-1]).length →
      ¬T.Perm r → sA (endpointTable p) T ≠ 0) :
    weightedLower n (endpointTable p) (actualPeriod K n (endpointTable p))
      (fun r => (numer (endpointTable p) r C).1) = 0 := by
  have hH : hardLabels n ∈ columns n := List.mem_permutations'.mpr (List.Perm.refl _)
  have hr := proper_regular_right_along_cut p (hardLabels n) (n-1) U hU hcut (hother _ hH)
  have hz := ActualPeriodAnchorExtension151.actual_weighted_right_block_zero_without_anchor_regular
    n hn (by omega) (laurentTable p) C hC hroot hright hr
  have hres : ∀ r ∈ columns n, CayleySoftRegular.Specializes
      (sA (laurentTable p) (hardLabels n) *
        (numer (laurentTable p) (r++[n-1]) ((n-1)::C)).1)
      (-(numer (endpointTable p) r C).1) := by
    intro r hr
    have hp := List.mem_permutations'.mp hr
    have hlen := hp.length_eq
    simp only [hardLabels, List.length_range'] at hlen
    have hx : n-1 ∉ r := by
      intro hh
      have hm := List.mem_range'_1.mp (hp.mem_iff.mp hh)
      omega
    have hm := DiskLeadingDuality.sA_perm (laurentTable p) hp
    have hh := BGLeftCut142.numer_second_cut_all_orders p r C (n-1) (by omega)
      (hC.trans hp.symm) hx U hU (hm.trans hcut) (hother r hr)
    simpa only [hm] using hh.1
  have hsource := DiskShiftFamily.diskSourceCanonical_specializes n
    (laurentTable p) (endpointTable p)
    (actualPeriod (LaurentSeries K) n (laurentTable p))
    (actualPeriod K n (endpointTable p))
    (fun r => sA (laurentTable p) (hardLabels n) *
      (numer (laurentTable p) (r++[n-1]) ((n-1)::C)).1)
    (fun r => -(numer (endpointTable p) r C).1)
    (fun i j => ⟨p i j,rfl,rfl⟩)
    (fun r _ t _ => actual_period_specializes n _ _ (fun i j => ⟨p i j,rfl,rfl⟩) r t)
    hres
  change CayleySoftRegular.Specializes
    (2 * weightedLower n (laurentTable p)
      (actualPeriod (LaurentSeries K) n (laurentTable p))
      (fun r => sA (laurentTable p) (hardLabels n) *
        (numer (laurentTable p) (r++[n-1]) ((n-1)::C)).1))
    (2 * weightedLower n (endpointTable p) (actualPeriod K n (endpointTable p))
      (fun r => -(numer (endpointTable p) r C).1)) at hsource
  rw [weighted_scale, hz, mul_zero, mul_zero] at hsource
  have he := BGRightCut140.specializes_unique hsource (specializes_zero (K := K))
  have he' := (mul_eq_zero.mp he).resolve_left (by norm_num : (2:K) ≠ 0)
  have hneg : weightedLower n (endpointTable p) (actualPeriod K n (endpointTable p))
      (fun r => -(numer (endpointTable p) r C).1) =
      -weightedLower n (endpointTable p) (actualPeriod K n (endpointTable p))
        (fun r => (numer (endpointTable p) r C).1) := by
    simpa only [neg_one_mul] using weighted_scale n (endpointTable p)
      (actualPeriod K n (endpointTable p)) (fun r => (numer (endpointTable p) r C).1) (-1)
  rw [hneg] at he'
  exact neg_eq_zero.mp he'

noncomputable def eraseAnchor (t : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun i j => if i = 1 ∨ j = 1 then 0 else t i j

omit [CharZero K] in
theorem sp_eraseAnchor (t : ℕ → ℕ → K) (i j : ℕ) (hi : i ≠ 1) (hj : j ≠ 1) :
    sp (eraseAnchor t) i j = sp t i j := by
  unfold sp
  split <;> simp [eraseAnchor, hi, hj]

omit [CharZero K] in
theorem mass_eraseAnchor (t : ℕ → ℕ → K) (A : List ℕ) (hA : 1 ∉ A) :
    sA (eraseAnchor t) A = sA t A := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    simp only [List.mem_cons, not_or] at hA
    rw [sA, sA, ih hA.2]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    exact sp_eraseAnchor t i j (Ne.symm hA.1) (fun he => hA.2 (he ▸ hj))

omit [CharZero K] in
theorem mass_eraseAnchor_cons (t : ℕ → ℕ → K) (A : List ℕ) :
    sA (eraseAnchor t) (1::A) = sA (eraseAnchor t) A := by
  have he (j : ℕ) : sp (eraseAnchor t) 1 j = 0 := by
    unfold sp
    split <;> simp [eraseAnchor]
  simp [sA, he]

/-- A two-root-preserving transverse path is constructed from the actual
endpoint table; no path existence or residue identity is assumed. -/
theorem actual_weighted_lower_zero_of_endpoint
    (n : ℕ) (hn : Even n) (hn5 : 5 ≤ n) (s : ℕ → ℕ → K)
    (C : List ℕ) (hC : C.Perm (hardLabels n))
    (hroot : sA s (1 :: hardLabels n ++ [n-1]) = 0)
    (hright : sA s (hardLabels n ++ [n-1]) = 0)
    (hhard : sA s (hardLabels n) = 0)
    (hother : ∀ r ∈ columns n, ∀ T, T.Sublist (r++[n-1]) →
      2 ≤ T.length → T.length < (r++[n-1]).length →
      ¬T.Perm r → sA s T ≠ 0) :
    weightedLower n s (actualPeriod K n s) (fun r => (numer s r C).1) = 0 := by
  let H := hardLabels n
  let I := H ++ [n-1]
  have hH : H ∈ columns n := List.mem_permutations'.mpr (List.Perm.refl _)
  obtain ⟨hInd,hI1⟩ := ActualPeriodAnchorExtension151.column_right_nodup n (by omega) H hH
  have hH1 : 1 ∉ H := DiskActualPeriodRepresentative.row_no_anchor n H hH
  have hlen : H.length = n-3 := by simp [H,hardLabels]
  obtain ⟨t, htI, htH⟩ := ActualPeriodCutPath146.zero_root_cut_direction (K := K)
    I H hInd (by simp only [I,List.length_append,List.length_singleton]; omega)
    (List.sublist_append_left H [n-1]) (by omega)
    (by simp only [I,List.length_append,List.length_singleton]; omega)
  let t' := eraseAnchor t
  let p := ActualPeriodCutPath146.affineTable s t'
  let U : PowerSeries K := PowerSeries.C (sA t' H)
  have he : endpointTable p = s := ActualPeriodCutPath146.endpoint_affine s t'
  have htI' : sA t' I = 0 := (mass_eraseAnchor t I hI1).trans htI
  have htH' : sA t' H ≠ 0 := by
    change sA (eraseAnchor t) H ≠ 0
    rw [mass_eraseAnchor t H hH1]
    exact htH
  have htFull : sA t' (1::I) = 0 := (mass_eraseAnchor_cons t I).trans htI'
  have hpRoot : sA (laurentTable p) (1 :: hardLabels n ++ [n-1]) = 0 := by
    rw [ActualPeriodCutPath146.mass_affine,hroot]
    change inclusion (PowerSeries.C 0 + PowerSeries.X * PowerSeries.C (sA t' (1::I))) = 0
    rw [htFull]
    simp
  have hpRight : sA (laurentTable p) I = 0 := by
    rw [ActualPeriodCutPath146.mass_affine,hright,htI']
    simp
  have hpCut : sA (laurentTable p) H = inclusion (PowerSeries.X * U) := by
    rw [ActualPeriodCutPath146.mass_affine,hhard]
    simp [U]
  have hU : PowerSeries.constantCoeff U ≠ 0 := by simpa [U] using htH'
  have ho : ∀ r ∈ columns n, ∀ T, T.Sublist (r++[n-1]) →
      2 ≤ T.length → T.length < (r++[n-1]).length →
      ¬T.Perm r → sA (endpointTable p) T ≠ 0 := by simpa only [he] using hother
  simpa only [he] using actual_weighted_lower_zero_along_cut p n hn hn5 C hC U hU
    hpCut hpRoot hpRight ho

end YMEYM.ActualPeriodSecondCut155

