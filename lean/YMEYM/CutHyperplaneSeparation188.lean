import YMEYM.ActualPeriodCutPath146

/-!
Two distinct proper channel masses remain independently separable on the
whole-word zero-root hyperplane.  The construction uses a difference of two
rational edge tables, then maps the result into any characteristic-zero field.
-/
set_option autoImplicit false

namespace YMEYM.CutHyperplaneSeparation188

open DiskPeriodBG ProperZeroRootDomain135 ActualPeriodCutPath146

private theorem nodup_of_subperm {A U : List ℕ} (hA : A.Nodup)
    (hU : U.Subperm A) : U.Nodup := by
  obtain ⟨V, hp, hs⟩ := hU
  exact hp.nodup_iff.mp (hA.sublist hs)

private theorem missing_member (A U : List ℕ) (hA : A.Nodup)
    (hlt : U.length < A.length) :
    ∃ v, v ∈ A ∧ v ∉ U := by
  by_contra h
  push Not at h
  have hAU : A.Subperm U := hA.subperm h
  have hle := hAU.length_le
  omega

private theorem other_member (U : List ℕ) (hU : U.Nodup)
    (h2 : 2 ≤ U.length) (u : ℕ) :
    ∃ w, w ∈ U ∧ u ≠ w := by
  cases U with
  | nil => simp at h2
  | cons x xs =>
    cases xs with
    | nil => simp at h2
    | cons y ys =>
      have hxy : x ≠ y := by
        have hx : x ∉ y :: ys := (List.nodup_cons.mp hU).1
        exact fun he => hx (by simp [he])
      by_cases hux : u = x
      · exact ⟨y, by simp, by simpa [hux] using hxy⟩
      · exact ⟨x, by simp, hux⟩

private theorem two_members (U : List ℕ) (hU : U.Nodup)
    (h2 : 2 ≤ U.length) :
    ∃ u, u ∈ U ∧ ∃ w, w ∈ U ∧ u ≠ w := by
  cases U with
  | nil => simp at h2
  | cons x xs =>
    cases xs with
    | nil => simp at h2
    | cons y ys =>
      have hxy : x ≠ y := by
        have hx : x ∉ y :: ys := (List.nodup_cons.mp hU).1
        exact fun he => hx (by simp [he])
      exact ⟨x, by simp, y, by simp, hxy⟩

private theorem mass_sub (r₁ r₂ : ℕ → ℕ → ℚ) (U : List ℕ) :
    sA (fun i j => r₁ i j - r₂ i j) U = sA r₁ U - sA r₂ U := by
  simpa [sub_eq_add_neg] using
    (mass_linear_map (K := ℚ) (L := ℚ) (RingHom.id ℚ) (-1) r₁ r₂ U)

/-- A difference of two one-edge tables. The edge `u,w` and the edge `u,v`
have identical membership in the full word and in `C`; only the first lies
entirely in `T`. -/
def separatingTable (u w v : ℕ) : ℕ → ℕ → ℚ :=
  fun i j => edgeTable u w 2 i j - edgeTable u v 2 i j

theorem separatingTable_mass (u w v : ℕ) (huw : u ≠ w) (huv : u ≠ v)
    (U : List ℕ) (hU : U.Nodup) :
    sA (separatingTable u w v) U =
      (if u ∈ U ∧ w ∈ U then pairQ U.length - pairQ 2 else pairQ U.length) -
      (if u ∈ U ∧ v ∈ U then pairQ U.length - pairQ 2 else pairQ U.length) := by
  change sA (fun i j => edgeTable u w 2 i j - edgeTable u v 2 i j) U = _
  rw [mass_sub, edgeTable_mass u w 2 huw U hU,
    edgeTable_mass u v 2 huv U hU]

private theorem missing_from_C (A C T : List ℕ) (hA : A.Nodup)
    (hC : C.Subperm A) (hT : T.Subperm A)
    (hTC : T ⊆ C) (hnot : ¬ T.Perm C) :
    ∃ v, v ∈ C ∧ v ∉ T := by
  by_contra h
  push Not at h
  have hTnodup := nodup_of_subperm hA hT
  have hCnodup := nodup_of_subperm hA hC
  have hTCsp : T.Subperm C := hTnodup.subperm hTC
  have hCTsp : C.Subperm T := hCnodup.subperm h
  exact hnot (hTCsp.antisymm hCTsp)

/-- Distinct proper subperm masses are linearly independent after imposing
the full-word root and the vanishing of the first mass. -/
theorem cut_hyperplane_separation {K : Type*} [Field K] [CharZero K]
    (A C T : List ℕ) (hA : A.Nodup)
    (hC : C.Subperm A) (hC2 : 2 ≤ C.length) (hClt : C.length < A.length)
    (hT : T.Subperm A) (hT2 : 2 ≤ T.length) (hTlt : T.length < A.length)
    (hnot : ¬ T.Perm C) :
    ∃ t : ℕ → ℕ → K, sA t A = 0 ∧ sA t C = 0 ∧ sA t T ≠ 0 := by
  have hTnodup := nodup_of_subperm hA hT
  have hCnodup := nodup_of_subperm hA hC
  have hsel : ∃ u w v, u ∈ T ∧ w ∈ T ∧ v ∈ A ∧ v ∉ T ∧
      u ≠ w ∧ u ≠ v ∧ ((u ∈ C ∧ w ∈ C) ↔ (u ∈ C ∧ v ∈ C)) := by
    by_cases hTC : T ⊆ C
    · obtain ⟨u, huT, w, hwT, huw⟩ := two_members T hTnodup hT2
      obtain ⟨v, hvC, hvT⟩ := missing_from_C A C T hA hC hT hTC hnot
      have huc : u ∈ C := hTC huT
      have hwc : w ∈ C := hTC hwT
      have hvA : v ∈ A := hC.subset hvC
      have huv : u ≠ v := by intro h; exact hvT (h ▸ huT)
      exact ⟨u, w, v, huT, hwT, hvA, hvT, huw, huv, by simp [huc, hwc, hvC]⟩
    · have hex : ∃ u, u ∈ T ∧ u ∉ C := by
        by_contra hn
        apply hTC
        intro x hx
        by_contra hnx
        exact hn ⟨x, hx, hnx⟩
      obtain ⟨u, huT, huC⟩ := hex
      obtain ⟨w, hwT, huw⟩ := other_member T hTnodup hT2 u
      obtain ⟨v, hvA, hvT⟩ := missing_member A T hA hTlt
      have huv : u ≠ v := by intro h; exact hvT (h ▸ huT)
      exact ⟨u, w, v, huT, hwT, hvA, hvT, huw, huv, by simp [huC]⟩
  obtain ⟨u, w, v, huT, hwT, hvA, hvT, huw, huv, hCeq⟩ := hsel
  have huA : u ∈ A := hT.subset huT
  have hwA : w ∈ A := hT.subset hwT
  let r := separatingTable u w v
  have hrootQ : sA r A = 0 := by
    change sA (separatingTable u w v) A = 0
    rw [separatingTable_mass u w v huw huv A hA]
    simp [huA, hwA, hvA]
  have hCQ : sA r C = 0 := by
    change sA (separatingTable u w v) C = 0
    rw [separatingTable_mass u w v huw huv C hCnodup]
    by_cases h1 : u ∈ C ∧ w ∈ C
    · have h2 : u ∈ C ∧ v ∈ C := hCeq.mp h1
      simp [h1, h2]
    · have h2 : ¬ (u ∈ C ∧ v ∈ C) := fun h => h1 (hCeq.mpr h)
      simp [h1, h2]
  have hTQ : sA r T ≠ 0 := by
    change sA (separatingTable u w v) T ≠ 0
    rw [separatingTable_mass u w v huw huv T hTnodup]
    have h1 : u ∈ T ∧ w ∈ T := ⟨huT, hwT⟩
    have h2 : ¬ (u ∈ T ∧ v ∈ T) := by simp [hvT]
    simp only [if_pos h1, if_neg h2]
    norm_num [pairQ]
  let t := DiskPeriodFunctorial.mapTable (algebraMap ℚ K) r
  refine ⟨t, ?_, ?_, ?_⟩
  · change sA (DiskPeriodFunctorial.mapTable _ r) A = 0
    rw [DiskPeriodFunctorial.sA_map, hrootQ, map_zero]
  · change sA (DiskPeriodFunctorial.mapTable _ r) C = 0
    rw [DiskPeriodFunctorial.sA_map, hCQ, map_zero]
  · change sA (DiskPeriodFunctorial.mapTable _ r) T ≠ 0
    rw [DiskPeriodFunctorial.sA_map]
    exact (map_ne_zero (algebraMap ℚ K)).mpr hTQ

end YMEYM.CutHyperplaneSeparation188
