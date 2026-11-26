import YMEYM.GenericZeroRootDeformation147

/-!
The one-special-edge direction of 135 separates every nontrivial split of a
distinct zero-root word from the half-parent hyperplanes. The same direction
also keeps every proper BG channel regular on the 147 formal path.
-/

set_option autoImplicit false

namespace YMEYM.HalfParentGenericDeformation154

open DiskPeriodBG DiskLeadingInsertion DiskAmputatedSine085
open ProperZeroRootDomain135 GenericZeroRootDeformation147
open DiskActualPeriodSpecialization BGRightCut140 ActualPeriodCutPath146
open ChiralSoftRegular

def complement (A U : List ℕ) : List ℕ :=
  A.filter (fun i => i ∉ U)

theorem complement_nodup (A U : List ℕ) (hA : A.Nodup) :
    (complement A U).Nodup := by
  exact hA.filter _

theorem complement_length (A U : List ℕ) (hA : A.Nodup)
    (hU : U.Sublist A) :
    U.length + (complement A U).length = A.length := by
  classical
  have hperm : (A.filter (fun i => i ∈ U)).Perm U := by
    apply (List.perm_ext_iff_of_nodup (hA.filter _) (hA.sublist hU)).2
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact and_iff_right_iff_imp.mpr (fun hx => hU.subset hx)
  have hlen := List.length_eq_length_filter_add
    (l := A) (fun i => decide (i ∈ U))
  change A.length = (A.filter (fun i => i ∈ U)).length +
    (complement A U).length at hlen
  rw [hperm.length_eq] at hlen
  exact hlen.symm

theorem complement_mem (A U : List ℕ) (i : ℕ) :
    i ∈ complement A U ↔ i ∈ A ∧ i ∉ U := by
  simp [complement]

theorem pairQ_add (u v : ℕ) :
    pairQ (u + v) = pairQ u + pairQ v + (u : ℚ) * (v : ℚ) := by
  unfold pairQ
  push_cast
  ring

theorem pairQ_nonneg (n : ℕ) : 0 ≤ pairQ n := by
  rw [pairQ_eq_choose]
  positivity

theorem pairQ_pos_of_two {n : ℕ} (hn : 2 ≤ n) : 0 < pairQ n := by
  have hcast : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  unfold pairQ
  have h0 : (0 : ℚ) < (n : ℚ) := by linarith
  have h1 : (0 : ℚ) < ((n : ℚ) - 1) := by linarith
  positivity

theorem pairQ_lt_of_proper {u m : ℕ} (hu : 2 ≤ u) (hum : u < m) :
    pairQ u < pairQ m := by
  have huq : (2 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
  have hlt : (u : ℚ) < (m : ℚ) := by exact_mod_cast hum
  have hp : (0 : ℚ) < ((m : ℚ) - (u : ℚ)) *
      ((m : ℚ) + (u : ℚ) - 1) :=
    mul_pos (by linarith) (by linarith)
  unfold pairQ
  nlinarith

/-- Exact split formula for the 135 table. If the distinguished edge lies
entirely on one side, the two subword masses sum to `-|U| |V|`; if the edge
crosses the split, they sum to the two nonnegative edge counts. -/
theorem edgeTable_half_sum (a b : ℕ) (A U : List ℕ) (hab : a ≠ b)
    (hA : A.Nodup) (hU : U.Sublist A) :
    sA (edgeTable a b A.length) U +
      sA (edgeTable a b A.length) (complement A U) =
      if (a ∈ U ∧ b ∈ U) ∨
          (a ∈ complement A U ∧ b ∈ complement A U) then
        -((U.length : ℚ) * ((complement A U).length : ℚ))
      else pairQ U.length + pairQ (complement A U).length := by
  let V := complement A U
  have hUnodup : U.Nodup := hA.sublist hU
  have hVnodup : V.Nodup := complement_nodup A U hA
  have hm : A.length = U.length + V.length :=
    (complement_length A U hA hU).symm
  have hnotboth : ¬ ((a ∈ U ∧ b ∈ U) ∧ (a ∈ V ∧ b ∈ V)) := by
    rintro ⟨haU, haV⟩
    exact ((complement_mem A U a).mp haV.1).2 haU.1
  change sA (edgeTable a b A.length) U + sA (edgeTable a b A.length) V =
    if (a ∈ U ∧ b ∈ U) ∨ (a ∈ V ∧ b ∈ V) then
      -((U.length : ℚ) * (V.length : ℚ))
    else pairQ U.length + pairQ V.length
  rw [edgeTable_mass a b A.length hab U hUnodup,
    edgeTable_mass a b A.length hab V hVnodup]
  by_cases hUU : a ∈ U ∧ b ∈ U
  · have hVV : ¬ (a ∈ V ∧ b ∈ V) := fun h => hnotboth ⟨hUU, h⟩
    rw [if_pos hUU, if_neg hVV, if_pos (Or.inl hUU), hm, pairQ_add]
    ring
  · by_cases hVV : a ∈ V ∧ b ∈ V
    · rw [if_neg hUU, if_pos hVV, if_pos (Or.inr hVV), hm, pairQ_add]
      ring
    · rw [if_neg hUU, if_neg hVV, if_neg (not_or.mpr ⟨hUU, hVV⟩)]

/-- Every nonempty proper split has a nonzero half-parent direction mass. -/
theorem edgeTable_half_parent_ne_zero (a b : ℕ) (A U : List ℕ)
    (hab : a ≠ b) (hA : A.Nodup) (hU : U.Sublist A)
    (hA3 : 3 ≤ A.length) (hUpos : 0 < U.length)
    (hUproper : U.length < A.length) :
    (sA (edgeTable a b A.length) U +
      sA (edgeTable a b A.length) (complement A U)) / 2 ≠ 0 := by
  let V := complement A U
  have hm : U.length + V.length = A.length := complement_length A U hA hU
  have hVpos : 0 < V.length := by omega
  have huq : (0 : ℚ) < (U.length : ℚ) := by exact_mod_cast hUpos
  have hvq : (0 : ℚ) < (V.length : ℚ) := by exact_mod_cast hVpos
  rw [edgeTable_half_sum a b A U hab hA hU]
  by_cases hsame : (a ∈ U ∧ b ∈ U) ∨
      (a ∈ complement A U ∧ b ∈ complement A U)
  · rw [if_pos hsame]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (ne_of_gt huq) (ne_of_gt hvq)))
      (by norm_num)
  · rw [if_neg hsame]
    have heither : 2 ≤ U.length ∨ 2 ≤ V.length := by omega
    have hpositive : 0 < pairQ U.length + pairQ V.length := by
      rcases heither with h2 | h2
      · exact add_pos_of_pos_of_nonneg (pairQ_pos_of_two h2) (pairQ_nonneg _)
      · exact add_pos_of_nonneg_of_pos (pairQ_nonneg _) (pairQ_pos_of_two h2)
    exact div_ne_zero (ne_of_gt hpositive) (by norm_num)

/-- The explicit one-edge table used in 135 simultaneously gives a zero full
root, every proper BG channel regular, and every nontrivial half-parent split
nonzero. No independent choice of directions is made for different channels. -/
theorem rational_full_direction_exists (A : List ℕ) (hA : A.Nodup)
    (hA3 : 3 ≤ A.length) :
    ∃ r : ℕ → ℕ → ℚ, ProperRegular r A ∧ sA r A = 0 ∧
      ∀ U : List ℕ, U.Sublist A → 0 < U.length → U.length < A.length →
        (sA r U + sA r (complement A U)) / 2 ≠ 0 := by
  cases A with
  | nil => simp at hA3
  | cons a T =>
    cases T with
    | nil => simp at hA3
    | cons b T =>
      have hab : a ≠ b := by
        have hnot : a ∉ b :: T := (List.nodup_cons.mp hA).1
        exact fun he => hnot (by simp [he])
      let r := edgeTable a b (a :: b :: T).length
      refine ⟨r, ?_, ?_, ?_⟩
      · intro U hU hlt W hW hW2
        have hWA : W.Sublist (a :: b :: T) := hW.trans hU
        have hWnodup : W.Nodup := hA.sublist hWA
        have hWlt : W.length < (a :: b :: T).length :=
          lt_of_le_of_lt hW.length_le hlt
        change sA (edgeTable a b (a :: b :: T).length) W ≠ 0
        rw [edgeTable_mass a b _ hab W hWnodup]
        by_cases hp : a ∈ W ∧ b ∈ W
        · rw [if_pos hp]
          exact sub_ne_zero.mpr (ne_of_lt (pairQ_lt_of_proper hW2 hWlt))
        · rw [if_neg hp]
          exact ne_of_gt (pairQ_pos_of_two hW2)
      · change sA (edgeTable a b (a :: b :: T).length) (a :: b :: T) = 0
        rw [edgeTable_mass a b _ hab (a :: b :: T) hA]
        simp
      · intro U hU hUpos hUproper
        change (sA (edgeTable a b (a :: b :: T).length) U +
          sA (edgeTable a b (a :: b :: T).length)
            (complement (a :: b :: T) U)) / 2 ≠ 0
        exact edgeTable_half_parent_ne_zero a b (a :: b :: T) U
          hab hA hU hA3 hUpos hUproper

variable {K : Type*} [Field K] [CharZero K]

/-- Characteristic-zero base change preserves all three properties of the
single rational direction: full root zero, proper regularity, and every
half-parent split nonzero. -/
theorem full_direction_map (A : List ℕ) (hA : A.Nodup)
    (hA3 : 3 ≤ A.length) :
    ∃ t : ℕ → ℕ → K, ProperRegular t A ∧ sA t A = 0 ∧
      ∀ U : List ℕ, U.Sublist A → 0 < U.length → U.length < A.length →
        (sA t U + sA t (complement A U)) / 2 ≠ 0 := by
  obtain ⟨r, hrregular, hrroot, hrhalf⟩ :=
    rational_full_direction_exists A hA hA3
  let f := algebraMap ℚ K
  let t := DiskPeriodFunctorial.mapTable f r
  refine ⟨t, ?_, ?_, ?_⟩
  · intro U hU hlt W hW hW2
    change sA (DiskPeriodFunctorial.mapTable f r) W ≠ 0
    rw [DiskPeriodFunctorial.sA_map]
    exact (map_ne_zero f).mpr (hrregular U hU hlt W hW hW2)
  · change sA (DiskPeriodFunctorial.mapTable f r) A = 0
    rw [DiskPeriodFunctorial.sA_map, hrroot, map_zero]
  · intro U hU hUpos hUproper
    have hrnum : sA r U + sA r (complement A U) ≠ 0 := by
      intro hz
      exact hrhalf U hU hUpos hUproper (by simp [hz])
    have hnum : sA t U + sA t (complement A U) ≠ 0 := by
      change sA (DiskPeriodFunctorial.mapTable f r) U +
        sA (DiskPeriodFunctorial.mapTable f r) (complement A U) ≠ 0
      rw [DiskPeriodFunctorial.sA_map, DiskPeriodFunctorial.sA_map]
      simpa only [map_add] using (map_ne_zero f).mpr hrnum
    exact div_ne_zero hnum (by norm_num)

/-- A nonzero first coefficient in the sum of two actual channel masses
prevents its formal Laurent half-parent mass from vanishing. -/
theorem half_parent_affine_ne_zero (s t : ℕ → ℕ → K) (U V : List ℕ)
    (ht : (sA t U + sA t V) / 2 ≠ 0) :
    (sA (laurentTable (affineTable s t)) U +
      sA (laurentTable (affineTable s t)) V) / 2 ≠ 0 := by
  have htnum : sA t U + sA t V ≠ 0 := by
    intro hz
    exact ht (by simp [hz])
  have hnum : sA (laurentTable (affineTable s t)) U +
      sA (laurentTable (affineTable s t)) V ≠ 0 := by
    intro hz
    rw [mass_affine, mass_affine] at hz
    have hseries :
        (PowerSeries.C (sA s U) + PowerSeries.X * PowerSeries.C (sA t U)) +
          (PowerSeries.C (sA s V) + PowerSeries.X * PowerSeries.C (sA t V)) = 0 := by
      have hi : Function.Injective (inclusion : PowerSeries K →+* LaurentSeries K) :=
        HahnSeries.ofPowerSeries_injective
      apply hi
      simpa only [map_add, map_zero] using hz
    have hc := congrArg (PowerSeries.coeff (R := K) 1) hseries
    simp at hc
    exact htnum hc
  exact div_ne_zero hnum (by norm_num)

/-- A single affine formal path from any exact zero-root endpoint is regular
on every proper BG channel and avoids every nontrivial half-parent channel. -/
theorem half_parent_regular_path_exists (s₀ : ℕ → ℕ → K) (A : List ℕ)
    (hA : A.Nodup) (hA3 : 3 ≤ A.length) (hroot : sA s₀ A = 0) :
    ∃ t : ℕ → ℕ → K, ∃ p : ℕ → ℕ → PowerSeries K,
      p = affineTable s₀ t ∧ endpointTable p = s₀ ∧
      sA (laurentTable p) A = 0 ∧ ProperRegular (laurentTable p) A ∧
      ∀ U : List ℕ, U.Sublist A → 0 < U.length → U.length < A.length →
        (sA (laurentTable p) U +
          sA (laurentTable p) (complement A U)) / 2 ≠ 0 := by
  obtain ⟨t, htregular, htroot, hthalf⟩ := full_direction_map (K := K) A hA hA3
  refine ⟨t, affineTable s₀ t, rfl, endpoint_affine s₀ t, ?_,
    proper_regular_affine s₀ t A htregular, ?_⟩
  · rw [mass_affine, hroot, htroot]
    simp
  · intro U hU hUpos hUproper
    exact half_parent_affine_ne_zero s₀ t U (complement A U)
      (hthalf U hU hUpos hUproper)

end YMEYM.HalfParentGenericDeformation154
