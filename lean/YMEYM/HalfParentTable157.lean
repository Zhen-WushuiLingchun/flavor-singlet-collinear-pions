import YMEYM.HalfParentGenericDeformation154

/-!
An actual Mandelstam-table realization of a null half-parent leg. The hard
entries are unchanged; the new label pairs with each hard leg as half the
negative total hard pairing. All masses use the original 029 `sA` and `sp`.
-/

set_option autoImplicit false

namespace YMEYM.HalfParentTable157

open DiskPeriodBG DiskLeadingDuality DiskLeadingInsertion DiskAmputatedSine085
open HalfParentGenericDeformation154
open ActualPeriodCutPath146 DiskActualPeriodSpecialization BGRightCut140
open ChiralSoftRegular

variable {K : Type*} [Field K] [CharZero K]

def hardPairSum (H : List ℕ) (s : ℕ → ℕ → K) (i : ℕ) : K :=
  (H.map (sp s i)).sum

def halfPair (H : List ℕ) (s : ℕ → ℕ → K) (i : ℕ) : K :=
  -(hardPairSum H s i) / 2

/-- The anchor label `a` represents `-Σ_{i∈H} k_i / 2`; the hard-hard
entries are literally the original table. -/
def extendTable (H : List ℕ) (a : ℕ) (s : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun i j => if i = a then (if j = a then 0 else halfPair H s j)
    else if j = a then halfPair H s i else s i j

theorem extend_hard (H : List ℕ) (a : ℕ) (s : ℕ → ℕ → K)
    (i j : ℕ) (hi : i ≠ a) (hj : j ≠ a) :
    extendTable H a s i j = s i j := by
  simp [extendTable, hi, hj]

theorem extend_anchor_left (H : List ℕ) (a : ℕ) (s : ℕ → ℕ → K)
    (i : ℕ) (hi : i ≠ a) :
    extendTable H a s a i = halfPair H s i := by
  simp [extendTable, hi]

theorem extend_anchor_right (H : List ℕ) (a : ℕ) (s : ℕ → ℕ → K)
    (i : ℕ) (hi : i ≠ a) :
    extendTable H a s i a = halfPair H s i := by
  simp [extendTable, hi]

theorem extend_anchor_diagonal (H : List ℕ) (a : ℕ)
    (s : ℕ → ℕ → K) : extendTable H a s a a = 0 := by
  simp [extendTable]

theorem extend_symmetric (H : List ℕ) (a : ℕ) (s : ℕ → ℕ → K)
    (hs : ∀ i j, s i j = s j i) (i j : ℕ) :
    extendTable H a s i j = extendTable H a s j i := by
  by_cases hi : i = a <;> by_cases hj : j = a
  · subst i; subst j; rfl
  · subst i; rw [extend_anchor_left H a s j hj, extend_anchor_right H a s j hj]
  · subst j; rw [extend_anchor_right H a s i hi, extend_anchor_left H a s i hi]
  · rw [extend_hard H a s i j hi hj, extend_hard H a s j i hj hi, hs]

theorem extend_diagonal (H : List ℕ) (a : ℕ) (s : ℕ → ℕ → K)
    (hd : ∀ i, s i i = 0) (i : ℕ) : extendTable H a s i i = 0 := by
  by_cases hi : i = a
  · subst i; exact extend_anchor_diagonal H a s
  · rw [extend_hard H a s i i hi hi, hd]

theorem sp_extend_hard (H : List ℕ) (a : ℕ) (s : ℕ → ℕ → K)
    (i j : ℕ) (hi : i ≠ a) (hj : j ≠ a) :
    sp (extendTable H a s) i j = sp s i j := by
  unfold sp
  split
  · rw [extend_hard H a s i j hi hj]
  · rw [extend_hard H a s j i hj hi]

theorem sp_extend_anchor (H : List ℕ) (a : ℕ) (s : ℕ → ℕ → K)
    (i : ℕ) (hi : i ≠ a) :
    sp (extendTable H a s) i a = halfPair H s i := by
  unfold sp
  split
  · exact extend_anchor_right H a s i hi
  · exact extend_anchor_left H a s i hi

theorem mass_extend_hard (H : List ℕ) (a : ℕ) (s : ℕ → ℕ → K)
    (U : List ℕ) (hU : a ∉ U) :
    sA (extendTable H a s) U = sA s U := by
  induction U with
  | nil => rfl
  | cons i U ih =>
    simp only [List.mem_cons, not_or] at hU
    rw [sA, sA, ih hU.2]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    exact sp_extend_hard H a s i j (Ne.symm hU.1)
      (fun he => hU.2 (he ▸ hj))

theorem hard_perm_split (H U : List ℕ) (hH : H.Nodup)
    (hU : U.Sublist H) :
    H.Perm (U ++ complement H U) := by
  classical
  have hdisj : U.Disjoint (complement H U) := by
    intro x hx hv
    exact ((complement_mem H U x).mp hv).2 hx
  have hnodup : (U ++ complement H U).Nodup :=
    (hH.sublist hU).append (complement_nodup H U hH) hdisj
  apply (List.perm_ext_iff_of_nodup hH hnodup).2
  intro x
  simp only [List.mem_append]
  constructor
  · intro hx
    by_cases hxu : x ∈ U
    · exact Or.inl hxu
    · exact Or.inr ((complement_mem H U x).2 ⟨hx, hxu⟩)
  · rintro (hx | hx)
    · exact hU.subset hx
    · exact ((complement_mem H U x).mp hx).1

theorem kdot_self_eq_two_mass (s : ℕ → ℕ → K)
    (hd : ∀ i, s i i = 0) (U : List ℕ) :
    kdot s U U = 2 * sA s U := by
  induction U with
  | nil => simp [kdot, sA]
  | cons i U ih =>
    have hcross : (U.map (sp s i)).sum =
        (U.map (fun j => sp s j i)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      exact sp_comm s i j
    simp only [kdot, List.map_cons, List.sum_cons, sA] at *
    rw [sp, if_pos (le_refl i), hd i, List.sum_map_add, ← hcross, ih]
    ring

theorem kdot_right_perm (s : ℕ → ℕ → K) (U H V : List ℕ)
    (h : H.Perm V) : kdot s U H = kdot s U V := by
  unfold kdot
  congr 1
  apply List.map_congr_left
  intro i _
  exact (h.map (sp s i)).sum_eq

theorem kdot_right_append (s : ℕ → ℕ → K) (U V W : List ℕ) :
    kdot s U (V ++ W) = kdot s U V + kdot s U W := by
  simp only [kdot, List.map_append, List.sum_append]
  rw [← List.sum_map_add]

theorem sum_halfPair (H U : List ℕ) (s : ℕ → ℕ → K) :
    (U.map (halfPair H s)).sum = -(kdot s U H) / 2 := by
  induction U with
  | nil => simp [kdot]
  | cons i U ih =>
    change halfPair H s i + (U.map (halfPair H s)).sum =
      -((H.map (sp s i)).sum + kdot s U H) / 2
    rw [ih]
    unfold halfPair hardPairSum
    ring

theorem mass_extend_snoc (H U : List ℕ) (a : ℕ)
    (s : ℕ → ℕ → K) (ha : a ∉ U) :
    sA (extendTable H a s) (U ++ [a]) =
      sA s U + (U.map (halfPair H s)).sum := by
  rw [YMEYM.DiskCorrectionContactCalculus.sA_append,
    mass_extend_hard H a s U ha]
  have hsingle : sA (extendTable H a s) [a] = 0 := by simp [sA]
  rw [hsingle]
  simp only [kdot, List.map_singleton, List.sum_singleton, add_zero]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact sp_extend_anchor H a s i (fun he => ha (he ▸ hi))

theorem kdot_hard_split (H U : List ℕ) (s : ℕ → ℕ → K)
    (hH : H.Nodup) (hU : U.Sublist H) (hd : ∀ i, s i i = 0) :
    kdot s U H = 2 * sA s U + kdot s U (complement H U) := by
  rw [kdot_right_perm s U H (U ++ complement H U)
      (hard_perm_split H U hH hU),
    kdot_right_append, kdot_self_eq_two_mass s hd U]

/-- Exact 029 Mandelstam mass dictionary for a hard subset plus the null
half-parent label. The zero full-hard root is the only mass relation used. -/
theorem mass_extend_half_parent (H U : List ℕ) (a : ℕ)
    (s : ℕ → ℕ → K) (hH : H.Nodup) (hU : U.Sublist H)
    (ha : a ∉ H) (hd : ∀ i, s i i = 0) (hroot : sA s H = 0) :
    sA (extendTable H a s) (U ++ [a]) =
      (sA s U + sA s (complement H U)) / 2 := by
  let V := complement H U
  have haU : a ∉ U := fun hx => ha (hU.subset hx)
  have hsplit : sA s H = sA s U + sA s V + kdot s U V := by
    calc
      sA s H = sA s (U ++ V) :=
        DiskLeadingDuality.sA_perm s (hard_perm_split H U hH hU)
      _ = sA s U + sA s V + kdot s U V :=
        YMEYM.DiskCorrectionContactCalculus.sA_append s U V
  have hcross : kdot s U V = -(sA s U + sA s V) := by
    calc
      kdot s U V = sA s H - (sA s U + sA s V) := by rw [hsplit]; ring
      _ = -(sA s U + sA s V) := by rw [hroot]; ring
  rw [mass_extend_snoc H U a s haU, sum_halfPair,
    kdot_hard_split H U s hH hU hd, hcross]
  ring

/-- The complete hard word together with one half-parent label has zero
actual 029 root mass. -/
theorem mass_extend_full_root (H : List ℕ) (a : ℕ)
    (s : ℕ → ℕ → K) (hH : H.Nodup) (ha : a ∉ H)
    (hd : ∀ i, s i i = 0) (hroot : sA s H = 0) :
    sA (extendTable H a s) (H ++ [a]) = 0 := by
  have h := mass_extend_half_parent H H a s hH (List.Sublist.refl H)
    ha hd hroot
  have hcomp : complement H H = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    exact ((complement_mem H H i).mp hi).2 ((complement_mem H H i).mp hi).1
  simpa [hcomp, hroot, sA] using h

/-- The 029 mass sees only unordered pairs of distinct labels. This table
chooses the symmetric, zero-diagonal representative of any input table. -/
def canonical (s : ℕ → ℕ → K) (i j : ℕ) : K :=
  if i = j then 0 else sp s i j

theorem canonical_diagonal (s : ℕ → ℕ → K) (i : ℕ) :
    canonical s i i = 0 := by simp [canonical]

theorem canonical_symmetric (s : ℕ → ℕ → K) (i j : ℕ) :
    canonical s i j = canonical s j i := by
  by_cases hij : i = j
  · subst j; rfl
  · simp only [canonical, if_neg hij, if_neg (Ne.symm hij)]
    exact sp_comm s i j

theorem canonical_eq_of_symmetric_zero (s : ℕ → ℕ → K)
    (hs : ∀ i j, s i j = s j i) (hd : ∀ i, s i i = 0)
    (i j : ℕ) : canonical s i j = s i j := by
  by_cases hij : i = j
  · subst j; simp [canonical, hd]
  · by_cases hle : i ≤ j
    · simp [canonical, hij, sp, hle]
    · have hji : j ≤ i := Nat.le_of_lt (Nat.lt_of_not_ge hle)
      simp [canonical, hij, sp, hle, hji, hs]

theorem sp_canonical_offdiag (s : ℕ → ℕ → K) (i j : ℕ)
    (hij : i ≠ j) : sp (canonical s) i j = sp s i j := by
  by_cases h : i ≤ j
  · simp [sp, h, canonical, hij]
  · have hji : j ≤ i := Nat.le_of_lt (Nat.lt_of_not_ge h)
    simp [sp, h, hji, canonical, hij.symm]

theorem mass_canonical_of_nodup (s : ℕ → ℕ → K) (U : List ℕ)
    (hU : U.Nodup) : sA (canonical s) U = sA s U := by
  induction U with
  | nil => rfl
  | cons i U ih =>
    have hi : i ∉ U := (List.nodup_cons.mp hU).1
    have hU' : U.Nodup := (List.nodup_cons.mp hU).2
    rw [sA, sA, ih hU']
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    exact sp_canonical_offdiag s i j (fun he => hi (he ▸ hj))

def extendCanonical (H : List ℕ) (a : ℕ) (s : ℕ → ℕ → K) :
    ℕ → ℕ → K := extendTable H a (canonical s)

theorem extendCanonical_eq_extendTable (H : List ℕ) (a : ℕ)
    (s : ℕ → ℕ → K) (hs : ∀ i j, s i j = s j i)
    (hd : ∀ i, s i i = 0) :
    extendCanonical H a s = extendTable H a s := by
  have h : canonical s = s := by
    funext i j
    exact canonical_eq_of_symmetric_zero s hs hd i j
  simp [extendCanonical, h]

theorem extendCanonical_symmetric (H : List ℕ) (a : ℕ)
    (s : ℕ → ℕ → K) (i j : ℕ) :
    extendCanonical H a s i j = extendCanonical H a s j i :=
  extend_symmetric H a (canonical s) (canonical_symmetric s) i j

theorem extendCanonical_diagonal (H : List ℕ) (a : ℕ)
    (s : ℕ → ℕ → K) (i : ℕ) : extendCanonical H a s i i = 0 :=
  extend_diagonal H a (canonical s) (canonical_diagonal s) i

/-- The half-parent mass identity holds for an arbitrary input table after
the representative invisible to every Nodup 029 channel is chosen. -/
theorem mass_extendCanonical_half_parent (H U : List ℕ) (a : ℕ)
    (s : ℕ → ℕ → K) (hH : H.Nodup) (hU : U.Sublist H)
    (ha : a ∉ H) (hroot : sA s H = 0) :
    sA (extendCanonical H a s) (U ++ [a]) =
      (sA s U + sA s (complement H U)) / 2 := by
  have hroot' : sA (canonical s) H = 0 :=
    (mass_canonical_of_nodup s H hH).trans hroot
  have h := mass_extend_half_parent H U a (canonical s) hH hU ha
    (canonical_diagonal s) hroot'
  rw [mass_canonical_of_nodup s U (hH.sublist hU),
    mass_canonical_of_nodup s (complement H U)
      (complement_nodup H U hH)] at h
  exact h

theorem mass_extendCanonical_full_root (H : List ℕ) (a : ℕ)
    (s : ℕ → ℕ → K) (hH : H.Nodup) (ha : a ∉ H)
    (hroot : sA s H = 0) :
    sA (extendCanonical H a s) (H ++ [a]) = 0 := by
  apply mass_extend_full_root H a (canonical s) hH ha (canonical_diagonal s)
  exact (mass_canonical_of_nodup s H hH).trans hroot

theorem mass_extendCanonical_hard (H : List ℕ) (a : ℕ)
    (s : ℕ → ℕ → K) (U : List ℕ) (hU : U.Nodup)
    (ha : a ∉ U) : sA (extendCanonical H a s) U = sA s U := by
  change sA (extendTable H a (canonical s)) U = sA s U
  rw [mass_extend_hard H a (canonical s) U ha,
    mass_canonical_of_nodup s U hU]

/-- Reorder a sublist of any hard permutation back to the fixed hard order. -/
theorem sublist_perm_hard_filter (H r U : List ℕ) (hH : H.Nodup)
    (hr : r.Perm H) (hU : U.Sublist r) :
    U.Perm (H.filter (fun i => i ∈ U)) := by
  classical
  have hrN : r.Nodup := hH.perm hr.symm
  have hUN : U.Nodup := hrN.sublist hU
  have hFN : (H.filter (fun i => i ∈ U)).Nodup :=
    hH.sublist List.filter_sublist
  apply (List.perm_ext_iff_of_nodup hUN hFN).2
  intro x
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · intro hx
    exact ⟨(hr.mem_iff).mp (hU.subset hx), hx⟩
  · exact And.right

theorem complement_hard_filter (H U : List ℕ) :
    complement H (H.filter (fun i => i ∈ U)) = complement H U := by
  classical
  unfold complement
  apply List.filter_congr
  intro x hx
  simp [hx]

theorem mass_extendCanonical_anchor_perm (H r U : List ℕ) (a : ℕ)
    (s : ℕ → ℕ → K) (hH : H.Nodup) (hr : r.Perm H)
    (hU : U.Sublist r) (ha : a ∉ H) (hroot : sA s H = 0) :
    sA (extendCanonical H a s) (U ++ [a]) =
      (sA s U + sA s (complement H U)) / 2 := by
  classical
  let V := H.filter (fun i => i ∈ U)
  have hV : V.Sublist H := List.filter_sublist
  have hUV : U.Perm V := sublist_perm_hard_filter H r U hH hr hU
  have hmass := mass_extendCanonical_half_parent H V a s hH hV ha hroot
  have hperm : (U ++ [a]).Perm (V ++ [a]) := hUV.append_right [a]
  rw [← DiskLeadingDuality.sA_perm (extendCanonical H a s) hperm] at hmass
  rw [← DiskLeadingDuality.sA_perm s hUV,
    complement_hard_filter H U] at hmass
  exact hmass

/-- Every non-cut proper channel in every ordering of the extended hard word
is nonzero when the hard table has the 154 proper and half-parent conditions.
The excluded cut is exactly a permutation of the complete hard word. -/
theorem noncut_regular_of_half_parent (H : List ℕ) (a : ℕ)
    (s : ℕ → ℕ → K) (hH : H.Nodup) (ha : a ∉ H)
    (hroot : sA s H = 0) (hproper : ProperRegular s H)
    (hhalf : ∀ U : List ℕ, U.Sublist H → 0 < U.length →
      U.length < H.length →
        (sA s U + sA s (complement H U)) / 2 ≠ 0)
    (r : List ℕ) (hr : r.Perm H) (T : List ℕ)
    (hT : T.Sublist (r ++ [a])) (hT2 : 2 ≤ T.length)
    (hTproper : T.length < (r ++ [a]).length)
    (hnotcut : ¬ T.Perm r) : sA (extendCanonical H a s) T ≠ 0 := by
  classical
  have hrN : r.Nodup := hH.perm hr.symm
  have haR : a ∉ r := fun hx => ha ((hr.mem_iff).mp hx)
  obtain ⟨U, V, rfl, hU, hV⟩ := List.sublist_append_iff.mp hT
  rcases List.sublist_singleton.mp hV with hVnil | hVone
  · subst V
    simp only [List.append_nil] at *
    let U₀ := H.filter (fun i => i ∈ U)
    have hU₀sub : U₀.Sublist H := List.filter_sublist
    have hUperm : U.Perm U₀ := sublist_perm_hard_filter H r U hH hr hU
    have hUstrict : U.length < r.length := by
      have hle := hU.length_le
      have hne : U.length ≠ r.length := by
        intro he
        exact hnotcut (by rw [hU.eq_of_length he])
      omega
    have hU₀strict : U₀.length < H.length := by
      rw [← hUperm.length_eq, ← hr.length_eq]
      exact hUstrict
    have hreg := hproper U₀ hU₀sub hU₀strict U₀
      (List.Sublist.refl U₀) (by rw [← hUperm.length_eq]; exact hT2)
    rw [mass_extendCanonical_hard H a s U (hrN.sublist hU)
      (fun hx => haR (hU.subset hx)),
      DiskLeadingDuality.sA_perm s hUperm]
    exact hreg
  · subst V
    let U₀ := H.filter (fun i => i ∈ U)
    have hU₀sub : U₀.Sublist H := List.filter_sublist
    have hUperm : U.Perm U₀ := sublist_perm_hard_filter H r U hH hr hU
    have hUpos : 0 < U.length := by simp only [List.length_append, List.length_singleton] at hT2; omega
    have hUstrict : U.length < r.length := by
      simp only [List.length_append, List.length_singleton] at hTproper
      omega
    have hU₀pos : 0 < U₀.length := by rw [← hUperm.length_eq]; exact hUpos
    have hU₀strict : U₀.length < H.length := by
      rw [← hUperm.length_eq, ← hr.length_eq]
      exact hUstrict
    have hNZ := hhalf U₀ hU₀sub hU₀pos hU₀strict
    rw [← DiskLeadingDuality.sA_perm s hUperm,
      complement_hard_filter H U] at hNZ
    rw [mass_extendCanonical_anchor_perm H r U a s hH hr hU ha hroot]
    exact hNZ

/-- An arbitrary zero-root endpoint admits one affine path whose actual
extended table satisfies every non-cut proper channel in every hard order. -/
theorem noncut_regular_path_exists (s₀ : ℕ → ℕ → K)
    (H : List ℕ) (a : ℕ) (hH : H.Nodup) (hH3 : 3 ≤ H.length)
    (ha : a ∉ H) (hroot : sA s₀ H = 0) :
    ∃ t : ℕ → ℕ → K, ∃ p : ℕ → ℕ → PowerSeries K,
      p = affineTable s₀ t ∧ endpointTable p = s₀ ∧
      sA (extendCanonical H a (laurentTable p)) (H ++ [a]) = 0 ∧
      ∀ r : List ℕ, r.Perm H → ∀ T : List ℕ,
        T.Sublist (r ++ [a]) → 2 ≤ T.length →
        T.length < (r ++ [a]).length → ¬ T.Perm r →
        sA (extendCanonical H a (laurentTable p)) T ≠ 0 := by
  obtain ⟨t, p, hp, he, hrootp, hproper, hhalf⟩ :=
    half_parent_regular_path_exists s₀ H hH hH3 hroot
  refine ⟨t, p, hp, he, ?_, ?_⟩
  · exact mass_extendCanonical_full_root H a (laurentTable p) hH ha hrootp
  · intro r hr T hT hT2 hTproper hnotcut
    exact noncut_regular_of_half_parent H a (laurentTable p) hH ha
      hrootp hproper hhalf r hr T hT hT2 hTproper hnotcut

end YMEYM.HalfParentTable157
