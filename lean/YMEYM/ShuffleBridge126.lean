import YMEYM.BraidedShuffleCoefficient102
import YMEYM.DiskKernelRows

/-! Bridge the 029 positional shuffle generator to 102's inductive
`IsListShuffle` support predicate. -/
set_option autoImplicit false

namespace YMEYM.ActualBGFolded126

open DiskKernelRows BraidedShuffleCoefficient102

variable {α : Type*}
noncomputable section
local instance propDecidable126 (p : Prop) : Decidable p := Classical.propDecidable p

theorem listShuffle_nil_left : ∀ (W P : List α),
    IsListShuffle [] W P → P = W := by
  intro W
  induction W with
  | nil =>
      intro P h
      cases h
      rfl
  | cons x W ih =>
      intro P h
      cases h with
      | takeRight _ h' => simp [ih _ h']

theorem listShuffle_nil_right : ∀ (U P : List α),
    IsListShuffle U [] P → P = U := by
  intro U
  induction U with
  | nil =>
      intro P h
      cases h
      rfl
  | cons x U ih =>
      intro P h
      cases h with
      | takeLeft _ h' => simp [ih _ h']

/-- The two independently defined positional shuffle notions agree on every
word, including repeated-label inputs (where multiplicity is not asserted). -/
theorem listShuffle_iff_mem : ∀ (U W P : List α),
    IsListShuffle U W P ↔ P ∈ shuffles U W := by
  intro U
  induction U with
  | nil =>
      intro W P
      constructor
      · intro h
        simp only [shuffles_nil_left, List.mem_singleton]
        exact listShuffle_nil_left W P h
      · intro h
        simp only [shuffles_nil_left, List.mem_singleton] at h
        subst P
        induction W with
        | nil => exact IsListShuffle.nil
        | cons x xs ih => exact IsListShuffle.takeRight x ih
  | cons x U ihU =>
      intro W
      induction W with
      | nil =>
          intro P
          constructor
          · intro h
            simp only [shuffles_nil_right, List.mem_singleton]
            exact listShuffle_nil_right (x :: U) P h
          · intro h
            simp only [shuffles_nil_right, List.mem_singleton] at h
            subst P
            have hnil : IsListShuffle U [] U := (ihU [] U).mpr (by simp)
            exact IsListShuffle.takeLeft x hnil
      | cons y W ihW =>
          intro P
          constructor
          · intro h
            cases h with
            | takeLeft _ h' =>
                rw [shuffles_cons_cons]
                apply List.mem_append.mpr
                left
                apply List.mem_map.mpr
                exact ⟨_, (ihU (y :: W) _).mp h', rfl⟩
            | takeRight _ h' =>
                rw [shuffles_cons_cons]
                apply List.mem_append.mpr
                right
                apply List.mem_map.mpr
                exact ⟨_, (ihW _).mp h', rfl⟩
          · intro h
            rw [shuffles_cons_cons] at h
            rcases List.mem_append.mp h with h | h
            · obtain ⟨P', hP', rfl⟩ := List.mem_map.mp h
              exact IsListShuffle.takeLeft x ((ihU (y :: W) P').mpr hP')
            · obtain ⟨P', hP', rfl⟩ := List.mem_map.mp h
              exact IsListShuffle.takeRight y ((ihW P').mpr hP')

/-- On disjoint words without repeated labels, each positional shuffle word
occurs once in the concrete 029 generator. -/
theorem shuffles_nodup (U W : List α)
    (hU : U.Nodup) (hW : W.Nodup)
    (hD : ∀ z, z ∈ U → z ∈ W → False) :
    (shuffles U W).Nodup := by
  induction U generalizing W with
  | nil => simp
  | cons x U ihU =>
      induction W with
      | nil => simp
      | cons y W ihW =>
          have hxU := (List.nodup_cons.mp hU)
          have hyW := (List.nodup_cons.mp hW)
          have hD1 : ∀ z, z ∈ U → z ∈ y :: W → False := by
            intro z hzU hzW
            exact hD z (by simp [hzU]) hzW
          have hD2 : ∀ z, z ∈ x :: U → z ∈ W → False := by
            intro z hzU hzW
            exact hD z hzU (by simp [hzW])
          have hxy : x ≠ y := by
            intro heq
            exact hD x (by simp) (by simp [heq])
          rw [shuffles_cons_cons]
          apply List.Nodup.append
          · exact (ihU (y :: W) hxU.2 hW hD1).map
              (by intro a b h; exact (List.cons.inj h).2)
          · exact (ihW hyW.2 hD2).map
              (by intro a b h; exact (List.cons.inj h).2)
          · apply List.disjoint_left.mpr
            intro v hv1 hv2
            obtain ⟨p, _, hp⟩ := List.mem_map.mp hv1
            obtain ⟨q, _, hq⟩ := List.mem_map.mp hv2
            exact hxy (List.cons.inj (hp.trans hq.symm)).1

/-- With distinct labels, 122's filtered permutation enumeration and 029's
positional shuffle enumeration are the same finite multiset of words. -/
theorem filtered_permutations_perm_shuffles [DecidableEq α]
    (L U W : List α) (hL : L.Nodup) (hUW : (U ++ W).Perm L) :
    ((L.permutations').filter fun P => IsListShuffle U W P).Perm
      (shuffles U W) := by
  have hAll : (L.permutations').Nodup :=
    ((List.permutations_perm_permutations' L).nodup_iff).mp
      (List.nodup_permutations L hL)
  have hFiltered : ((L.permutations').filter fun P =>
      IsListShuffle U W P).Nodup := hAll.filter _
  have hUWnodup : (U ++ W).Nodup := hUW.nodup_iff.mpr hL
  have hParts := List.nodup_append'.mp hUWnodup
  have hD : ∀ z, z ∈ U → z ∈ W → False := by
    intro z hzU hzW
    exact (List.disjoint_left.mp hParts.2.2) hzU hzW
  have hShuffle : (shuffles U W).Nodup :=
    shuffles_nodup U W hParts.1 hParts.2.1 hD
  apply (List.perm_ext_iff_of_nodup hFiltered hShuffle).mpr
  intro P
  simp only [List.mem_filter, List.mem_permutations']
  constructor
  · intro h
    exact (listShuffle_iff_mem U W P).mp (by simpa using h.2)
  · intro h
    exact ⟨(perm_of_mem_shuffles U W P h).trans hUW,
      by simpa using (listShuffle_iff_mem U W P).mpr h⟩

end
end YMEYM.ActualBGFolded126
