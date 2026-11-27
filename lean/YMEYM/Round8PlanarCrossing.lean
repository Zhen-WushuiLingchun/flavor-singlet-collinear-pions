import YMEYM.Round8Batch3

/-! Consecutiveness and compatibility of actual planar-tree cuts. -/
set_option autoImplicit false

namespace PionProjection.PlanarTrees
noncomputable section

open YMEYM PlanarTreeCore20261015

private theorem leftInfix (u v : List ℕ) : u <:+: u ++ v := ⟨[], v, by simp⟩

private theorem rightInfix (u v : List ℕ) : v <:+: u ++ v := ⟨u, [], by simp⟩

mutual
private theorem block_infix : ∀ (t : PlanarTree ℕ) (X : List ℕ), X ∈ blocks t → X <:+: leafWord t
  | .leaf _, _, h => False.elim (List.not_mem_nil h)
  | .node f, X, h => by
    rw [blocks, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], [], by simp [leafWord]⟩
    · exact forestBlock_infix f X h
private theorem forestBlock_infix : ∀ (f : PlanarForest ℕ) (X : List ℕ),
    X ∈ forestBlocks f → X <:+: forestWord f
  | .nil, _, h => False.elim (List.not_mem_nil h)
  | .cons t f, X, h => by
    rw [forestBlocks, List.mem_append] at h
    rcases h with h | h
    · exact (block_infix t X h).trans (leftInfix _ _)
    · exact (forestBlock_infix f X h).trans (rightInfix _ _)
end

private theorem disjoint_blocks {u v X Y : List ℕ} (h : (u ++ v).Nodup)
    (hX : X <:+: u) (hY : Y <:+: v) : List.Disjoint X Y := by
  intro a ha hb
  exact List.disjoint_of_nodup_append h (hX.sublist.subset ha) (hY.sublist.subset hb)

private def NestedOrDisjoint (X Y : List ℕ) : Prop := X <:+: Y ∨ Y <:+: X ∨ List.Disjoint X Y

private theorem nested_swap {X Y : List ℕ} (h : NestedOrDisjoint X Y) : NestedOrDisjoint Y X := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

mutual
private theorem blocks_nested : ∀ (t : PlanarTree ℕ) (_ht : (leafWord t).Nodup)
    (X Y : List ℕ), X ∈ blocks t → Y ∈ blocks t → NestedOrDisjoint X Y
  | .leaf _, _, _, _, h, _ => False.elim (List.not_mem_nil h)
  | .node f, ht, X, Y, hx, hy => by
    rw [blocks, List.mem_cons] at hx hy
    rcases hx with rfl | hx
    · exact Or.inr (Or.inl (block_infix (.node f) Y (by simpa only [blocks, List.mem_cons] using hy)))
    rcases hy with rfl | hy
    · exact Or.inl (forestBlock_infix f X hx)
    · exact forestBlocks_nested f ht X Y hx hy
private theorem forestBlocks_nested : ∀ (f : PlanarForest ℕ) (_ht : (forestWord f).Nodup)
    (X Y : List ℕ), X ∈ forestBlocks f → Y ∈ forestBlocks f → NestedOrDisjoint X Y
  | .nil, _, _, _, h, _ => False.elim (List.not_mem_nil h)
  | .cons t f, ht, X, Y, hx, hy => by
    have hd := List.nodup_append'.mp (show (leafWord t ++ forestWord f).Nodup from ht)
    rw [forestBlocks, List.mem_append] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact blocks_nested t hd.1 X Y hx hy
    · exact Or.inr (Or.inr (disjoint_blocks ht (block_infix t X hx) (forestBlock_infix f Y hy)))
    · exact nested_swap (Or.inr (Or.inr
        (disjoint_blocks ht (block_infix t Y hy) (forestBlock_infix f X hx))))
    · exact forestBlocks_nested f hd.2.1 X Y hx hy
end

private theorem forestBlock_child : ∀ (f : PlanarForest ℕ) (X : List ℕ), X ∈ forestBlocks f →
    ∃ t ∈ children f, X ∈ blocks t
  | .nil, _, h => False.elim (List.not_mem_nil h)
  | .cons t f, X, h => by
    rw [forestBlocks, List.mem_append] at h
    rcases h with h | h
    · exact ⟨t, List.mem_cons_self, h⟩
    · obtain ⟨u, hu, hx⟩ := forestBlock_child f X h
      exact ⟨u, List.mem_cons_of_mem _ hu, hx⟩

private theorem forestBlock_length_lt {f : PlanarForest ℕ} (ht : Admissible (.node f))
    {X : List ℕ} (hx : X ∈ forestBlocks f) : X.length < (forestWord f).length := by
  obtain ⟨t, ht', hx'⟩ := forestBlock_child f X hx
  have hm : leafWord t ∈ childWords f := by
    rw [childWords_map]
    exact List.mem_map.mpr ⟨_, ht', rfl⟩
  have hlen := ArcOddSplits20261015.length_add_two_le_of_mem_oddSplits (root_partition f ht) hm
  have hX := (block_infix t X hx').length_le
  omega

mutual
private theorem blocks_admissible : ∀ (t : PlanarTree ℕ), (leafWord t).Nodup → Admissible t →
    (blocks t).Nodup ∧ ∀ X ∈ blocks t, 3 ≤ X.length ∧ X.length % 2 = 1
  | .leaf _, _, _ => by simp [blocks]
  | .node f, hn, ht => by
    have h := forestBlocks_admissible f hn ht.2.2
    rw [blocks, List.nodup_cons]
    refine ⟨⟨fun hm => (Nat.lt_irrefl _) (forestBlock_length_lt ht hm), h.1⟩, ?_⟩
    intro X hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨le_trans ht.2.1 (forest_bounds f ht.2.2).1, tree_parity (.node f) ht⟩
    · exact h.2 X hx
private theorem forestBlocks_admissible : ∀ (f : PlanarForest ℕ), (forestWord f).Nodup → AdmissibleForest f →
    (forestBlocks f).Nodup ∧ ∀ X ∈ forestBlocks f, 3 ≤ X.length ∧ X.length % 2 = 1
  | .nil, _, _ => by simp [forestBlocks]
  | .cons t f, hn, hf => by
    have hd := List.nodup_append'.mp (show (leafWord t ++ forestWord f).Nodup from hn)
    have hl := blocks_admissible t hd.1 hf.1
    have hr := forestBlocks_admissible f hd.2.1 hf.2
    rw [forestBlocks, List.nodup_append']
    refine ⟨⟨hl.1, hr.1, ?_⟩, ?_⟩
    · intro X hx hy
      have hdisj := disjoint_blocks hn (block_infix t X hx) (forestBlock_infix f X hy)
      have hlen := (hl.2 X hx).1
      cases X with
      | nil => simp at hlen
      | cons x xs => exact hdisj List.mem_cons_self List.mem_cons_self
    · intro X hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hl.2 X hx
      · exact hr.2 X hx
end

private theorem nested_finsets {t : PlanarTree ℕ} (ht : (leafWord t).Nodup)
    {A B : Finset ℕ} (hA : A ∈ (blocks t).map List.toFinset)
    (hB : B ∈ (blocks t).map List.toFinset) : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hA
  obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hB
  rcases blocks_nested t ht X Y hX hY with h | h | h
  · exact Or.inl (fun a ha => List.mem_toFinset.mpr (h.sublist.subset (List.mem_toFinset.mp ha)))
  · exact Or.inr (Or.inl (fun a ha => List.mem_toFinset.mpr (h.sublist.subset (List.mem_toFinset.mp ha))))
  · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun _ ha hb =>
      h (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)))

private theorem contradict_nested {A B : Finset ℕ} {x y z : ℕ}
    (h : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (hxA : x ∈ A) (hxB : x ∈ B) (hyA : y ∈ A) (hyB : y ∉ B)
    (hzA : z ∉ A) (hzB : z ∈ B) : False := by
  rcases h with h | h | h
  · exact hyB (h hyA)
  · exact hzA (h hzB)
  · exact Finset.disjoint_left.mp h hxA hxB

private theorem crossing_cuts (W : List ℕ) (t : PlanarTree ℕ) (ht : (leafWord t).Nodup)
    (S T : Finset ℕ) (hS : S ⊆ W.toFinset) (hT : T ⊆ W.toFinset)
    (hST : (S ∩ T).Nonempty) (hSt : (S \ T).Nonempty) (hTs : (T \ S).Nonempty)
    (hwhole : S ∪ T ≠ W.toFinset) : ¬ (IsCut W (blocks t) S ∧ IsCut W (blocks t) T) := by
  obtain ⟨x, hx⟩ := hST
  obtain ⟨y, hy⟩ := hSt
  obtain ⟨z, hz⟩ := hTs
  obtain ⟨hxS, hxT⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyS, hyT⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hzT, hzS⟩ := Finset.mem_sdiff.mp hz
  have hq : ¬ W.toFinset ⊆ S ∪ T := fun h => hwhole
    (Finset.Subset.antisymm (Finset.union_subset hS hT) h)
  obtain ⟨q, hqW, hqU⟩ := Finset.not_subset.mp hq
  have hqS : q ∉ S := fun h => hqU (Finset.mem_union.mpr (Or.inl h))
  have hqT : q ∉ T := fun h => hqU (Finset.mem_union.mpr (Or.inr h))
  rintro ⟨hcS, hcT⟩
  rcases hcS with hcS | hcS <;> rcases hcT with hcT | hcT
  · exact contradict_nested (nested_finsets ht hcS hcT) hxS hxT hyS hyT hzS hzT
  · exact contradict_nested (nested_finsets ht hcS hcT) hyS
      (Finset.mem_sdiff.mpr ⟨hS hyS, hyT⟩) hxS (fun h => (Finset.mem_sdiff.mp h).2 hxT)
      hqS (Finset.mem_sdiff.mpr ⟨hqW, hqT⟩)
  · exact contradict_nested (nested_finsets ht hcS hcT)
      (Finset.mem_sdiff.mpr ⟨hT hzT, hzS⟩) hzT (Finset.mem_sdiff.mpr ⟨hqW, hqS⟩)
      hqT (fun h => (Finset.mem_sdiff.mp h).2 hxS) hxT
  · exact contradict_nested (nested_finsets ht hcS hcT) (Finset.mem_sdiff.mpr ⟨hqW, hqS⟩)
      (Finset.mem_sdiff.mpr ⟨hqW, hqT⟩) (Finset.mem_sdiff.mpr ⟨hT hzT, hzS⟩)
      (fun h => (Finset.mem_sdiff.mp h).2 hzT) (fun h => (Finset.mem_sdiff.mp h).2 hyS)
      (Finset.mem_sdiff.mpr ⟨hS hyS, hyT⟩)

theorem crossingContract : CrossingContract := by
  intro W t hW ht
  have hnd : (leafWord t).Nodup := ht.symm ▸ (List.dropLast_sublist W).nodup hW
  refine ⟨fun X hX => ht ▸ block_infix t X hX, fun X hX Y hY => blocks_nested t hnd X Y hX hY,
    blocks_admissible t hnd,
    crossing_cuts W t hnd, ?_⟩
  intro I a b hI hne ha hb hab haI hbI hW'
  apply crossing_cuts W t hnd (insert a I) (insert b I)
  · exact Finset.insert_subset (List.mem_toFinset.mpr ha) hI
  · exact Finset.insert_subset (List.mem_toFinset.mpr hb) hI
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_of_mem hx⟩⟩
  · exact ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, by simp [hab, haI]⟩⟩
  · exact ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, by simp [hab.symm, hbI]⟩⟩
  · convert hW' using 1
    ext x
    simp [or_left_comm]

end
end PionProjection.PlanarTrees
