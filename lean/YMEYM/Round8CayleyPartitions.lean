import YMEYM.CayleyTrees
import YMEYM.ActualVectorCutCollapsed

/-! Odd partitions compatible with an interval carry exactly the contracted odd partitions. -/
set_option autoImplicit false

namespace PionProjection.Residues.CayleyCut
noncomputable section

open YMEYM CayleyTrees ActualVectorCutCollapsedWords

def ContainsPart (I : List ℕ) (parts : List (List ℕ)) : Prop :=
  ∃ X ∈ parts, I <:+: X

noncomputable instance (I : List ℕ) : DecidablePred (ContainsPart I) := Classical.decPred _

private theorem part_disjoint {p : List (List ℕ)} (h : p.flatten.Nodup) {A B : List ℕ}
    (hA : A ∈ p) (hB : B ∈ p) (hAB : A ≠ B) : List.Disjoint A B := by
  induction p with
  | nil => simp at hA
  | cons T p ih =>
    have hh := List.nodup_append'.mp (show (T ++ p.flatten).Nodup from h)
    rw [List.mem_cons] at hA hB
    rcases hA with rfl | hA <;> rcases hB with rfl | hB
    · contradiction
    · exact fun _ hx hy => (List.disjoint_left.mp hh.2.2) hx (List.mem_flatten.mpr ⟨B, hB, hy⟩)
    · exact fun _ hx hy => (List.disjoint_left.mp hh.2.2) hy (List.mem_flatten.mpr ⟨A, hA, hx⟩)
    · exact ih hh.2.1 hA hB

theorem outside_part {p : List (List ℕ)} (h : p.flatten.Nodup) {I A B : List ℕ}
    (hA : A ∈ p) (hB : B ∈ p) (hAB : A ≠ B) (hI : I <:+: A) :
    ∀ a ∈ B, a ∉ I :=
  outside_of_disjoint_cut (part_disjoint h hA hB hAB) hI

private theorem map_flatten_contract (head node : ℕ) (tail : List ℕ) (p : List (List ℕ)) :
    (p.map (contract head tail node)).flatten = contract head tail node p.flatten := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.map_cons, List.flatten_cons, contract_append, ih]

private theorem map_flatten_expand (I : List ℕ) (node : ℕ) (p : List (List ℕ)) :
    (p.map (expand I node)).flatten = expand I node p.flatten := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.map_cons, List.flatten_cons, expand_append, ih]

private theorem expand_parity (I : List ℕ) (hI : I.length % 2 = 1) (node : ℕ) (X : List ℕ) :
    (expand I node X).length % 2 = X.length % 2 := by
  induction X with
  | nil => rfl
  | cons r X ih =>
    by_cases h : r = node
    · change ((if r = node then I else [r]) ++ expand I node X).length % 2 = _
      simp only [h, ite_true, List.length_append, List.length_cons]
      omega
    · change ((if r = node then I else [r]) ++ expand I node X).length % 2 = _
      simp only [h, ite_false, List.length_append, List.length_nil, List.length_cons]
      omega

private theorem part_nd_of_nd_flatten {p : List (List ℕ)} (h : p.flatten.Nodup)
    (hn : ∀ X ∈ p, X ≠ []) : p.Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons X p ih =>
    have hh := List.nodup_append'.mp (show (X ++ p.flatten).Nodup from h)
    refine List.nodup_cons.mpr ⟨?_, ih hh.2.1 (fun A ha => hn A (List.mem_cons_of_mem X ha))⟩
    intro hX
    have hne := hn X List.mem_cons_self
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil X hne
    exact (List.disjoint_left.mp hh.2.2) ha (List.mem_flatten.mpr ⟨X, hX, ha⟩)

theorem part_expand_contract {head node : ℕ} {tail T : List ℕ} (hd : T.Nodup)
    (hn : node ∉ T) {p : List (List ℕ)} (hp : p ∈ oddSplits T)
    (hg : ContainsPart (head :: tail) p) {X : List ℕ} (hx : X ∈ p) :
    expand (head :: tail) node (contract head tail node X) = X := by
  have hFlat := flatten_of_mem_oddSplits hp
  have hXT : X <:+: T := hFlat ▸ List.infix_of_mem_flatten hx
  have hnX : node ∉ X := fun h => hn (hXT.sublist.subset h)
  by_cases h : head :: tail <:+: X
  · exact (contract_of_infix (hXT.sublist.nodup hd) hnX h).1
  · obtain ⟨Y, hy, hY⟩ := hg
    have hYX : Y ≠ X := fun e => h (e ▸ hY)
    exact expand_contract_outside head node tail (outside_part (hFlat.symm ▸ hd) hy hx hYX hY) hnX

theorem contract_partition {head node : ℕ} {tail T : List ℕ} (hd : T.Nodup)
    (hn : node ∉ T) (ho : (head :: tail).length % 2 = 1) {p : List (List ℕ)}
    (hp : p ∈ oddSplits T) (hg : ContainsPart (head :: tail) p) :
    p.map (contract head tail node) ∈ oddSplits (contract head tail node T) := by
  obtain ⟨hf, _, hpOdd, hpThree, hpAll⟩ := mem_oddSplits_iff.mp hp
  apply mem_oddSplits_iff.mpr
  refine ⟨by rw [map_flatten_contract, hf], ?_, by simpa using hpOdd, by simpa using hpThree, ?_⟩
  · intro X hx
    obtain ⟨Y, hy, rfl⟩ := List.mem_map.mp hx
    intro hh
    have he := part_expand_contract hd hn hp hg hy
    rw [hh, show expand (head :: tail) node [] = [] from rfl] at he
    exact (mem_oddSplits_iff.mp hp).2.1 Y hy he.symm
  · intro X hx
    obtain ⟨Y, hy, rfl⟩ := List.mem_map.mp hx
    rw [← expand_parity (head :: tail) ho node, part_expand_contract hd hn hp hg hy]
    exact hpAll Y hy

theorem expand_partition {head node : ℕ} {tail T : List ℕ} (hd : T.Nodup)
    (hn : node ∉ T) (hi : head :: tail <:+: T) (ho : (head :: tail).length % 2 = 1)
    {p : List (List ℕ)} (hp : p ∈ oddSplits (contract head tail node T)) :
    p.map (expand (head :: tail) node) ∈ oddSplits T ∧
      ContainsPart (head :: tail) (p.map (expand (head :: tail) node)) := by
  obtain ⟨hf, hpne, hpOdd, hpThree, hpAll⟩ := mem_oddSplits_iff.mp hp
  obtain ⟨he, _, hm⟩ := contract_of_infix hd hn hi
  constructor
  · apply mem_oddSplits_iff.mpr
    refine ⟨by rw [map_flatten_expand, hf, he], ?_, by simpa using hpOdd,
      by simpa using hpThree, ?_⟩
    · intro X hx
      obtain ⟨Y, hy, rfl⟩ := List.mem_map.mp hx
      exact fun hz => hpne Y hy ((expand_eq_nil_iff _ _ (by simp) _).mp hz)
    · intro X hx
      obtain ⟨Y, hy, rfl⟩ := List.mem_map.mp hx
      rw [expand_parity (head :: tail) ho]
      exact hpAll Y hy
  · rw [← hf] at hm
    obtain ⟨X, hx, hnX⟩ := List.mem_flatten.mp hm
    exact ⟨_, List.mem_map_of_mem hx, cut_infix_expand_of_node_mem _ _ hnX⟩

private theorem map_contract_injective {head node : ℕ} {tail T : List ℕ} (hd : T.Nodup)
    (hn : node ∉ T) {p p' : List (List ℕ)}
    (hp : p ∈ oddSplits T) (hg : ContainsPart (head :: tail) p)
    (hp' : p' ∈ oddSplits T) (hg' : ContainsPart (head :: tail) p')
    (h : p.map (contract head tail node) = p'.map (contract head tail node)) : p = p' := by
  have h' := congrArg (List.map (expand (head :: tail) node)) h
  simp only [List.map_map] at h'
  have pfix {p : List (List ℕ)} (hp : p ∈ oddSplits T) (hg : ContainsPart (head :: tail) p) :
      p.map (expand (head :: tail) node ∘ contract head tail node) = p := by
    conv_rhs => rw [← List.map_id p]
    exact List.map_congr_left fun _ hm => part_expand_contract hd hn hp hg hm
  rw [pfix hp hg, pfix hp' hg'] at h'
  exact h'

theorem partition_permutation {head node : ℕ} {tail T : List ℕ} (hd : T.Nodup)
    (hn : node ∉ T) (hi : head :: tail <:+: T) (ho : (head :: tail).length % 2 = 1) :
    (((oddSplits T).filter (fun p => decide (ContainsPart (head :: tail) p))).map
      (fun p => p.map (contract head tail node))).Perm (oddSplits (contract head tail node T)) := by
  let P := (oddSplits T).filter (fun p => decide (ContainsPart (head :: tail) p))
  have hmem (p : List (List ℕ)) : p ∈ P ↔ p ∈ oddSplits T ∧ ContainsPart (head :: tail) p := by
    simp [P]
  have hnd : (P.map (fun p => p.map (contract head tail node))).Nodup := by
    apply ((nodup_oddSplits T).filter _).map_on
    intro p hp p' hp' he
    exact map_contract_injective hd hn ((hmem p).mp hp).1 ((hmem p).mp hp).2
      ((hmem p').mp hp').1 ((hmem p').mp hp').2 he
  apply (List.perm_ext_iff_of_nodup hnd (nodup_oddSplits _)).mpr
  intro p
  constructor
  · intro hp
    obtain ⟨X, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hp, hg⟩ := (hmem X).mp hx
    exact contract_partition hd hn ho hp hg
  · intro hp
    have hExp := expand_partition hd hn hi ho hp
    refine List.mem_map.mpr ⟨_, (hmem _).mpr hExp, ?_⟩
    simp only [List.map_map]
    have hI := hi.sublist.nodup hd
    conv_rhs => rw [← List.map_id p]
    apply List.map_congr_left
    intro X hx
    apply contract_expand (List.nodup_cons.mp hI).1
    intro a ha
    apply alphabet_contract head node tail T a
    exact ((flatten_of_mem_oddSplits hp) ▸ List.infix_of_mem_flatten hx).sublist.subset ha

theorem marked_other_family {head : ℕ} {tail T : List ℕ} (hd : T.Nodup)
    {p : List (List ℕ)} (hp : p ∈ oddSplits T) {X : List ℕ} (hx : X ∈ p) (hIX : head :: tail <:+: X) :
    ∃ l r, p = l ++ X :: r ∧ ∀ Y ∈ l ++ r, ∀ a ∈ Y, a ∉ head :: tail := by
  obtain ⟨l, r, he⟩ := List.mem_iff_append.mp hx
  have hf := flatten_of_mem_oddSplits hp
  have hpd := part_nd_of_nd_flatten (hf.symm ▸ hd) (mem_oddSplits_iff.mp hp).2.1
  have hX : X ∉ l ++ r := by
    rw [he, List.nodup_append', List.nodup_cons] at hpd
    intro hh
    rcases List.mem_append.mp hh with hh | hh
    · exact hpd.2.2 hh List.mem_cons_self
    · exact hpd.2.1.1 hh
  refine ⟨l, r, he, ?_⟩
  intro Y hy a ha
  have hY : Y ∈ p := by rw [he]; simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto
  exact outside_part (hf.symm ▸ hd) hx hY (fun h => hX (h.symm ▸ hy)) hIX a ha

end
end PionProjection.Residues.CayleyCut
