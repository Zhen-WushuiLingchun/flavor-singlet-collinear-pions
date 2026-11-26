import YMEYM.HiddenZerosBase

/-! Four differentiated disjoint source blocks require at least four charged letters. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros
open YMEYM
open scoped BigOperators

universe u v

noncomputable section

private theorem nonzero_block_contains_charge {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (P : V) (w : List V) (S : Finset (Fin w.length))
    (hcharge : ∀ i : Fin w.length, i ∉ S → B (w.get i) P = 0)
    (b : List (Fin w.length)) (hb : ChiralAction.tBlock B P (b.map w.get) ≠ 0) :
    ∃ i ∈ S, i ∈ b := by
  classical
  by_contra! h
  apply hb
  rw [ChiralAction.tBlock, CayleyTrees.total, GramTableDeterminacy256.bilin_list_sum_left]
  simp only [List.map_map]
  rw [List.sum_eq_zero, mul_zero]
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  exact hcharge i (fun hs => h i hs hi)

private theorem separated_block_charge {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (P : V) (w : List V) (S : Finset (Fin w.length))
    (hS : S.card ≤ 3) (hcharge : ∀ i : Fin w.length, i ∉ S → B (w.get i) P = 0)
    (p : List (List (Fin w.length))) (hnd : p.flatten.Nodup) :
    ChiralAction.Vlist ((p.map (List.map w.get)).map (ChiralAction.tBlock B P)) = 0 := by
  classical
  rw [ChiralAction.Vlist, List.length_map, List.length_map, ChiralAction.Vphi, ChiralAction.oddGapSum_eq]
  apply mul_eq_zero.mpr
  right
  apply Finset.sum_eq_zero
  intro t ht
  obtain ⟨a, b, c, d⟩ := t
  obtain ⟨hab, hbc, hcd, -⟩ := (ChiralAction.mem_oddGapSets_iff p.length (a, b, c, d)).mp ht
  change a.val < b.val at hab
  change b.val < c.val at hbc
  change c.val < d.val at hcd
  let charged (j : Fin p.length) : K := ChiralAction.tBlock B P ((p.get j).map w.get)
  have hentry (j : Fin p.length) :
      (((p.map (List.map w.get)).map (ChiralAction.tBlock B P)).getD (j : ℕ) 0) = charged j := by
    simp [charged, j.isLt]
  simp only [ChiralAction.quad, hentry]
  by_contra hnon
  have h0 : charged a ≠ 0 := fun hz => hnon (by simp [hz])
  have h1 : charged b ≠ 0 := fun hz => hnon (by simp [hz])
  have h2 : charged c ≠ 0 := fun hz => hnon (by simp [hz])
  have h3 : charged d ≠ 0 := fun hz => hnon (by simp [hz])
  let select : Fin 4 → Fin p.length := ![a, b, c, d]
  have hsinc : StrictMono select := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [select] at hij ⊢ <;> omega
  have hex (i : Fin 4) : ∃ x ∈ S, x ∈ p.get (select i) := by
    apply nonzero_block_contains_charge B P w S hcharge
    change charged (select i) ≠ 0
    fin_cases i <;> assumption
  choose label hmem hblock using hex
  have hpair := (List.nodup_flatten.mp hnd).2
  have hdistinct (i j : Fin 4) (hij : i < j) : label i ≠ label j := by
    have hi := (select i).isLt
    have hj := (select j).isLt
    have hlt := hsinc hij
    have hd := List.pairwise_iff_getElem.mp hpair _ _ hi hj hlt
    intro he
    exact (List.disjoint_left.mp hd) (hblock i) (he ▸ hblock j)
  have hinj : Function.Injective label := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hdistinct i j h he).elim
    · exact h
    · exact (hdistinct j i h he.symm).elim
  have hcard : (Finset.univ : Finset (Fin 4)).card ≤ S.card :=
    Finset.card_le_card_of_injOn label (fun i _ => hmem i) hinj.injOn
  simp at hcard
  omega

theorem bulkZero : BulkZeroContract.{u, v} := by
  intro K _ _ V _ _ B P w S hS hcharge
  classical
  let ind := List.finRange w.length
  have hw : ind.map w.get = w := List.map_get_finRange w
  unfold ChiralAction.treeSum
  conv => lhs; arg 1; arg 1; ext j; rw [← hw, ← List.map_rotate, ChiralAction.srcSplits_map, List.map_map]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  have hflat := (ChiralAction.mem_srcSplits_iff.mp hp).1
  have hnd : p.flatten.Nodup := hflat.symm ▸
    List.nodup_rotate.mpr (List.nodup_finRange w.length)
  simp only [Function.comp_apply, separated_block_charge B P w S hS hcharge p hnd,
    mul_zero, zero_mul]

end
end PionProjection.HiddenZeros

