import YMEYM.PionProjection

/-! The endpoint of a canonical disk ordering, and the odd propagators used by that word. -/
namespace PionProjection
open YMEYM

private theorem column_mem_iff {n : ℕ} {rho : List ℕ}
    (hn : 4 ≤ n) (hρ : rho ∈ DiskKernelRows.columns n) (r : ℕ) :
    r ∈ rho ↔ 2 ≤ r ∧ r ≤ n-2 := by
  have h : rho.Perm (DiskKernelRows.hardLabels n) := List.mem_permutations'.mp hρ
  rw [h.mem_iff, DiskKernelRows.hardLabels, List.mem_range'_1]
  omega

theorem endpointWord_data {n : ℕ} (hn : 4 ≤ n) {rho : List ℕ} (hρ : rho ∈ DiskKernelRows.columns n) :
    let W := [1] ++ rho ++ [n-1,n]
    W.Nodup ∧ W.length = n ∧ (∀ r, r ∈ W ↔ 1 ≤ r ∧ r ≤ n) := by
  dsimp only
  have h : rho.Perm (DiskKernelRows.hardLabels n) := List.mem_permutations'.mp hρ
  have hnd : rho.Nodup := h.nodup_iff.mpr List.nodup_range'
  have hlen : rho.length = n-3 := by rw [h.length_eq, DiskKernelRows.hardLabels, List.length_range']
  have h1 : 1 ∉ rho := fun hm => by have := (column_mem_iff hn hρ 1).mp hm; omega
  have he : n-1 ≠ n := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply (List.nodup_cons.mpr ⟨h1,hnd⟩).append (by simp [he])
    intro r hr hs
    have hbound : r ≤ n-2 := by
      rcases List.mem_cons.mp hr with rfl | hr
      · omega
      · exact ((column_mem_iff hn hρ r).mp hr).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil, hlen]
    omega
  · intro r
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, column_mem_iff hn hρ r]
    omega

theorem endpointWord_map {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {n : ℕ} (hn : 4 ≤ n) {rho : List ℕ} (hρ : rho ∈ DiskKernelRows.columns n)
    (k : ℕ → V) (P : V) :
    ([1] ++ rho ++ [n-1,n]).map (DiskSource.endpointLegN K k P n) = DiskSource.diskWord K k P rho := by
  have hr : rho.map (DiskSource.endpointLegN K k P n) = rho.map k := by
    apply List.map_congr_left
    intro r hm
    have hb := (column_mem_iff hn hρ r).mp hm
    simp [DiskSource.endpointLegN, show 1 ≤ r by omega, hb.2]
  have h1 : 1 ≤ n-2 := by omega
  have hlast : ¬ (n-1 ≤ n-2) := by omega
  have hfinal : ¬ (n ≤ n-2) := by omega
  simp [List.map_append,hr,DiskSource.diskWord,DiskSource.endpointLegN,h1,hlast,hfinal]

theorem properOdd_of_regularWord {K V α : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (x : α → V) (w : List α) (h : DiskSource.RegularWord B (w.map x)) :
    ∀ c : List α, c <:+: w → 3 ≤ c.length → c.length + 2 ≤ w.length → c.length % 2 = 1 →
      CayleyTrees.prop B (c.map x) ≠ 0 := by
  intro c hc h3 hlen hodd
  obtain ⟨s,t,hst⟩ := hc
  have hw : w = s ++ (c ++ t) := by rw [← hst,List.append_assoc]
  have hl : w.length = s.length + (c.length+t.length) := by rw [hw]; simp
  have hm : w.map x = s.map x ++ (c.map x ++ t.map x) := by rw [hw]; simp
  have hs : DiskSource.subBlock (w.map x) s.length c.length = c.map x := by
    rw [DiskSource.subBlock,hm,List.drop_left' (by simp),List.take_left' (by simp)]
  have hv := h s.length c.length h3 (by simpa using hlen) hodd (by simp only [List.length_map]; omega)
  rwa [hs] at hv

end PionProjection
