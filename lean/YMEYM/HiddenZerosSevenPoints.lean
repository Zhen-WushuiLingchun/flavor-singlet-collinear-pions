import YMEYM.HiddenZerosSeven

/-! Exact seven-point fixture checks on the chiral side. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros
open YMEYM
open scoped BigOperators

noncomputable section

theorem tableOfPairs_isTable (r : ℕ) (L : List ℚ) : IsTable r (tableOfPairs r L) := by
  constructor
  · intro i j
    change pairEntry r L i.val j.val = pairEntry r L j.val i.val
    rcases lt_trichotomy i.val j.val with h | h | h
    · simp [pairEntry, h, not_lt_of_ge h.le]
    · simp [h]
    · simp [pairEntry, h, not_lt_of_ge h.le]
  · intro i
    simp [tableOfPairs, pairEntry]

theorem regularSeven_of_triples {K : Type*} [Field K] [CharZero K]
    (s : Fin 6 → Fin 6 → K) (hs : IsTable 6 s)
    (hnz : ∀ a : Fin 6, s a (a+1) + s a (a+2) + s (a+1) (a+2) ≠ 0) :
    Regular 6 s := by
  intro j hj i l h3 hl ho hbound
  simp only [vec, cyc, List.length_map, List.length_rotate, List.length_finRange] at hl hbound
  have hl3 : l = 3 := by omega
  subst l
  have hi : i < 4 := by omega
  let a : Fin 6 := ⟨(j+i)%6, by omega⟩
  have hw : DiskSource.subBlock (vec K 6 (cyc 6 j)) i 3 =
      [leg K 6 a, leg K 6 (a+1), leg K 6 (a+2)] := by
    dsimp only [a]
    interval_cases j <;> interval_cases i <;> rfl
  rw [hw]
  simpa only [CayleyTrees.total, List.sum_cons, List.sum_nil, add_zero, ← add_assoc,
    tripleNorm s hs] using hnz a

private theorem certifyChiralPoint (c : Fixture) (hr : c.r = 6)
    (hv : virtuality 6 (tableOfPairs 6 c.pairs) = 0)
    (hnz : ∀ a : Fin 6,
      let s := tableOfPairs 6 c.pairs
      s a (a+1) + s a (a+2) + s (a+1) (a+2) ≠ 0)
    (he :
      let s := tableOfPairs 6 c.pairs
      (1 / 12 : ℚ) * ∑ a : Fin 6,
        (s a (a+2) * (charge 6 s a + charge 6 s (a+1) + charge 6 s (a+2)) *
            charge 6 s (a+3) * charge 6 s (a+4) * charge 6 s (a+5) /
            (s a (a+1) + s a (a+2) + s (a+1) (a+2))
          - charge 6 s a * charge 6 s (a+1) * charge 6 s (a+2) * charge 6 s (a+3))
        = c.value) :
    c.r = 6 ∧ IsTable 6 (tableOfPairs 6 c.pairs) ∧ virtuality 6 (tableOfPairs 6 c.pairs) = 0 ∧
      Regular 6 (tableOfPairs 6 c.pairs) ∧ F 6 (tableOfPairs 6 c.pairs) = c.value := by
  have ht := tableOfPairs_isTable 6 c.pairs
  have hg := regularSeven_of_triples _ ht hnz
  exact ⟨hr, ht, hv, hg, (sevenCompact ℚ _ ht hg).trans he⟩

set_option maxHeartbeats 3000000 in
theorem diskPointsChiral : ∀ c ∈ diskPoints,
    c.r = 6 ∧ IsTable 6 (tableOfPairs 6 c.pairs) ∧ virtuality 6 (tableOfPairs 6 c.pairs) = 0 ∧
      Regular 6 (tableOfPairs 6 c.pairs) ∧ F 6 (tableOfPairs 6 c.pairs) = c.value := by
  intro c hc
  simp only [diskPoints, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    refine certifyChiralPoint _ rfl ?_ ?_ ?_
  all_goals
    first
    | decide
    | intro a
      fin_cases a <;> norm_num [tableOfPairs, pairEntry, pairIdx, Fin.reduceAdd, Fin.last]
    | norm_num [virtuality, tableOfPairs, pairEntry, pairIdx, charge, Fin.sum_univ_six, Fin.reduceAdd, Fin.last]

end
end PionProjection.HiddenZeros

