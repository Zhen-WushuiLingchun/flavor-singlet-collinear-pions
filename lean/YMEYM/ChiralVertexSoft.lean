import Mathlib.Tactic
import YMEYM.ChiralAction
import YMEYM.SourceCyclicTrees

/-!
# The soft-slot merge identity of the scalar-source vertex

For the actual all-valency source vertex `V_{φ,r}` of `ChiralAction` (`Vphi`, `Vlist`; paper
`eq:odd-gap-vertex`) we prove, directly from the odd-gap four-tuple sum,

`V_{φ,r}(a, 0, b, t₃, …, t_{r-1}) = − V_{φ,r-2}(a + b, t₃, …, t_{r-1})`   (`r` even, `r ≥ 4`),

and its cyclic form at any slot (`Vlist_merge_at`). The proof is a tuple bijection: a four-tuple
with all cyclic gaps odd never contains both slots `0` and `2` without containing slot `1`
(whose variable is `0`), so the surviving tuples through slot `0` or slot `2` are in bijection with
the tuples of the merged list through its slot `0`, with weights `a` and `b` adding up to `a + b`;
the tuples avoiding `{0,1,2}` shift by two. The odd-gap sum is therefore *equal* (no sign) and the
sign comes from the normalisation `(-1)^{r/2-2}`. The boundary `r = 4 → 2` is the empty odd-gap sum
of two slots (`oddGapSets_eq_empty`).
-/

namespace YMEYM.ChiralVertexSoft

open YMEYM.ChiralAction

variable {K : Type*}

/-! ### A. The merged variable list and the tuple maps -/

section Maps

variable [CommRing K] {m : ℕ}

/-- The merged list of variables: slot `0` carries `t₀ + t₂`, slot `i ≥ 1` carries `t_{i+2}`. -/
def merge (t : Fin (m + 2) → K) : Fin m → K := fun i =>
  if (i : ℕ) = 0 then t ⟨0, by omega⟩ + t ⟨2, by have := i.isLt; omega⟩ else t ⟨i + 2, by omega⟩

theorem merge_zero (t : Fin (m + 2) → K) (i : Fin m) (hi : (i : ℕ) = 0) :
    merge t i = t ⟨0, by omega⟩ + t ⟨2, by have := i.isLt; omega⟩ := by
  simp [merge, hi]

theorem merge_pos (t : Fin (m + 2) → K) (i : Fin m) (hi : (i : ℕ) ≠ 0) :
    merge t i = t ⟨i + 2, by omega⟩ := by
  simp [merge, hi]

/-- Shift a slot down by two (slots `0, 1, 2` all go to `0`). -/
def dn (hm : 0 < m) (i : Fin (m + 2)) : Fin m := ⟨i - 2, by have := i.isLt; omega⟩

/-- Shift a slot up by two. -/
def up (i : Fin m) : Fin (m + 2) := ⟨i + 2, by omega⟩

theorem val_dn (hm : 0 < m) (i : Fin (m + 2)) : ((dn hm i : Fin m) : ℕ) = i - 2 := rfl

theorem val_up (i : Fin m) : ((up i : Fin (m + 2)) : ℕ) = i + 2 := rfl

theorem dn_up (hm : 0 < m) (i : Fin m) : dn hm (up i) = i := by
  ext; simp [dn, up]

theorem up_dn (hm : 0 < m) (i : Fin (m + 2)) (hi : 2 ≤ (i : ℕ)) : up (dn hm i) = i := by
  ext; simp [dn, up]; omega

theorem merge_dn (hm : 0 < m) (t : Fin (m + 2) → K) (i : Fin (m + 2)) (hi : 3 ≤ (i : ℕ)) :
    merge t (dn hm i) = t i := by
  rw [merge_pos _ _ (by rw [val_dn]; omega)]
  congr 1
  ext
  simp only [val_dn]
  omega

/-- The tuple maps. -/
def dn4 (hm : 0 < m) (p : Tup (m + 2)) : Tup m :=
  (dn hm p.1, dn hm p.2.1, dn hm p.2.2.1, dn hm p.2.2.2)

def up4 (q : Tup m) : Tup (m + 2) := (up q.1, up q.2.1, up q.2.2.1, up q.2.2.2)

def upA (q : Tup m) : Tup (m + 2) := (⟨0, by omega⟩, up q.2.1, up q.2.2.1, up q.2.2.2)

def upC (hm : 0 < m) (q : Tup m) : Tup (m + 2) :=
  (⟨2, by omega⟩, up q.2.1, up q.2.2.1, up q.2.2.2)

end Maps

/-! ### B. The odd-gap sum under the merge -/

section Merge

variable [CommRing K]

theorem oddGapSets_eq_empty {n : ℕ} (hn : n < 4) : oddGapSets n = ∅ := by
  ext p
  simp only [mem_oddGapSets_iff, Finset.notMem_empty, iff_false]
  intro h
  have := p.2.2.2.isLt
  omega

theorem oddGapSum_eq_zero_of_lt {n : ℕ} (hn : n < 4) (t : Fin n → K) : oddGapSum n t = 0 := by
  rw [oddGapSum, oddGapSets_eq_empty hn, Finset.sum_empty]

/-- **The merge identity for the odd-gap sum** (no sign): for even `m` and `t₁ = 0`,
`∑_{𝒬_{m+2}} ∏ t = ∑_{𝒬_m} ∏ (merge t)`. -/
theorem oddGapSum_merge {m : ℕ} (hm : Even m) (t : Fin (m + 2) → K)
    (h1 : t ⟨1, by omega⟩ = 0) : oddGapSum (m + 2) t = oddGapSum m (merge t) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [oddGapSum_eq_zero_of_lt (by norm_num), oddGapSum_eq_zero_of_lt (by norm_num)]
  obtain ⟨m', hm'⟩ := hm
  rw [oddGapSum_eq, oddGapSum_eq]
  set S := oddGapSets (m + 2) with hS
  set S' := oddGapSets m with hS'
  -- the three surviving classes of tuples of the long list
  have hL : ∑ p ∈ S, quad t p =
      ∑ p ∈ S.filter (fun p => 3 ≤ (p.1 : ℕ)), quad t p +
      (∑ p ∈ ((S.filter (fun p => ¬ 3 ≤ (p.1 : ℕ))).filter (fun p => (p.1 : ℕ) = 2)), quad t p +
       ∑ p ∈ (((S.filter (fun p => ¬ 3 ≤ (p.1 : ℕ))).filter (fun p => ¬ (p.1 : ℕ) = 2)).filter
          (fun p => (p.1 : ℕ) = 0 ∧ 3 ≤ (p.2.1 : ℕ))), quad t p) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => 3 ≤ (p.1 : ℕ))]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬ 3 ≤ (p.1 : ℕ)))
      (fun p => (p.1 : ℕ) = 2)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      ((S.filter (fun p => ¬ 3 ≤ (p.1 : ℕ))).filter (fun p => ¬ (p.1 : ℕ) = 2))
      (fun p => (p.1 : ℕ) = 0 ∧ 3 ≤ (p.2.1 : ℕ))]
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨a, b, c, d⟩ := p
    simp only [Finset.mem_filter, hS, mem_oddGapSets_iff, Nat.odd_iff] at hp
    have hab : (a : ℕ) = 1 ∨ (b : ℕ) = 1 := by omega
    rcases hab with ha | hb
    · have : a = ⟨1, by omega⟩ := Fin.ext ha
      simp only [quad, this, h1, zero_mul]
    · have : b = ⟨1, by omega⟩ := Fin.ext hb
      simp only [quad, this, h1, zero_mul, mul_zero]
  -- the two classes of tuples of the merged list
  have hR : ∑ q ∈ S', quad (merge t) q =
      ∑ q ∈ S'.filter (fun q => 1 ≤ (q.1 : ℕ)), quad (merge t) q +
      (∑ q ∈ S'.filter (fun q => ¬ 1 ≤ (q.1 : ℕ)),
          t ⟨2, by omega⟩ * (merge t q.2.1 * merge t q.2.2.1 * merge t q.2.2.2) +
       ∑ q ∈ S'.filter (fun q => ¬ 1 ≤ (q.1 : ℕ)),
          t ⟨0, by omega⟩ * (merge t q.2.1 * merge t q.2.2.1 * merge t q.2.2.2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S' (fun q => 1 ≤ (q.1 : ℕ)), ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_filter] at hq
    rw [quad, merge_zero t q.1 (by omega)]
    ring
  rw [hL, hR]
  congr 1
  · -- class D: tuples avoiding the three slots, shifted by two
    refine Finset.sum_nbij' (dn4 hpos) up4 ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨a, b, c, d⟩ := p
      simp only [Finset.mem_filter, hS, hS', mem_oddGapSets_iff, Nat.odd_iff, dn4, val_dn] at hp ⊢
      omega
    · intro q hq
      obtain ⟨a, b, c, d⟩ := q
      simp only [Finset.mem_filter, hS, hS', mem_oddGapSets_iff, Nat.odd_iff, up4, val_up] at hq ⊢
      omega
    · intro p hp
      obtain ⟨a, b, c, d⟩ := p
      simp only [Finset.mem_filter, hS, mem_oddGapSets_iff] at hp
      simp only [dn4, up4, Prod.mk.injEq]
      exact ⟨up_dn hpos a (by omega), up_dn hpos b (by omega), up_dn hpos c (by omega),
        up_dn hpos d (by omega)⟩
    · intro q _
      obtain ⟨a, b, c, d⟩ := q
      simp only [dn4, up4, dn_up]
    · intro p hp
      obtain ⟨a, b, c, d⟩ := p
      simp only [Finset.mem_filter, hS, mem_oddGapSets_iff] at hp
      simp only [quad, dn4, merge_dn hpos t a (by omega), merge_dn hpos t b (by omega),
        merge_dn hpos t c (by omega), merge_dn hpos t d (by omega)]
  congr 1
  · -- class C: tuples through slot `2`
    refine Finset.sum_nbij' (dn4 hpos) (upC hpos) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨a, b, c, d⟩ := p
      simp only [Finset.mem_filter, hS, hS', mem_oddGapSets_iff, Nat.odd_iff, dn4, val_dn] at hp ⊢
      omega
    · intro q hq
      obtain ⟨a, b, c, d⟩ := q
      simp only [Finset.mem_filter, hS, hS', mem_oddGapSets_iff, Nat.odd_iff, upC, val_up,
        and_true] at hq ⊢
      omega
    · intro p hp
      obtain ⟨a, b, c, d⟩ := p
      simp only [Finset.mem_filter, hS, mem_oddGapSets_iff] at hp
      simp only [dn4, upC, Prod.mk.injEq]
      refine ⟨Fin.ext (by simp; omega), up_dn hpos b (by omega), up_dn hpos c (by omega),
        up_dn hpos d (by omega)⟩
    · intro q hq
      obtain ⟨a, b, c, d⟩ := q
      simp only [Finset.mem_filter, hS', mem_oddGapSets_iff] at hq
      simp only [dn4, upC, dn_up, Prod.mk.injEq, and_true]
      refine Fin.ext ?_
      simp only [val_dn]
      omega
    · intro p hp
      obtain ⟨a, b, c, d⟩ := p
      simp only [Finset.mem_filter, hS, mem_oddGapSets_iff] at hp
      have ha : a = ⟨2, by omega⟩ := Fin.ext (by simp only; omega)
      simp only [quad, dn4, merge_dn hpos t b (by omega), merge_dn hpos t c (by omega),
        merge_dn hpos t d (by omega), ha]
      ring
  · -- class A: tuples through slot `0` (second slot `≥ 3`)
    refine Finset.sum_nbij' (dn4 hpos) upA ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨a, b, c, d⟩ := p
      simp only [Finset.mem_filter, hS, hS', mem_oddGapSets_iff, Nat.odd_iff, dn4, val_dn] at hp ⊢
      omega
    · intro q hq
      obtain ⟨a, b, c, d⟩ := q
      simp only [Finset.mem_filter, hS, hS', mem_oddGapSets_iff, Nat.odd_iff, upA, val_up,
        true_and] at hq ⊢
      omega
    · intro p hp
      obtain ⟨a, b, c, d⟩ := p
      simp only [Finset.mem_filter, hS, mem_oddGapSets_iff] at hp
      simp only [dn4, upA, Prod.mk.injEq]
      refine ⟨Fin.ext (by simp; omega), up_dn hpos b (by omega), up_dn hpos c (by omega),
        up_dn hpos d (by omega)⟩
    · intro q hq
      obtain ⟨a, b, c, d⟩ := q
      simp only [Finset.mem_filter, hS', mem_oddGapSets_iff] at hq
      simp only [dn4, upA, dn_up, Prod.mk.injEq, and_true]
      refine Fin.ext ?_
      simp only [val_dn]
      omega
    · intro p hp
      obtain ⟨a, b, c, d⟩ := p
      simp only [Finset.mem_filter, hS, mem_oddGapSets_iff] at hp
      have ha : a = ⟨0, by omega⟩ := Fin.ext (by simp only; omega)
      simp only [quad, dn4, merge_dn hpos t b (by omega), merge_dn hpos t c (by omega),
        merge_dn hpos t d (by omega), ha]
      ring

end Merge

/-! ### C. The vertex identity -/

section Vertex

variable [Field K]

/-- **Merge identity for `V_{φ}`** in slot form: for even `m` and `t₁ = 0`,
`V_{φ,m+2}(t) = − V_{φ,m}(merge t)`. -/
theorem Vphi_merge {m : ℕ} (hm : Even m) (t : Fin (m + 2) → K) (h1 : t ⟨1, by omega⟩ = 0) :
    Vphi (m + 2) t = -Vphi m (merge t) := by
  unfold Vphi
  rw [oddGapSum_merge hm t h1]
  rcases lt_or_ge m 4 with hlt | hge
  · rw [oddGapSum_eq_zero_of_lt hlt]; ring
  · obtain ⟨k, hk⟩ : ∃ k, m / 2 - 2 = k := ⟨_, rfl⟩
    have hk' : (m + 2) / 2 - 2 = k + 1 := by omega
    rw [hk, hk', pow_succ]
    ring

theorem Vlist_two (x y : K) : Vlist [x, y] = 0 := by
  unfold Vlist Vphi
  rw [oddGapSum_eq_zero_of_lt (by simp)]
  ring

/-- **The soft-slot merge identity** (`FIRST CHECKPOINT`): for `ts` of odd length (so that
`a :: 0 :: b :: ts` has even length `r ≥ 4`),
`V_{φ,r}(a, 0, b, ts) = − V_{φ,r-2}(a + b, ts)`. -/
theorem Vlist_merge (a b : K) (ts : List K) (hodd : ts.length % 2 = 1) :
    Vlist (a :: 0 :: b :: ts) = -Vlist ((a + b) :: ts) := by
  unfold Vlist
  have e1 : ts.length + 1 + 2 = (a :: 0 :: b :: ts).length := by simp
  have e2 : ts.length + 1 = ((a + b) :: ts).length := by simp
  rw [Vphi_cast e1, Vphi_cast e2]
  have hm : Even (ts.length + 1) := ⟨(ts.length + 1) / 2, by omega⟩
  rw [Vphi_merge hm _ (by simp)]
  congr 2
  funext i
  obtain ⟨k, hk⟩ := i
  rcases k with _ | k
  · rw [merge_zero _ _ rfl]
    simp
  · rw [merge_pos _ _ (Nat.succ_ne_zero k)]
    simp

/-- The merge identity at an arbitrary slot, by cyclic invariance (`Vlist_rotate`): for a list of
even length `≥ 4`, `V_φ(ts₁, a, 0, b, ts₂) = − V_φ(ts₁, a + b, ts₂)`. -/
theorem Vlist_merge_at (ts₁ ts₂ : List K) (a b : K)
    (hev : (ts₁ ++ a :: 0 :: b :: ts₂).length % 2 = 0) :
    Vlist (ts₁ ++ a :: 0 :: b :: ts₂) = -Vlist (ts₁ ++ (a + b) :: ts₂) := by
  rw [← SourceCyclicTrees.Vlist_rotate (ts₁ ++ a :: 0 :: b :: ts₂) ts₁.length,
    ← SourceCyclicTrees.Vlist_rotate (ts₁ ++ (a + b) :: ts₂) ts₁.length,
    List.rotate_append_length_eq, List.rotate_append_length_eq, List.cons_append, List.cons_append,
    List.cons_append, List.cons_append, Vlist_merge]
  simp only [List.length_append, List.length_cons] at hev ⊢
  omega

end Vertex

end YMEYM.ChiralVertexSoft
