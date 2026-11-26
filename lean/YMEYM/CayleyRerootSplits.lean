import YMEYM.CayleyTrees

/-!
# Grouping the odd Cayley partitions by their first or last block

For the cyclic rerooting of the actual `CayleyTrees.numer` we need the odd partitions of a word
`a :: w` grouped by the first block `a :: w.take k` (`k` even), and those of `w ++ [c]` grouped by
the last block `w.drop k ++ [c]`. The remaining blocks form a partition of the complementary
segment into an even number (`≥ 2`) of odd blocks (`evenParts`). Both groupings are proved as
exact list permutations (`nodup` on both sides + membership), so the sums over `oddSplits` are
literally re-indexed (`sum_oddSplits_cons`, `sum_oddSplits_concat`), with every partition counted
exactly once.

We also record the `alt`/`oddSum` facts behind the vertex complement identity
`vertex ([v] :: r) = vertex (r ++ [y])` (even `r`, `v + Σ r + Σ y = 0`) used in the reroot.
-/

set_option autoImplicit false

namespace YMEYM.CayleyReroot

open YMEYM.CayleyTrees

section Splits

variable {α : Type*}

/-- Partitions into an even number (`≥ 2`) of nonempty odd-length consecutive blocks. -/
def evenParts (w : List α) : List (List (List α)) :=
  (splits w).filter fun r => r.length % 2 = 0 && 2 ≤ r.length && r.all fun b => b.length % 2 = 1

theorem mem_evenParts_iff {w : List α} {r : List (List α)} :
    r ∈ evenParts w ↔
      r.flatten = w ∧ (∀ b ∈ r, b ≠ []) ∧ r.length % 2 = 0 ∧ 2 ≤ r.length ∧
        ∀ b ∈ r, b.length % 2 = 1 := by
  simp only [evenParts, List.mem_filter, mem_splits_iff, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  tauto

theorem nodup_evenParts (w : List α) : (evenParts w).Nodup :=
  (nodup_splits w).filter _

theorem evenParts_nil : evenParts ([] : List α) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro r hr
  obtain ⟨hf, hne, -, h2, -⟩ := mem_evenParts_iff.mp hr
  cases r with
  | nil => simp at h2
  | cons b bs =>
    simp only [List.flatten_cons, List.append_eq_nil_iff] at hf
    exact hne b (List.mem_cons_self ..) hf.1

/-- The even positions `0, 2, …, |w|` of a word. -/
def evenRange (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter fun k => k % 2 = 0

theorem mem_evenRange {n k : ℕ} : k ∈ evenRange n ↔ k ≤ n ∧ k % 2 = 0 := by
  simp only [evenRange, Finset.mem_filter, Finset.mem_range]
  omega

/-! ### Grouping by the first block -/

/-- All odd partitions of `a :: w`, listed by the length `k` of the first block's tail. -/
def headList (a : α) (w : List α) : List (List (List α)) :=
  ((List.range (w.length + 1)).filter fun k => k % 2 = 0).flatMap fun k =>
    (evenParts (w.drop k)).map fun r => (a :: w.take k) :: r

theorem mem_headList_iff {a : α} {w : List α} {p : List (List α)} :
    p ∈ headList a w ↔
      ∃ k, k ≤ w.length ∧ k % 2 = 0 ∧ ∃ r ∈ evenParts (w.drop k), p = (a :: w.take k) :: r := by
  simp only [headList, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨hk, hk2⟩, r, hr, rfl⟩
    exact ⟨k, by omega, hk2, r, hr, rfl⟩
  · rintro ⟨k, hk, hk2, r, hr, rfl⟩
    exact ⟨k, ⟨by omega, hk2⟩, r, hr, rfl⟩

theorem nodup_headList (a : α) (w : List α) : (headList a w).Nodup := by
  rw [headList, List.nodup_flatMap]
  refine ⟨fun k _ => (nodup_evenParts _).map (List.cons_injective), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range.filter _)
  intro k k' hk hk' hne
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk hk'
  intro p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨r, -, rfl⟩ := hp
  obtain ⟨r', -, h⟩ := hp'
  simp only [List.cons.injEq] at h
  apply hne
  have := congrArg List.length h.1.2
  simp only [List.length_take] at this
  omega

/-- **Exact grouping of the odd partitions of `a :: w` by the first block.** -/
theorem mem_oddSplits_cons_iff {a : α} {w : List α} {p : List (List α)} :
    p ∈ oddSplits (a :: w) ↔ p ∈ headList a w := by
  rw [mem_oddSplits_iff, mem_headList_iff]
  constructor
  · rintro ⟨hf, hne, hodd, h3, hb⟩
    cases p with
    | nil => simp at h3
    | cons b r =>
      cases b with
      | nil => exact absurd rfl (hne [] (List.mem_cons_self ..))
      | cons a' b' =>
        simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hf
        obtain ⟨rfl, hw⟩ := hf
        subst hw
        refine ⟨b'.length, by simp, ?_, r, ?_, ?_⟩
        · have := hb (a' :: b') (List.mem_cons_self ..)
          simp only [List.length_cons] at this
          omega
        · rw [mem_evenParts_iff, List.drop_left]
          refine ⟨rfl, fun c hc => hne c (List.mem_cons_of_mem _ hc), ?_, ?_,
            fun c hc => hb c (List.mem_cons_of_mem _ hc)⟩
          · simp only [List.length_cons] at hodd; omega
          · simp only [List.length_cons] at h3; omega
        · rw [List.take_left]
  · rintro ⟨k, hk, hk2, r, hr, rfl⟩
    rw [mem_evenParts_iff] at hr
    obtain ⟨hf, hne, heven, h2, hb⟩ := hr
    refine ⟨by simp [hf], ?_, ?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp
      · exact hne c hc
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp only [List.length_cons, List.length_take, min_eq_left hk]; omega
      · exact hb c hc

theorem oddSplits_cons_perm (a : α) (w : List α) : List.Perm (oddSplits (a :: w)) (headList a w) :=
  (List.perm_ext_iff_of_nodup (nodup_oddSplits _) (nodup_headList a w)).mpr
    fun _ => mem_oddSplits_cons_iff

theorem toFinset_evenRangeList (n : ℕ) :
    ((List.range (n + 1)).filter fun k => k % 2 = 0).toFinset = evenRange n := by
  ext k
  simp [evenRange]

/-- **Sum over the odd partitions of `a :: w`, grouped by the first block.** -/
theorem sum_oddSplits_cons {K : Type*} [AddCommMonoid K] (a : α) (w : List α)
    (f : List (List α) → K) :
    ((oddSplits (a :: w)).map f).sum =
      ∑ k ∈ evenRange w.length,
        ((evenParts (w.drop k)).map fun r => f ((a :: w.take k) :: r)).sum := by
  rw [((oddSplits_cons_perm a w).map f).sum_eq, headList, List.map_flatMap,
    ← toFinset_evenRangeList, List.sum_toFinset _ (List.nodup_range.filter _)]
  simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def]

/-! ### Grouping by the last block -/

/-- All odd partitions of `w ++ [c]` (`|w|` even), listed by the length `k` of the prefix covered
by the non-final blocks. -/
def tailList (w : List α) (c : α) : List (List (List α)) :=
  ((List.range (w.length + 1)).filter fun k => k % 2 = 0).flatMap fun k =>
    (evenParts (w.take k)).map fun r => r ++ [w.drop k ++ [c]]

theorem mem_tailList_iff {w : List α} {c : α} {p : List (List α)} :
    p ∈ tailList w c ↔
      ∃ k, k ≤ w.length ∧ k % 2 = 0 ∧ ∃ r ∈ evenParts (w.take k), p = r ++ [w.drop k ++ [c]] := by
  simp only [tailList, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨hk, hk2⟩, r, hr, rfl⟩
    exact ⟨k, by omega, hk2, r, hr, rfl⟩
  · rintro ⟨k, hk, hk2, r, hr, rfl⟩
    exact ⟨k, ⟨by omega, hk2⟩, r, hr, rfl⟩

theorem nodup_tailList (w : List α) (c : α) : (tailList w c).Nodup := by
  rw [tailList, List.nodup_flatMap]
  refine ⟨fun k _ => (nodup_evenParts _).map (fun r r' h => List.append_cancel_right h), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range.filter _)
  intro k k' hk hk' hne
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk hk'
  intro p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨r, -, rfl⟩ := hp
  obtain ⟨r', -, h⟩ := hp'
  have h2 := (List.append_inj' h.symm (by simp)).2
  simp only [List.cons.injEq, and_true] at h2
  apply hne
  have := congrArg List.length h2
  simp only [List.length_append, List.length_drop, List.length_singleton] at this
  omega

/-- **Exact grouping of the odd partitions of `w ++ [c]` by the last block** (`|w|` even). -/
theorem mem_oddSplits_concat_iff {w : List α} {c : α} (hw : w.length % 2 = 0)
    {p : List (List α)} :
    p ∈ oddSplits (w ++ [c]) ↔ p ∈ tailList w c := by
  rw [mem_oddSplits_iff, mem_tailList_iff]
  constructor
  · rintro ⟨hf, hne, hodd, h3, hb⟩
    rcases List.eq_nil_or_concat p with rfl | ⟨r, b, rfl⟩
    · simp at h3
    rw [List.concat_eq_append] at hf hne hodd h3 hb ⊢
    rcases List.eq_nil_or_concat b with rfl | ⟨b', c', rfl⟩
    · exact absurd rfl (hne [] (by simp))
    rw [List.concat_eq_append] at hf hne hb ⊢
    rw [List.flatten_append, List.flatten_singleton, ← List.append_assoc] at hf
    obtain ⟨hw', hc⟩ := List.append_inj' hf (by simp)
    simp only [List.cons.injEq, and_true] at hc
    subst hc
    subst hw'
    have hbodd := hb (b' ++ [c']) (by simp)
    simp only [List.length_append, List.length_singleton] at hbodd
    refine ⟨r.flatten.length, by simp, ?_, r, ?_, ?_⟩
    · simp only [List.length_append] at hw; omega
    · rw [mem_evenParts_iff, List.take_left]
      refine ⟨rfl, fun d hd => hne d (by simp [hd]), ?_, ?_, fun d hd => hb d (by simp [hd])⟩
      · simp only [List.length_append, List.length_singleton] at hodd; omega
      · simp only [List.length_append, List.length_singleton] at h3; omega
    · rw [List.drop_left]
  · rintro ⟨k, hk, hk2, r, hr, rfl⟩
    rw [mem_evenParts_iff] at hr
    obtain ⟨hf, hne, heven, h2, hb⟩ := hr
    refine ⟨by simp [hf, ← List.append_assoc], ?_, ?_, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact hne d hd
      · simp
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only [List.length_append, List.length_singleton]; omega
    · intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact hb d hd
      · simp only [List.length_append, List.length_drop, List.length_singleton]; omega

theorem oddSplits_concat_perm (w : List α) (c : α) (hw : w.length % 2 = 0) :
    List.Perm (oddSplits (w ++ [c])) (tailList w c) :=
  (List.perm_ext_iff_of_nodup (nodup_oddSplits _) (nodup_tailList w c)).mpr
    fun _ => mem_oddSplits_concat_iff hw

/-- **Sum over the odd partitions of `w ++ [c]`, grouped by the last block** (`|w|` even). -/
theorem sum_oddSplits_concat {K : Type*} [AddCommMonoid K] (w : List α) (c : α)
    (hw : w.length % 2 = 0) (f : List (List α) → K) :
    ((oddSplits (w ++ [c])).map f).sum =
      ∑ k ∈ evenRange w.length,
        ((evenParts (w.take k)).map fun r => f (r ++ [w.drop k ++ [c]])).sum := by
  rw [((oddSplits_concat_perm w c hw).map f).sum_eq, tailList, List.map_flatMap,
    ← toFinset_evenRangeList, List.sum_toFinset _ (List.nodup_range.filter _)]
  simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def]

end Splits

/-! ### `alt`, `oddSum` and the vertex complement identity -/

section Alt

variable {α : Type*}

theorem alt_cons (x : α) (r : List α) : alt (x :: r) = x :: alt (r.drop 1) := by
  cases r with
  | nil => rfl
  | cons y rest => rfl

theorem alt_append_singleton_of_even (y : α) :
    ∀ r : List α, r.length % 2 = 0 → alt (r ++ [y]) = alt r ++ [y]
  | [], _ => rfl
  | [_], h => by simp at h
  | x :: x' :: rest, h => by
    simp only [List.cons_append, alt, List.length_cons] at h ⊢
    rw [alt_append_singleton_of_even y rest (by omega)]

end Alt

section Vertex

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

theorem oddSum_cons (x : List V) (r : List (List V)) :
    oddSum (x :: r) = x.sum + oddSum (r.drop 1) := by
  simp [oddSum, alt_cons]

/-- The odd-position and even-position blocks together exhaust the partition. -/
theorem oddSum_add_oddSum_drop : ∀ r : List (List V), oddSum r + oddSum (r.drop 1) = r.flatten.sum
  | [] => by simp [oddSum, alt]
  | [x] => by simp [oddSum, alt]
  | x :: y :: rest => by
    have ih := oddSum_add_oddSum_drop rest
    simp only [oddSum] at ih ⊢
    simp only [List.drop_succ_cons, List.drop_zero, alt_cons, List.flatten_cons, List.sum_append]
    rw [← ih]; abel

theorem oddSum_append_singleton_of_even (y : List V) (r : List (List V)) (hr : r.length % 2 = 0) :
    oddSum (r ++ [y]) = oddSum r + y.sum := by
  simp [oddSum, alt_append_singleton_of_even y r hr]

/-- The vertex only sees the total momentum of the first block. -/
theorem vertex_cons_eq {x y : List V} (h : x.sum = y.sum) (r : List (List V)) :
    vertex B (x :: r) = vertex B (y :: r) := by
  simp only [vertex, List.length_cons, oddSum_cons, h]

/-- **Vertex complement identity**: with an even number of side blocks `r` and total conservation
`v + Σ r + Σ y = 0`, the vertex read from the `v`-side equals the vertex read from the `y`-side. -/
theorem vertex_complement (v : V) (y : List V) (r : List (List V)) (hr : r.length % 2 = 0)
    (hcons : v + r.flatten.sum + y.sum = 0) :
    vertex B ([v] :: r) = vertex B (r ++ [y]) := by
  have h1 := oddSum_add_oddSum_drop (V := V) r
  have h2 : r.flatten.sum + y.sum = -v := by
    rw [add_assoc] at hcons
    exact eq_neg_of_add_eq_zero_right hcons
  have hs : oddSum (r ++ [y]) = -oddSum ([v] :: r) := by
    rw [oddSum_append_singleton_of_even y r hr, oddSum_cons, List.sum_singleton]
    calc oddSum r + y.sum = (oddSum r + oddSum (r.drop 1)) + y.sum - oddSum (r.drop 1) := by abel
      _ = -(v + oddSum (r.drop 1)) := by rw [h1, h2]; abel
  rw [vertex, vertex, hs]
  simp

end Vertex

end YMEYM.CayleyReroot
