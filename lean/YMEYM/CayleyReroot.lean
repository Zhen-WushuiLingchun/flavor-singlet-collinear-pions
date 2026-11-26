import YMEYM.CayleyRerootSplits

/-!
# Cyclic rerooting of the actual Cayley amputated numerator

**Main theorem** (`numer_reroot`): for any field `K`, `K`-module `V`, bilinear `B`, `a : V` and a
word `w` of even length,
`CayleyTrees.numer B (a :: w) = CayleyTrees.numer B (w ++ [-(a + w.sum)])`,
i.e. the two amputated roots (`-(a + Σw)` resp. `a`) of the same conserved external word
`[a] ++ w ++ [-(a + Σw)]` give the same numerator. Corollary (`numer_reroot_zero`): if
`a + w.sum = 0` then `numer B (a :: w) = numer B (w ++ [0])`.

No symmetry of `B`, no on-shell condition, no characteristic assumption and no nonvanishing of
any denominator is needed: the identity is an exact rearrangement of the finite recursion
(`numer_eq`/`curr_eq`), valid with Lean's total division.

**Route (no tree type).** Let `side B v g = Σ_{r ∈ evenParts g} vertex B ([v] :: r) ∏_{b ∈ r} curr B b`
be the weight of the vertex adjacent to a leaf `v` with side blocks `r`.
* (T) `numer_cons_top`: grouping `numer B (a :: w)` by the root's first block gives
  `Σ_k curr B (a :: w.take k) · side B (a + Σ w.take k) (w.drop k)`.
* (B) `numer_cons_bottom`: grouping instead by the vertex adjacent to the leaf `a` gives
  `Σ_k side B a (w.take k) · (k = |w| ? 1 : −numer B ((a + Σ w.take k) :: w.drop k) / prop B (a :: w.take k))`.
  This is the "collapse the vertex at `a`" bijection, proved by strong induction from (T) with a
  double-sum exchange (`Finset.sum_comm'`).
* (M) `numer_reroot`: grouping `numer B (w ++ [c])` by the root's last block and using the vertex
  complement identity `vertex ([a] :: r) = vertex (r ++ [w.drop k ++ [c]])`, the equality of
  complementary propagators, and the induction hypothesis on the shorter word `w.drop k`,
  reproduces (B) term by term.
-/

set_option autoImplicit false

namespace YMEYM.CayleyReroot

open YMEYM.CayleyTrees

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- Weight of the vertex adjacent to a leaf of momentum `v` whose side blocks partition `g`. -/
def side (v : V) (g : List V) : K :=
  ((evenParts g).map fun r => vertex B ([v] :: r) * (r.map (curr B)).prod).sum

theorem side_nil (v : V) : side B v [] = 0 := by
  simp [side, evenParts_nil]

/-! ### (T) Top-down grouping by the root's first block -/

theorem numer_cons_top (a : V) (w : List V) :
    numer B (a :: w) = ∑ k ∈ evenRange w.length,
      curr B (a :: w.take k) * side B (a + (w.take k).sum) (w.drop k) := by
  rw [numer_eq, sum_oddSplits_cons]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [side, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [vertex_cons_eq B (x := a :: w.take k) (y := [a + (w.take k).sum]) (by simp), List.map_cons,
    List.prod_cons]
  ring

theorem curr_cons_take (a : V) (w : List V) {k : ℕ} (hk : k ≤ w.length) :
    curr B (a :: w.take k) =
      if k = 0 then 1 else -numer B (a :: w.take k) / prop B (a :: w.take k) := by
  rw [curr_eq]
  have : (a :: w.take k).length = k + 1 := by simp [List.length_take, min_eq_left hk]
  rw [this]
  by_cases h0 : k = 0 <;> simp [h0]

/-! ### The coefficients of the double sum -/

/-- `P_k = prop (a :: w.take k)`. -/
def Pk (a : V) (w : List V) (k : ℕ) : K := prop B (a :: w.take k)
/-- `R_k = side (a + Σ w.take k) (w.drop k)` (the part above the cut at `k`). -/
def Rk (a : V) (w : List V) (k : ℕ) : K := side B (a + (w.take k).sum) (w.drop k)
/-- `M_k = side a (w.take k)` (the vertex adjacent to `a`). -/
def Mk (a : V) (w : List V) (k : ℕ) : K := side B a (w.take k)
/-- `Q_{k,k'} = numer ((a + Σ w.take k) :: (w.take k').drop k)` (the chain between the cuts). -/
def Qk (a : V) (w : List V) (k k' : ℕ) : K := numer B ((a + (w.take k).sum) :: (w.take k').drop k)
/-- The common summand of the two groupings. -/
def Fk (a : V) (w : List V) (k k' : ℕ) : K :=
  Mk B a w k * Rk B a w k' *
    (if k = k' then -1 / Pk B a w k else Qk B a w k k' / (Pk B a w k * Pk B a w k'))

theorem Mk_zero (a : V) (w : List V) : Mk B a w 0 = 0 := by
  simp [Mk, side_nil]

theorem Rk_length (a : V) (w : List V) : Rk B a w w.length = 0 := by
  simp [Rk, side_nil]

theorem Fk_zero_left (a : V) (w : List V) (k' : ℕ) : Fk B a w 0 k' = 0 := by
  simp [Fk, Mk_zero]

theorem Fk_length_right (a : V) (w : List V) (k : ℕ) : Fk B a w k w.length = 0 := by
  simp [Fk, Rk_length]

theorem sum_take_add_sum_drop_take (a : V) (w : List V) {k k' : ℕ} (hk : k ≤ k') :
    a + (w.take k).sum + ((w.take k').drop k).sum = a + (w.take k').sum := by
  rw [add_assoc, ← List.sum_append]
  congr 2
  have h : w.take k = (w.take k').take k := by rw [List.take_take, min_eq_left hk]
  rw [h, List.take_append_drop]

theorem sum_take_add_sum_drop (w : List V) (k : ℕ) : (w.take k).sum + (w.drop k).sum = w.sum := by
  rw [← List.sum_append, List.take_append_drop]

theorem Pk_eq (a : V) (w : List V) {k k' : ℕ} (hk : k ≤ k') :
    prop B ((a + (w.take k).sum) :: (w.take k').drop k) = Pk B a w k' := by
  simp only [Pk, prop, total, List.sum_cons]
  rw [sum_take_add_sum_drop_take a w hk]

/-- Sum re-indexing: shifting `evenRange (n - k)` by an even `k ≤ n`. -/
theorem sum_evenRange_shift (n k : ℕ) (hk : k ≤ n) (hk2 : k % 2 = 0) (g : ℕ → K) :
    ∑ j ∈ evenRange (n - k), g (k + j) = ∑ k' ∈ (evenRange n).filter (fun k' => k ≤ k'), g k' := by
  apply Finset.sum_nbij' (fun j => k + j) (fun k' => k' - k)
  · intro j hj; simp only [mem_evenRange, Finset.mem_filter] at hj ⊢; omega
  · intro k' hk'; simp only [mem_evenRange, Finset.mem_filter] at hk' ⊢; omega
  · intro j hj; simp only [mem_evenRange] at hj; omega
  · intro k' hk'; simp only [Finset.mem_filter, mem_evenRange] at hk'; omega
  · intro j _; rfl

theorem evenRange_filter_le (n k' : ℕ) (hk' : k' ≤ n) :
    (evenRange n).filter (fun k => k ≤ k') = evenRange k' := by
  ext k
  simp only [Finset.mem_filter, mem_evenRange]
  omega

theorem evenRange_zero : evenRange 0 = {0} := by
  ext k
  simp only [mem_evenRange, Finset.mem_singleton]
  omega

/-! ### (B) Bottom-up grouping by the vertex adjacent to `a` -/

/-- The bottom-up statement, as a predicate on `(a, w)`. -/
def Bottom (a : V) (w : List V) : Prop :=
  numer B (a :: w) = ∑ k ∈ evenRange w.length, Mk B a w k *
    (if k = w.length then 1 else
      -numer B ((a + (w.take k).sum) :: w.drop k) / Pk B a w k)

/-- (L1) One top-down term, expanded by the induction hypothesis on the first block. -/
theorem top_term_eq (a : V) (w : List V)
    (ih : ∀ m < w.length, ∀ (a' : V) (w' : List V), w'.length = m → w'.length % 2 = 0 →
      Bottom B a' w')
    {k' : ℕ} (hk' : k' ∈ evenRange w.length) :
    curr B (a :: w.take k') * Rk B a w k' =
      (if k' = 0 then side B a w else 0) +
        ∑ k ∈ (evenRange w.length).filter (fun k => k ≤ k'), Fk B a w k k' := by
  rw [mem_evenRange] at hk'
  by_cases h0 : k' = 0
  · subst h0
    rw [evenRange_filter_le _ _ (Nat.zero_le _), evenRange_zero, Finset.sum_singleton, Fk_zero_left,
      add_zero, if_pos rfl]
    simp [Rk, curr_singleton]
  by_cases hlen : k' = w.length
  · subst hlen
    rw [Rk_length, mul_zero, if_neg h0, zero_add]
    symm
    exact Finset.sum_eq_zero fun k _ => Fk_length_right B a w k
  rw [if_neg h0, zero_add, curr_cons_take B a w hk'.1, if_neg h0,
    evenRange_filter_le _ _ hk'.1]
  have hB := ih k' (lt_of_le_of_ne hk'.1 hlen) a (w.take k')
    (by simp [List.length_take, min_eq_left hk'.1])
    (by simp [List.length_take, min_eq_left hk'.1, hk'.2])
  rw [Bottom, List.length_take, min_eq_left hk'.1] at hB
  rw [hB, neg_div, neg_mul, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_evenRange] at hk
  have htt : (w.take k').take k = w.take k := by rw [List.take_take, min_eq_left hk.1]
  simp only [Fk, Mk, Pk, Qk, Rk]
  rw [htt]
  by_cases hkk : k = k'
  · subst hkk
    simp only [if_true]
    ring
  · simp only [hkk, if_false]
    ring

/-- (L2) One bottom-up term, expanded by the top-down grouping of the chain above the cut. -/
theorem bottom_term_eq (a : V) (w : List V) {k : ℕ} (hk : k ∈ evenRange w.length) :
    Mk B a w k * (if k = w.length then 1 else
        -numer B ((a + (w.take k).sum) :: w.drop k) / Pk B a w k) =
      (if k = w.length then side B a w else 0) +
        ∑ k' ∈ (evenRange w.length).filter (fun k' => k ≤ k'), Fk B a w k k' := by
  rw [mem_evenRange] at hk
  by_cases hlen : k = w.length
  · subst hlen
    simp only [if_true, mul_one, Mk, List.take_length]
    have hf : (evenRange w.length).filter (fun k' => w.length ≤ k') = {w.length} := by
      ext k; simp only [Finset.mem_filter, mem_evenRange, Finset.mem_singleton]; omega
    rw [hf, Finset.sum_singleton, Fk_length_right, add_zero]
  rw [if_neg hlen, if_neg hlen, zero_add, numer_cons_top B (a + (w.take k).sum) (w.drop k),
    List.length_drop, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.mul_sum]
  symm
  apply Finset.sum_nbij' (fun k' => k' - k) (fun j => k + j)
  · intro k' hk'; simp only [Finset.mem_filter, mem_evenRange] at hk' ⊢; omega
  · intro j hj; simp only [Finset.mem_filter, mem_evenRange] at hj ⊢; omega
  · intro k' hk'; simp only [Finset.mem_filter, mem_evenRange] at hk'; omega
  · intro j hj; simp only [mem_evenRange] at hj; omega
  intro k' hk'
  simp only [Finset.mem_filter, mem_evenRange] at hk'
  have h1 : (w.drop k).take (k' - k) = (w.take k').drop k := (List.drop_take).symm
  have h2 : (w.drop k).drop (k' - k) = w.drop k' := by
    rw [List.drop_drop]; congr 1; omega
  rw [h1, h2, sum_take_add_sum_drop_take a w hk'.2]
  have hcur : curr B ((a + (w.take k).sum) :: (w.take k').drop k) =
      if k' = k then 1 else -Qk B a w k k' / Pk B a w k' := by
    rw [curr_eq]
    have : ((a + (w.take k).sum) :: (w.take k').drop k).length = k' - k + 1 := by
      simp [List.length_drop, List.length_take, min_eq_left hk'.1.1]
    rw [this, Pk_eq B a w hk'.2]
    by_cases hkk : k' = k
    · subst hkk; simp
    · have : k' - k + 1 ≠ 1 := by omega
      simp only [this, if_false, hkk, Qk]
  rw [hcur]
  simp only [Fk, Mk, Rk]
  by_cases hkk : k = k'
  · subst hkk; simp only [if_true]; ring
  · have hkk' : k' ≠ k := fun h => hkk h.symm
    simp only [hkk, hkk', if_false]
    ring

/-- **(B) Bottom-up grouping.** `numer B (a :: w)` is the sum over the even cut positions `k` of
the weight of the vertex adjacent to `a` (side blocks partitioning `w.take k`) times the current of
the rest, in which the block `a :: w.take k` is collapsed to the single momentum `a + Σ w.take k`. -/
theorem numer_cons_bottom (a : V) (w : List V) (hw : w.length % 2 = 0) : Bottom B a w := by
  suffices h : ∀ n, ∀ (a : V) (w : List V), w.length = n → w.length % 2 = 0 → Bottom B a w from
    h _ a w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a w hn hw
    subst hn
    rw [Bottom, numer_cons_top]
    calc ∑ k' ∈ evenRange w.length, curr B (a :: w.take k') * side B (a + (w.take k').sum) (w.drop k')
        = ∑ k' ∈ evenRange w.length, ((if k' = 0 then side B a w else 0) +
            ∑ k ∈ (evenRange w.length).filter (fun k => k ≤ k'), Fk B a w k k') :=
          Finset.sum_congr rfl fun k' hk' => top_term_eq B a w ih hk'
      _ = side B a w + ∑ k' ∈ evenRange w.length,
            ∑ k ∈ (evenRange w.length).filter (fun k => k ≤ k'), Fk B a w k k' := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [mem_evenRange]
      _ = side B a w + ∑ k ∈ evenRange w.length,
            ∑ k' ∈ (evenRange w.length).filter (fun k' => k ≤ k'), Fk B a w k k' := by
          congr 1
          apply Finset.sum_comm' (t' := evenRange w.length)
            (s' := fun k => (evenRange w.length).filter (fun k' => k ≤ k'))
          intro k' k
          simp only [Finset.mem_filter]
          tauto
      _ = ∑ k ∈ evenRange w.length, ((if k = w.length then side B a w else 0) +
            ∑ k' ∈ (evenRange w.length).filter (fun k' => k ≤ k'), Fk B a w k k') := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [mem_evenRange, hw]
      _ = ∑ k ∈ evenRange w.length, Mk B a w k *
            (if k = w.length then 1 else
              -numer B ((a + (w.take k).sum) :: w.drop k) / Pk B a w k) :=
          (Finset.sum_congr rfl fun k hk => (bottom_term_eq B a w hk).symm)

/-! ### (M) The cyclic reroot -/

theorem prop_drop_concat (a : V) (w : List V) (k : ℕ) :
    prop B (w.drop k ++ [-(a + w.sum)]) = prop B (a :: w.take k) := by
  have h : (w.drop k ++ [-(a + w.sum)]).sum = -((a :: w.take k).sum) := by
    rw [List.sum_append, List.sum_singleton, List.sum_cons, ← sum_take_add_sum_drop w k]
    abel
  simp only [prop, total, h, map_neg, LinearMap.neg_apply, neg_neg]

/-- **Cyclic rerooting of the actual Cayley numerator.** For every field `K`, `K`-module `V`,
bilinear `B`, `a : V` and even-length `w`, the amputated numerators of the two roots `-(a + Σw)`
(word `a :: w`) and `a` (word `w ++ [-(a + Σw)]`) of the conserved external word
`[a] ++ w ++ [-(a + Σw)]` coincide. -/
theorem numer_reroot (a : V) (w : List V) (hw : w.length % 2 = 0) :
    numer B (a :: w) = numer B (w ++ [-(a + w.sum)]) := by
  suffices h : ∀ n, ∀ (a : V) (w : List V), w.length = n → w.length % 2 = 0 →
      numer B (a :: w) = numer B (w ++ [-(a + w.sum)]) from h _ a w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a w hn hw
    subst hn
    have hB := numer_cons_bottom B a w hw
    rw [Bottom] at hB
    rw [hB, numer_eq, sum_oddSplits_concat w _ hw]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_evenRange] at hk
    -- the inner sum is `M_k * curr (w.drop k ++ [c])`
    have hinner : ((evenParts (w.take k)).map fun r =>
        vertex B (r ++ [w.drop k ++ [-(a + w.sum)]]) *
          ((r ++ [w.drop k ++ [-(a + w.sum)]]).map (curr B)).prod).sum =
        Mk B a w k * curr B (w.drop k ++ [-(a + w.sum)]) := by
      rw [Mk, side, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
      obtain ⟨hf, -, heven, -, -⟩ := mem_evenParts_iff.mp hr
      rw [← vertex_complement B a (w.drop k ++ [-(a + w.sum)]) r heven (by
        rw [hf, List.sum_append, List.sum_singleton, ← sum_take_add_sum_drop w k]
        abel)]
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      ring
    rw [hinner]
    by_cases hk0 : k = 0
    · subst hk0
      simp [Mk_zero]
    congr 1
    by_cases hlen : k = w.length
    · subst hlen
      simp [curr_singleton]
    rw [if_neg hlen, curr_eq]
    have hl : (w.drop k ++ [-(a + w.sum)]).length ≠ 1 := by
      simp only [List.length_append, List.length_drop, List.length_singleton]
      omega
    rw [if_neg hl, prop_drop_concat]
    have hlt : (w.drop k).length < w.length := by
      rw [List.length_drop]; omega
    have hih := ih _ hlt (a + (w.take k).sum) (w.drop k) rfl (by rw [List.length_drop]; omega)
    have hc : -(a + (w.take k).sum + (w.drop k).sum) = -(a + w.sum) := by
      rw [← sum_take_add_sum_drop w k]
      abel
    rw [hc] at hih
    rw [hih, Pk]

/-- **Zero-root corollary**: under total conservation `a + Σw = 0`, the numerator with the
zero-momentum root equals the numerator of `w ++ [0]` with root `a`. -/
theorem numer_reroot_zero (a : V) (w : List V) (hw : w.length % 2 = 0) (h : a + w.sum = 0) :
    numer B (a :: w) = numer B (w ++ [0]) := by
  rw [numer_reroot B a w hw, h, neg_zero]

end YMEYM.CayleyReroot
