import YMEYM.CayleyEndpoint

/-!
# The disk master-kernel rows `K₁`, `K₃` at arbitrary even `n`, and the six-point source

This module is a **definition-level transcription** of the disk (B) side master kernel.
Nothing physical is derived here: the shuffle orderings, the exponent `E`, the frequencies
`q`, the signs `η` and the rows `K₁`, `K₂`, `K₃` are written exactly as stated, over an
abstract Mandelstam table `s : ℕ → ℕ → K` (convention `s i j = 2 kᵢ·kⱼ`, matching
`YMEYM.CayleyTrees`).  The only *theorem* with physical content is `six_point_source`,
which evaluates the canonical disk source on the **actual** Cayley recursion vector
`YMEYM.CayleyEndpoint.recursiveVector` at the equal-split endpoint.

## Transcribed formulas

Hard word `(1,…,n−2)`, two half-parents `a = n−1`, `b = n`, `n` even `≥ 4`.  Basis: orderings
`ρ ∈ Perm{2,…,n−2}`, column `A(1,ρ,a,b)`.  For `ℓ = 2,…,n−2` the canonical row uses the
orderings `ρ = (ω, ℓ)` with `ω ∈ Sh({2,…,ℓ−1}, {n−2, n−3, …, ℓ+1})` (shuffles preserving the
displayed order inside each set: the first increasing, the second decreasing).  With
`pos_ρ(i)` the position of `i` in `ρ`,
```
q_ℓ = s_{ℓ a},   η_ℓ = (−1)^{n+ℓ},
E_{ℓρ} = −s_{1b} − s_{2a} + (−1)^ℓ s_{ℓa}
         + Σ_{j=3,5,…,n−3} sgn(pos_ρ(j) − pos_ρ(j+1)) (s_{ja} + s_{j+1,a})
         + Σ_{2≤i<j≤n−2} Θ(pos_ρ(i) − pos_ρ(j)) s_{ij}
```
and, after stripping powers of `ξ = πα'` and the factor `i` at even degree, each signed term
contributes `K₁ = q`, `K₂ = qE`, `K₃ = −qE²/2 − q³/6`.  The rows are
`K_d row = Σ_{(ℓ,ρ)} η_ℓ · K_d(ℓ,ρ) · e_ρ`.  The canonical cubic source is
`𝒮_n = 2 (K₃ C + (1/6) K₁ (P₂ C))`.

## Six-point data

`P2six` is the **published** six-point period matrix `P₂`, transcribed entry by entry from the
read-only data file `notebooks/full/data/published-six-P2-P4.json`
(sha256 `d59c1df6e759b601ad98044c500e213f0162e99e1b2b2307f87916b4e6b26091`, field `P2`, whose
own `source_sha256` is `255d474309283d2ebeff0f2baa213d216f01967f36b8e7f825ca1beb440c3c1c`),
rows and columns in the lexicographic ordering `(234),(243),(324),(342),(423),(432)`.

## Scope

`six_point_source` is a rational-function identity on the five-invariant chart of
`eq:vector`, under exactly the kinematic hypotheses of
`YMEYM.CayleyEndpoint.recursive_vector_eq` (symmetry, masslessness, conservation, the four
three-hard-leg channels and the three mixed channels nonzero).  No all-`n` statement is made.
-/

namespace YMEYM.DiskKernelRows

open scoped BigOperators

/-! ### Shuffles of two ordered lists -/

section Shuffles

variable {α : Type*}

/-- Auxiliary for `shuffles`: `shufflesAux x xs f ys` interleaves `x :: xs` with `ys`, where
`f` is the (already available) shuffling of the strictly shorter list `xs`. -/
def shufflesAux (x : α) (xs : List α) (f : List α → List (List α)) :
    List α → List (List α)
  | [] => [x :: xs]
  | y :: ys => (f (y :: ys)).map (x :: ·) ++ (shufflesAux x xs f ys).map (y :: ·)

/-- All shuffles (interleavings) of two lists, each list keeping its internal order. -/
def shuffles : List α → List α → List (List α)
  | [], ys => [ys]
  | x :: xs, ys => shufflesAux x xs (fun zs => shuffles xs zs) ys

@[simp] theorem shuffles_nil_left (ys : List α) : shuffles ([] : List α) ys = [ys] := rfl

@[simp] theorem shuffles_nil_right : ∀ xs : List α, shuffles xs ([] : List α) = [xs]
  | [] => rfl
  | _ :: _ => rfl

theorem shuffles_cons_cons (x : α) (xs : List α) (y : α) (ys : List α) :
    shuffles (x :: xs) (y :: ys) =
      (shuffles xs (y :: ys)).map (x :: ·) ++ (shuffles (x :: xs) ys).map (y :: ·) := rfl

/-- **Counting property**: there are `C(|xs|+|ys|, |xs|)` shuffles. -/
theorem length_shuffles : ∀ xs ys : List α,
    (shuffles xs ys).length = (xs.length + ys.length).choose xs.length := by
  intro xs
  induction xs with
  | nil => intro ys; simp
  | cons x xs ih =>
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih2 =>
      rw [shuffles_cons_cons, List.length_append, List.length_map, List.length_map, ih, ih2]
      simp only [List.length_cons]
      rw [show xs.length + (ys.length + 1) = xs.length + ys.length + 1 from by omega,
        show xs.length + 1 + ys.length = xs.length + ys.length + 1 from by omega,
        show xs.length + 1 + (ys.length + 1) = xs.length + ys.length + 1 + 1 from by omega,
        Nat.choose_succ_succ' (xs.length + ys.length + 1) xs.length]

/-- **Semantic property**: every shuffle is a permutation of the concatenation. -/
theorem perm_of_mem_shuffles : ∀ (xs ys w : List α), w ∈ shuffles xs ys → w.Perm (xs ++ ys) := by
  intro xs
  induction xs with
  | nil => intro ys w hw; simp only [shuffles_nil_left, List.mem_singleton] at hw; simp [hw]
  | cons x xs ih =>
    intro ys
    induction ys with
    | nil => intro w hw; simp only [shuffles_nil_right, List.mem_singleton] at hw; simp [hw]
    | cons y ys ih2 =>
      intro w hw
      rw [shuffles_cons_cons, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        exact (ih _ _ hu).cons x
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        refine ((ih2 _ hu).cons y).trans ?_
        exact (List.perm_middle (a := y) (l₁ := x :: xs) (l₂ := ys)).symm

end Shuffles

/-! ### Labels, orderings and positions -/

/-- The hard labels `2, 3, …, n−2`. -/
def hardLabels (n : ℕ) : List ℕ := List.range' 2 (n - 3)

/-- The increasing block `{2, …, ℓ−1}`. -/
def lowerBlock (ℓ : ℕ) : List ℕ := List.range' 2 (ℓ - 2)

/-- The decreasing block `{n−2, n−3, …, ℓ+1}`. -/
def upperBlock (n ℓ : ℕ) : List ℕ := (List.range' (ℓ + 1) (n - 2 - ℓ)).reverse

/-- The canonical orderings `ρ = (ω, ℓ)` attached to `ℓ`. -/
def orderings (n ℓ : ℕ) : List (List ℕ) :=
  (shuffles (lowerBlock ℓ) (upperBlock n ℓ)).map (· ++ [ℓ])

/-- All `(ℓ, ρ)` signed terms of a canonical row. -/
def terms (n : ℕ) : List (ℕ × List ℕ) :=
  (hardLabels n).flatMap fun l => (orderings n l).map fun r => (l, r)

/-- The basis columns `ρ ∈ Perm{2,…,n−2}`. -/
def columns (n : ℕ) : List (List ℕ) := (hardLabels n).permutations'

/-- `pos ρ i` is the (one-based) position of `i` in `ρ`. -/
def pos (r : List ℕ) (i : ℕ) : ℕ := r.idxOf i + 1

/-- `sgn x ∈ {−1, 0, 1}`. -/
def sgn (x : ℤ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

/-- Heaviside step: `Θ x = 1` iff `x > 0`. -/
def theta (x : ℤ) : ℤ := if 0 < x then 1 else 0

/-- The inner odd labels `j = 3, 5, …, n−3`. -/
def oddInner (n : ℕ) : List ℕ := (List.range ((n - 4) / 2)).map fun m => 3 + 2 * m

/-- The hard pairs `2 ≤ i < j ≤ n−2`. -/
def hardPairs (n : ℕ) : List (ℕ × ℕ) :=
  (hardLabels n).flatMap fun i =>
    ((hardLabels n).filter fun j => decide (i < j)).map fun j => (i, j)

/-! ### Sanity lemmas for the combinatorial data -/

theorem length_orderings (n l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ n - 2) :
    (orderings n l).length = (n - 4).choose (l - 2) := by
  have h : l - 2 + (n - 2 - l) = n - 4 := by omega
  simp only [orderings, List.length_map, length_shuffles, lowerBlock, upperBlock,
    List.length_reverse, List.length_range', h]

/-- Every canonical ordering `ρ = (ω, ℓ)` is a permutation of the hard labels `{2,…,n−2}`. -/
theorem perm_hardLabels_of_mem_orderings (n l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ n - 2)
    (r : List ℕ) (hr : r ∈ orderings n l) : r.Perm (hardLabels n) := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
  have hperm : w.Perm (lowerBlock l ++ upperBlock n l) := perm_of_mem_shuffles _ _ _ hw
  refine (hperm.append_right [l]).trans ?_
  have hrev : (upperBlock n l).Perm (List.range' (l + 1) (n - 2 - l)) :=
    List.reverse_perm _
  refine ((List.Perm.append_left (lowerBlock l) hrev).append_right [l]).trans ?_
  have hmid : List.Perm ((lowerBlock l ++ List.range' (l + 1) (n - 2 - l)) ++ [l])
      (lowerBlock l ++ (l :: List.range' (l + 1) (n - 2 - l))) := by
    rw [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_singleton _ _)
  refine hmid.trans ?_
  have hcons : l :: List.range' (l + 1) (n - 2 - l) = List.range' l (n - 1 - l) := by
    have h1 : n - 1 - l = (n - 2 - l) + 1 := by omega
    rw [h1, List.range'_succ]
  have hfinal : lowerBlock l ++ List.range' l (n - 1 - l) = hardLabels n := by
    have h2' : (2 : ℕ) + (l - 2) = l := by omega
    have h3' : l - 2 + (n - 1 - l) = n - 3 := by omega
    rw [lowerBlock, hardLabels, ← h3', ← List.range'_append_1, h2']
  rw [hcons, hfinal]

/-- Bridge from a `List.range` sum to a `Finset.range` sum. -/
theorem list_range_sum (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := rfl

/-- **There are `2^{n−4}` signed terms in a canonical row.** -/
theorem length_terms (n : ℕ) (hn : 4 ≤ n) : (terms n).length = 2 ^ (n - 4) := by
  have hmap : ((hardLabels n).map fun l => (orderings n l).length) =
      (List.range (n - 3)).map fun k => (n - 4).choose k := by
    rw [hardLabels, List.range'_eq_map_range, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    have hk' : k < n - 3 := List.mem_range.mp hk
    simp only [Function.comp_apply]
    rw [length_orderings n (2 + k) (by omega) (by omega)]
    congr 1
    omega
  have hlen : (terms n).length = ((hardLabels n).map fun l => (orderings n l).length).sum := by
    simp [terms, List.length_flatMap]
  rw [hlen, hmap, list_range_sum]
  have hn3 : n - 3 = (n - 4) + 1 := by omega
  rw [hn3, Nat.sum_range_choose]

/-! ### The master kernel rows -/

section Rows

variable {K : Type*} [Field K] [CharZero K]

/-- The frequency `q_ℓ = s_{ℓ a}` with `a = n − 1`. -/
def q (n : ℕ) (s : ℕ → ℕ → K) (l : ℕ) : K := s l (n - 1)

/-- The sign `η_ℓ = (−1)^{n+ℓ}`. -/
def eta (n l : ℕ) : ℤ := (-1) ^ (n + l)

/-- The exponent `E_{ℓρ}`, transcribed literally (`a = n−1`, `b = n`). -/
def E (n : ℕ) (s : ℕ → ℕ → K) (l : ℕ) (r : List ℕ) : K :=
  -s 1 n - s 2 (n - 1) + (-1 : K) ^ l * s l (n - 1)
    + ((oddInner n).map fun j =>
        (sgn ((pos r j : ℤ) - (pos r (j + 1) : ℤ)) : K) * (s j (n - 1) + s (j + 1) (n - 1))).sum
    + ((hardPairs n).map fun p =>
        (theta ((pos r p.1 : ℤ) - (pos r p.2 : ℤ)) : K) * s p.1 p.2).sum

/-- The `(ℓ, ρ)` terms contributing to the column `ρ`. -/
def termsOf (n : ℕ) (r : List ℕ) : List (ℕ × List ℕ) :=
  (terms n).filter fun t => decide (t.2 = r)

/-- Row `K₁`: coefficient of the column `ρ`, from `K₁ = q` per signed term. -/
def K1row (n : ℕ) (s : ℕ → ℕ → K) (r : List ℕ) : K :=
  ((termsOf n r).map fun t => (eta n t.1 : K) * q n s t.1).sum

/-- Row `K₂`: coefficient of the column `ρ`, from `K₂ = qE` per signed term. -/
def K2row (n : ℕ) (s : ℕ → ℕ → K) (r : List ℕ) : K :=
  ((termsOf n r).map fun t => (eta n t.1 : K) * (q n s t.1 * E n s t.1 t.2)).sum

/-- Row `K₃`: coefficient of the column `ρ`, from `K₃ = −qE²/2 − q³/6` per signed term. -/
def K3row (n : ℕ) (s : ℕ → ℕ → K) (r : List ℕ) : K :=
  ((termsOf n r).map fun t =>
    (eta n t.1 : K) *
      (-(q n s t.1) * E n s t.1 t.2 ^ 2 / 2 - q n s t.1 ^ 3 / 6)).sum

/-- The canonical disk source `𝒮_n = 2 (K₃ C + (1/6) K₁ (P₂ C))`, with the period matrix `P₂`
and the NLSM vector `C` supplied as explicit functions of the basis columns. -/
def diskSourceCanonical (n : ℕ) (s : ℕ → ℕ → K)
    (P2 : List ℕ → List ℕ → K) (C : List ℕ → K) : K :=
  2 * (((columns n).map fun r => K3row n s r * C r).sum
      + (1 / 6 : K) * ((columns n).map fun r =>
          K1row n s r * ((columns n).map fun r' => P2 r r' * C r').sum).sum)

end Rows

/-! ### The six-point specialisation

`n = 6`: hard word `(1,2,3,4)`, half-parents `a = 5`, `b = 6`, columns `ρ ∈ Perm{2,3,4}`.
There are `2^{6−4} = 4` signed terms, carried by the four `(ℓ, ρ)` pairs
`(2,[4,3,2])`, `(3,[2,4,3])`, `(3,[4,2,3])`, `(4,[2,3,4])`; the columns `[3,2,4]` and `[3,4,2]`
receive no term. -/

section SixRows

variable {K : Type*} [Field K] [CharZero K]

theorem oddInner_six : oddInner 6 = [3] := rfl

theorem hardPairs_six : hardPairs 6 = [(2, 3), (2, 4), (3, 4)] := rfl

theorem columns_six : columns 6 = [[2,3,4],[3,2,4],[3,4,2],[2,4,3],[4,2,3],[4,3,2]] := rfl

theorem terms_six : terms 6 = [(2, [4,3,2]), (3, [2,4,3]), (3, [4,2,3]), (4, [2,3,4])] := rfl

theorem termsOf_six_234 : termsOf 6 [2,3,4] = [(4, [2,3,4])] := rfl
theorem termsOf_six_243 : termsOf 6 [2,4,3] = [(3, [2,4,3])] := rfl
theorem termsOf_six_324 : termsOf 6 [3,2,4] = [] := rfl
theorem termsOf_six_342 : termsOf 6 [3,4,2] = [] := rfl
theorem termsOf_six_423 : termsOf 6 [4,2,3] = [(3, [4,2,3])] := rfl
theorem termsOf_six_432 : termsOf 6 [4,3,2] = [(2, [4,3,2])] := rfl

omit [CharZero K] in
theorem K1row_six_234 (s : ℕ → ℕ → K) : K1row 6 s [2,3,4] = s 4 5 := by
  norm_num [K1row, termsOf_six_234, eta, q]

omit [CharZero K] in
theorem K1row_six_243 (s : ℕ → ℕ → K) : K1row 6 s [2,4,3] = -s 3 5 := by
  norm_num [K1row, termsOf_six_243, eta, q]

omit [CharZero K] in
theorem K1row_six_324 (s : ℕ → ℕ → K) : K1row 6 s [3,2,4] = 0 := by
  norm_num [K1row, termsOf_six_324]

omit [CharZero K] in
theorem K1row_six_342 (s : ℕ → ℕ → K) : K1row 6 s [3,4,2] = 0 := by
  norm_num [K1row, termsOf_six_342]

omit [CharZero K] in
theorem K1row_six_423 (s : ℕ → ℕ → K) : K1row 6 s [4,2,3] = -s 3 5 := by
  norm_num [K1row, termsOf_six_423, eta, q]

omit [CharZero K] in
theorem K1row_six_432 (s : ℕ → ℕ → K) : K1row 6 s [4,3,2] = s 2 5 := by
  norm_num [K1row, termsOf_six_432, eta, q]

omit [CharZero K] in
theorem E_six_234 (s : ℕ → ℕ → K) : E 6 s 4 [2,3,4] = -s 1 6 - s 2 5 - s 3 5 := by
  norm_num [E, oddInner_six, hardPairs_six, pos, sgn, theta]; ring

omit [CharZero K] in
theorem E_six_243 (s : ℕ → ℕ → K) : E 6 s 3 [2,4,3] = -s 1 6 - s 2 5 + s 3 4 + s 4 5 := by
  norm_num [E, oddInner_six, hardPairs_six, pos, sgn, theta]; ring

omit [CharZero K] in
theorem E_six_423 (s : ℕ → ℕ → K) :
    E 6 s 3 [4,2,3] = -s 1 6 - s 2 5 + s 2 4 + s 3 4 + s 4 5 := by
  norm_num [E, oddInner_six, hardPairs_six, pos, sgn, theta]; ring

omit [CharZero K] in
theorem E_six_432 (s : ℕ → ℕ → K) :
    E 6 s 2 [4,3,2] = -s 1 6 + s 2 3 + s 2 4 + s 3 4 + s 3 5 + s 4 5 := by
  norm_num [E, oddInner_six, hardPairs_six, pos, sgn, theta]; ring

omit [CharZero K] in
theorem K3row_six_234 (s : ℕ → ℕ → K) :
    K3row 6 s [2,3,4] = -s 4 5 * (-s 1 6 - s 2 5 - s 3 5) ^ 2 / 2 - s 4 5 ^ 3 / 6 := by
  norm_num [K3row, termsOf_six_234, eta, q, E_six_234]

theorem K3row_six_243 (s : ℕ → ℕ → K) :
    K3row 6 s [2,4,3] = s 3 5 * (-s 1 6 - s 2 5 + s 3 4 + s 4 5) ^ 2 / 2 + s 3 5 ^ 3 / 6 := by
  norm_num [K3row, termsOf_six_243, eta, q, E_six_243]; ring

omit [CharZero K] in
theorem K3row_six_324 (s : ℕ → ℕ → K) : K3row 6 s [3,2,4] = 0 := by
  norm_num [K3row, termsOf_six_324]

omit [CharZero K] in
theorem K3row_six_342 (s : ℕ → ℕ → K) : K3row 6 s [3,4,2] = 0 := by
  norm_num [K3row, termsOf_six_342]

theorem K3row_six_423 (s : ℕ → ℕ → K) :
    K3row 6 s [4,2,3] =
      s 3 5 * (-s 1 6 - s 2 5 + s 2 4 + s 3 4 + s 4 5) ^ 2 / 2 + s 3 5 ^ 3 / 6 := by
  norm_num [K3row, termsOf_six_423, eta, q, E_six_423]; ring

omit [CharZero K] in
theorem K3row_six_432 (s : ℕ → ℕ → K) :
    K3row 6 s [4,3,2] =
      -s 2 5 * (-s 1 6 + s 2 3 + s 2 4 + s 3 4 + s 3 5 + s 4 5) ^ 2 / 2 - s 2 5 ^ 3 / 6 := by
  norm_num [K3row, termsOf_six_432, eta, q, E_six_432]

/-- The six basis columns in the lexicographic order `(234),(243),(324),(342),(423),(432)`,
i.e. the column order of `YMEYM.CayleyEndpoint.recursiveVector` and of the published `P₂`. -/
def colSix : Fin 6 → List ℕ := ![[2,3,4],[2,4,3],[3,2,4],[3,4,2],[4,2,3],[4,3,2]]

/-- The inverse of `colSix` on the six columns. -/
def idxSix (r : List ℕ) : Fin 6 :=
  if r = [2,3,4] then 0 else if r = [2,4,3] then 1 else if r = [3,2,4] then 2
  else if r = [3,4,2] then 3 else if r = [4,2,3] then 4 else 5

theorem idxSix_colSix : ∀ i : Fin 6, idxSix (colSix i) = i := by decide

/-- The published six-point period matrix `P₂` (rows/columns in the lexicographic
ordering `(234),(243),(324),(342),(423),(432)`), transcribed entry by entry from the
read-only data file `notebooks/full/data/published-six-P2-P4.json` (field `P2`). -/
def P2six (s : ℕ → ℕ → K) : Fin 6 → Fin 6 → K :=
  ![
    ![(s 1 2)*(-(s 2 3) - (s 2 4) - (s 2 5)) + (-(s 1 4) - (s 2 4) - (s 3 4))*(s 4 5) - ((s 1 2) + (s 1 3) + (s 2 3))*((s 3 4) + (s 3 5) + (s 4 5)),
      -((-(s 1 4) - (s 2 4))*(s 3 5)),
      -((s 1 3)*(-(s 2 4) - (s 2 5))),
      (s 1 3)*(s 2 5),
      (s 1 4)*(s 3 5),
      -((s 1 4)*(s 2 5))],
    ![-((-(s 1 3) - (s 2 3))*(s 4 5)),
      (s 1 2)*(-(s 2 3) - (s 2 4) - (s 2 5)) + (-(s 1 3) - (s 2 3) - (s 3 4))*(s 3 5) - ((s 1 2) + (s 1 4) + (s 2 4))*((s 3 4) + (s 3 5) + (s 4 5)),
      (s 1 3)*(s 4 5),
      -((s 1 3)*(s 2 5)),
      -((s 1 4)*(-(s 2 3) - (s 2 5))),
      (s 1 4)*(s 2 5)],
    ![-((s 1 2)*(-(s 3 4) - (s 3 5))),
      (s 1 2)*(s 3 5),
      (s 1 3)*(-(s 2 3) - (s 3 4) - (s 3 5)) + (-(s 1 4) - (s 2 4) - (s 3 4))*(s 4 5) - ((s 1 2) + (s 1 3) + (s 2 3))*((s 2 4) + (s 2 5) + (s 4 5)),
      -((s 2 5)*(-(s 1 4) - (s 3 4))),
      -((s 1 4)*(s 3 5)),
      (s 1 4)*(s 2 5)],
    ![(s 1 2)*(s 4 5),
      -((s 1 2)*(s 3 5)),
      -((-(s 1 2) - (s 2 3))*(s 4 5)),
      (-(s 1 2) - (s 2 3) - (s 2 4))*(s 2 5) + (s 1 3)*(-(s 2 3) - (s 3 4) - (s 3 5)) - ((s 1 3) + (s 1 4) + (s 3 4))*((s 2 4) + (s 2 5) + (s 4 5)),
      (s 1 4)*(s 3 5),
      -((s 1 4)*(-(s 2 3) - (s 3 5)))],
    ![(s 1 2)*(s 4 5),
      -((s 1 2)*(-(s 3 4) - (s 4 5))),
      -((s 1 3)*(s 4 5)),
      (s 1 3)*(s 2 5),
      (-(s 1 3) - (s 2 3) - (s 3 4))*(s 3 5) - ((s 1 2) + (s 1 4) + (s 2 4))*((s 2 3) + (s 2 5) + (s 3 5)) + (s 1 4)*(-(s 2 4) - (s 3 4) - (s 4 5)),
      -((s 2 5)*(-(s 1 3) - (s 3 4)))],
    ![-((s 1 2)*(s 4 5)),
      (s 1 2)*(s 3 5),
      (s 1 3)*(s 4 5),
      -((s 1 3)*(-(s 2 4) - (s 4 5))),
      -((-(s 1 2) - (s 2 4))*(s 3 5)),
      (-(s 1 2) - (s 2 3) - (s 2 4))*(s 2 5) - ((s 1 3) + (s 1 4) + (s 3 4))*((s 2 3) + (s 2 5) + (s 3 5)) + (s 1 4)*(-(s 2 4) - (s 3 4) - (s 4 5))]]

omit [CharZero K] in
/-- The general canonical source at `n = 6`, written over the lexicographic column order. -/
theorem diskSourceCanonical_six (s : ℕ → ℕ → K) (P2f : List ℕ → List ℕ → K)
    (Cf : List ℕ → K) :
    diskSourceCanonical 6 s P2f Cf =
      2 * ((∑ i : Fin 6, K3row 6 s (colSix i) * Cf (colSix i))
        + (1 / 6 : K) * ∑ i : Fin 6, K1row 6 s (colSix i) *
            ∑ j : Fin 6, P2f (colSix i) (colSix j) * Cf (colSix j)) := by
  simp only [diskSourceCanonical, columns_six, colSix, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

set_option maxHeartbeats 1000000 in
/-- **The six-point disk source on the five-invariant chart.**  With `s` any Mandelstam table
whose entries at the equal-split endpoint are the stated functions of `(a,b,c,d,e) =
(s₁₂,s₁₃,s₁₄,s₂₃,s₂₄)`, the canonical cubic source `2 (K₃ C + K₁ P₂ C / 6)` evaluated on the
paper's five-invariant vector `SixPointScalar.finiteVector` is `t₁t₂t₃t₄/12`. -/
theorem source_five_core (s : ℕ → ℕ → K) (a b c d e : K)
    (e12 : s 1 2 = a) (e13 : s 1 3 = b) (e14 : s 1 4 = c) (e23 : s 2 3 = d) (e24 : s 2 4 = e)
    (e34 : s 3 4 = -(a + b + c + d + e))
    (e16 : s 1 6 = -(a + b + c) / 2) (e25 : s 2 5 = -(a + d + e) / 2)
    (e35 : s 3 5 = (a + c + e) / 2) (e45 : s 4 5 = (a + b + d) / 2)
    (h0 : b + c + d + e ≠ 0) (h1 : b + e ≠ 0) (h2 : c + d ≠ 0) :
    2 * ((∑ i : Fin 6, K3row 6 s (colSix i) * SixPointScalar.finiteVector a b c d e i)
      + (1 / 6 : K) * ∑ i : Fin 6, K1row 6 s (colSix i) *
          ∑ j : Fin 6, P2six s i j * SixPointScalar.finiteVector a b c d e j)
      = -(a + b + c) * -(a + d + e) * (a + c + e) * (a + b + d) / 12 := by
  simp only [Fin.sum_univ_six, colSix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val,
    K3row_six_234, K3row_six_243, K3row_six_324, K3row_six_342, K3row_six_423, K3row_six_432,
    K1row_six_234, K1row_six_243, K1row_six_324, K1row_six_342, K1row_six_423, K1row_six_432,
    P2six, SixPointScalar.finiteVector, SixPointScalar.charges,
    e12, e13, e14, e23, e24, e34, e16, e25, e35, e45]
  field_simp
  ring

end SixRows

/-! ### The six-point closure on the actual Cayley recursion vector -/

section Physical

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

variable (K) in
/-- The six equal-split legs `k₁, k₂, k₃, k₄, P/2, P/2` (labels outside `1,…,6` give `0`). -/
def endpointLeg (k1 k2 k3 k4 P : V) : ℕ → V
  | 1 => k1
  | 2 => k2
  | 3 => k3
  | 4 => k4
  | 5 => (1 / 2 : K) • P
  | 6 => (1 / 2 : K) • P
  | _ => 0

/-- The equal-split endpoint Mandelstam table, `s i j = 2 kᵢ·kⱼ` (the `CayleyTrees` convention),
with `k₅ = k₆ = P/2`.  In particular `s_{i5} = s_{i6} = s_{iP}/2` and `s_{56} = 0` are derived,
not assumed. -/
def endpointMandelstam (B : LinearMap.BilinForm K V) (k1 k2 k3 k4 P : V) : ℕ → ℕ → K :=
  fun i j => 2 * B (endpointLeg K k1 k2 k3 k4 P i) (endpointLeg K k1 k2 k3 k4 P j)

theorem endpointMandelstam_half_split (B : LinearMap.BilinForm K V) (k1 k2 k3 k4 P : V) :
    endpointMandelstam B k1 k2 k3 k4 P 5 6 = B P P / 2 := by
  show 2 * B ((1 / 2 : K) • P) ((1 / 2 : K) • P) = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- **Six-point closure of the canonical disk source** (`eq:five-state-normalization` as an
actual-object identity).  `C` is the vector of the six ordered amplitudes produced by the
*actual* Cayley recursion at the equal-split endpoint, `P₂` is the published six-point period
matrix, and the kernel rows are the general even-`n` rows specialised at `n = 6`.  The
hypotheses are exactly the kinematic hypotheses of
`YMEYM.CayleyEndpoint.recursive_vector_eq`. -/
theorem six_point_source (B : LinearMap.BilinForm K V) (k1 k2 k3 k4 P : V)
    (hsymm : ∀ v w, B v w = B w v)
    (h1 : B k1 k1 = 0) (h2 : B k2 k2 = 0) (h3 : B k3 k3 = 0) (h4 : B k4 k4 = 0)
    (hP : B P P = 0) (hcons : k1 + k2 + k3 + k4 + P = 0)
    (hc1 : B (k2+k3+k4) (k2+k3+k4) ≠ 0) (hc2 : B (k1+k3+k4) (k1+k3+k4) ≠ 0)
    (hc3 : B (k1+k2+k4) (k1+k2+k4) ≠ 0) (hc4 : B (k1+k2+k3) (k1+k2+k3) ≠ 0)
    (hm0 : B k1 k2 + B k3 k4 ≠ 0) (hm1 : B k1 k3 + B k2 k4 ≠ 0) (hm2 : B k1 k4 + B k2 k3 ≠ 0) :
    2 * ((∑ i : Fin 6, K3row 6 (endpointMandelstam B k1 k2 k3 k4 P) (colSix i) *
            CayleyEndpoint.recursiveVector B k1 k2 k3 k4 P i)
      + (1 / 6 : K) * ∑ i : Fin 6, K1row 6 (endpointMandelstam B k1 k2 k3 k4 P) (colSix i) *
          ∑ j : Fin 6, P2six (endpointMandelstam B k1 k2 k3 k4 P) i j *
            CayleyEndpoint.recursiveVector B k1 k2 k3 k4 P j)
      = (1 / 12 : K) * (2 * B k1 P) * (2 * B k2 P) * (2 * B k3 P) * (2 * B k4 P) := by
  have hrec := CayleyEndpoint.recursive_vector_eq B k1 k2 k3 k4 P hsymm h1 h2 h3 h4 hP hcons
    hc1 hc2 hc3 hc4 hm0 hm1 hm2
  have hp : P = -(k1 + k2 + k3 + k4) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hcons
  have s21 := hsymm k2 k1; have s31 := hsymm k3 k1; have s32 := hsymm k3 k2
  have s41 := hsymm k4 k1; have s42 := hsymm k4 k2; have s43 := hsymm k4 k3
  have hsum : B k1 k2 + B k1 k3 + B k1 k4 + B k2 k3 + B k2 k4 + B k3 k4 = 0 := by
    have h := hP
    rw [hp] at h
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      h1, h2, h3, h4, s21, s31, s32, s41, s42, s43] at h
    linear_combination h / 2
  have hk1P : B k1 P = -(B k1 k2 + B k1 k3 + B k1 k4) := by
    rw [hp]; simp only [map_add, map_neg, h1]; ring
  have hk2P : B k2 P = -(B k1 k2 + B k2 k3 + B k2 k4) := by
    rw [hp]; simp only [map_add, map_neg, h2, s21]; ring
  have hk3P : B k3 P = -(B k1 k3 + B k2 k3 + B k3 k4) := by
    rw [hp]; simp only [map_add, map_neg, h3, s31, s32]; ring
  have hk4P : B k4 P = -(B k1 k4 + B k2 k4 + B k3 k4) := by
    rw [hp]; simp only [map_add, map_neg, h4, s41, s42, s43]; ring
  have e12 : endpointMandelstam B k1 k2 k3 k4 P 1 2 = 2 * B k1 k2 := rfl
  have e13 : endpointMandelstam B k1 k2 k3 k4 P 1 3 = 2 * B k1 k3 := rfl
  have e14 : endpointMandelstam B k1 k2 k3 k4 P 1 4 = 2 * B k1 k4 := rfl
  have e23 : endpointMandelstam B k1 k2 k3 k4 P 2 3 = 2 * B k2 k3 := rfl
  have e24 : endpointMandelstam B k1 k2 k3 k4 P 2 4 = 2 * B k2 k4 := rfl
  have e34 : endpointMandelstam B k1 k2 k3 k4 P 3 4 =
      -(2 * B k1 k2 + 2 * B k1 k3 + 2 * B k1 k4 + 2 * B k2 k3 + 2 * B k2 k4) := by
    show 2 * B k3 k4 = _
    linear_combination 2 * hsum
  have e16 : endpointMandelstam B k1 k2 k3 k4 P 1 6 =
      -(2 * B k1 k2 + 2 * B k1 k3 + 2 * B k1 k4) / 2 := by
    show 2 * B k1 ((1 / 2 : K) • P) = _
    simp only [map_smul, smul_eq_mul, hk1P]
    ring
  have e25 : endpointMandelstam B k1 k2 k3 k4 P 2 5 =
      -(2 * B k1 k2 + 2 * B k2 k3 + 2 * B k2 k4) / 2 := by
    show 2 * B k2 ((1 / 2 : K) • P) = _
    simp only [map_smul, smul_eq_mul, hk2P]
    ring
  have e35 : endpointMandelstam B k1 k2 k3 k4 P 3 5 =
      (2 * B k1 k2 + 2 * B k1 k4 + 2 * B k2 k4) / 2 := by
    show 2 * B k3 ((1 / 2 : K) • P) = _
    simp only [map_smul, smul_eq_mul, hk3P]
    linear_combination -hsum
  have e45 : endpointMandelstam B k1 k2 k3 k4 P 4 5 =
      (2 * B k1 k2 + 2 * B k1 k3 + 2 * B k2 k3) / 2 := by
    show 2 * B k4 ((1 / 2 : K) • P) = _
    simp only [map_smul, smul_eq_mul, hk4P]
    linear_combination -hsum
  have hh0 : 2 * B k1 k3 + 2 * B k1 k4 + 2 * B k2 k3 + 2 * B k2 k4 ≠ 0 := by
    intro hz; exact hm0 (by linear_combination hsum - hz / 2)
  have hh1 : 2 * B k1 k3 + 2 * B k2 k4 ≠ 0 := by
    intro hz; exact hm1 (by linear_combination hz / 2)
  have hh2 : 2 * B k1 k4 + 2 * B k2 k3 ≠ 0 := by
    intro hz; exact hm2 (by linear_combination hz / 2)
  simp only [hrec]
  rw [source_five_core (endpointMandelstam B k1 k2 k3 k4 P) (2 * B k1 k2) (2 * B k1 k3)
    (2 * B k1 k4) (2 * B k2 k3) (2 * B k2 k4) e12 e13 e14 e23 e24 e34 e16 e25 e35 e45 hh0 hh1 hh2]
  rw [hk1P, hk2P, hk3P, hk4P]
  have h34 : B k3 k4 = -(B k1 k2 + B k1 k3 + B k1 k4 + B k2 k3 + B k2 k4) := by
    linear_combination hsum
  rw [h34]
  ring

/-- **The same closure stated for the general-`n` definition `diskSourceCanonical` at `n = 6`.** -/
theorem six_point_source_canonical (B : LinearMap.BilinForm K V) (k1 k2 k3 k4 P : V)
    (hsymm : ∀ v w, B v w = B w v)
    (h1 : B k1 k1 = 0) (h2 : B k2 k2 = 0) (h3 : B k3 k3 = 0) (h4 : B k4 k4 = 0)
    (hP : B P P = 0) (hcons : k1 + k2 + k3 + k4 + P = 0)
    (hc1 : B (k2+k3+k4) (k2+k3+k4) ≠ 0) (hc2 : B (k1+k3+k4) (k1+k3+k4) ≠ 0)
    (hc3 : B (k1+k2+k4) (k1+k2+k4) ≠ 0) (hc4 : B (k1+k2+k3) (k1+k2+k3) ≠ 0)
    (hm0 : B k1 k2 + B k3 k4 ≠ 0) (hm1 : B k1 k3 + B k2 k4 ≠ 0) (hm2 : B k1 k4 + B k2 k3 ≠ 0) :
    diskSourceCanonical 6 (endpointMandelstam B k1 k2 k3 k4 P)
        (fun r r' => P2six (endpointMandelstam B k1 k2 k3 k4 P) (idxSix r) (idxSix r'))
        (fun r => CayleyEndpoint.recursiveVector B k1 k2 k3 k4 P (idxSix r))
      = (1 / 12 : K) * (2 * B k1 P) * (2 * B k2 P) * (2 * B k3 P) * (2 * B k4 P) := by
  rw [diskSourceCanonical_six]
  simp only [idxSix_colSix]
  exact six_point_source B k1 k2 k3 k4 P hsymm h1 h2 h3 h4 hP hcons hc1 hc2 hc3 hc4 hm0 hm1 hm2

end Physical

end YMEYM.DiskKernelRows
