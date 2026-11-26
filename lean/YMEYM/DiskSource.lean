import YMEYM.DiskKernelRows
import YMEYM.ChiralAction

/-!
# The general-`n` disk source, Theorem 1 as a proposition, and the six-point instance

This module is **definition-level work on the disk (B) side** plus one finite (`n = 6`)
theorem.  It contains no general-`n` theorem about the disk source; the all-`n` statement
`Theorem1Statement` is a `def … : Prop` and is *not* proved anywhere in this file or in any
file it imports.

## Conventions fixed here

* Labels.  The hard pions carry the labels `1, …, n − 2`; the two half-parents carry the labels
  `n − 1` and `n` and both have momentum `P/2` (the *equal split*).  All momenta are outgoing,
  so momentum conservation reads `k₁ + ⋯ + k_{n−2} + P = 0`, i.e. `P` is minus the hard sum.
* Mandelstam table.  `s i j = 2 B(leg i, leg j)`, the `YMEYM.CayleyTrees` convention
  (`B(kᵢ+kⱼ, kᵢ+kⱼ) = s_ij` for null legs).  `mandelstam` is the general-`n` version of
  `YMEYM.DiskKernelRows.endpointMandelstam`; `mandelstam_six` proves they agree at `n = 6`.
* Basis.  Orderings `ρ ∈ DiskKernelRows.columns n` (permutations of `{2, …, n−2}`), column
  `A(1, ρ, n−1, n)`.  `Cvec` is the NLSM vector of `eq:cn-definition` evaluated by the *actual*
  Cayley recursion of `YMEYM.CayleyTrees`, not by a closed-form ansatz.
* Period matrix.  `P₂` stays a **parameter** `P2 : List ℕ → List ℕ → K` (rows = domain word `β`,
  columns = integrand word `γ`), exactly as `DiskKernelRows.diskSourceCanonical` takes it.  No
  Berends–Giele construction of `P₂` is imported or assumed here.
* Coupling.  The overall coupling is fixed once and for all by the six-point normalisation
  (`eq:five-state-normalization`, proved in `DiskKernelRows.six_point_source`); no further
  normalisation constant is introduced at general `n`.

## Regularity

`RegularWord B w` excludes exactly the channel denominators that the Cayley grammar can produce
from the word `w`: the propagator `B(P_b, P_b)` of every *contiguous* sub-block `b` of `w` of
odd length `3 ≤ |b| ≤ |w| − 2`.  (Length-one blocks have current `1` and no denominator; even
blocks never occur, `CayleyTrees.odd_length_of_mem_oddSplits`; and every block of an odd split
is shorter by at least two, `CayleyTrees.length_add_two_le_of_mem_oddSplits`.)  This is a finite
set: at most `|w|²` conditions.

`RegularChannels B k P n` is the conjunction of these exclusions for

* the `(n−1)`-letter words `(1, ρ, n−1)` for every basis ordering `ρ ∈ columns n` — i.e. the
  denominators of the `n − 3`-fold Cayley recursion feeding `Cvec` (the amputated amplitude is
  `numer` of `word.dropLast`, so the last half-parent leg never carries a propagator); and
* the `n − 2` cyclic rotations of the hard word, i.e. the denominators of the currents
  `J(B_i)` attached to the source vertex in `ChiralAction.treeSum`.

At `n = 6` the second family is vacuous (a four-letter word has no contiguous odd sub-block `b`
with `|b| + 2 ≤ 4`), and the first family is exactly the seven exclusions of
`YMEYM.CayleyEndpoint.recursive_vector_eq`: the four three-hard-leg channels and the three mixed
channels; this is what `theorem1Statement_six_of_P2six` verifies.

## What is proved

* `Cvec_six`: the general-`n` vector at `n = 6` is the actual recursion vector
  `CayleyEndpoint.recursiveVector` (definitional).
* `mandelstam_six`: the general-`n` endpoint dictionary at `n = 6` is B0a's.
* `treeSum_four`: the local chiral source `ChiralAction.treeSum` of a four-letter hard word is
  `t₁t₂t₃t₄/12` with `tᵢ = 2 B(kᵢ, P)`, derived from the frozen `srcSplits`, `curr`, `Vlist`,
  `Vphi`, `oddGapSum` definitions.
* `theorem1_six`: the `n = 6` instance of `eq:alln-target` (the lowest level in range:
  `thm:generic-d` is stated for `m ≥ 2`, i.e. `n = 2m + 2 ≥ 6`), under exactly the kinematic
  hypotheses of `CayleyEndpoint.recursive_vector_eq`.
* `theorem1Statement_six_of_P2six`: the `n = 6` clause of `Theorem1Statement` for any period
  family agreeing with `DiskKernelRows.P2six` on the six basis columns (so a general-`n`
  Berends–Giele `P₂` that is proved to reduce to `P2six` at `n = 6` plugs straight in).

## What is NOT proved

`Theorem1Statement` (and `Theorem1StatementOf`) at any `n > 6`; any property of the disk source
beyond the six-point instance; any statement about `P₂` itself.
-/

namespace YMEYM.DiskSource

open scoped BigOperators

noncomputable section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-! ### A. Channel denominators of a word -/

/-- `subBlock w i l` is the contiguous sub-block of `w` of length `l` starting at position `i`
(shorter, or empty, if `i + l` exceeds the word). -/
def subBlock (w : List V) (i l : ℕ) : List V := (w.drop i).take l

/-- **The channel-exclusion set of a word.**  `RegularWord B w` says that every contiguous
sub-block of `w` of odd length `l` with `3 ≤ l` and `l + 2 ≤ |w|` has nonvanishing channel norm
`B(P_b, P_b)`.  These are exactly the propagator denominators the Cayley grammar
(`CayleyTrees.oddSplits` / `ChiralAction.srcSplits` and the recursion inside them) can produce
from `w`: blocks are contiguous, of odd length, at least `2` shorter than the parent word, and a
block of length one contributes the current `1` with no denominator. -/
def RegularWord (B : LinearMap.BilinForm K V) (w : List V) : Prop :=
  ∀ i l : ℕ, 3 ≤ l → l + 2 ≤ w.length → l % 2 = 1 → i + l ≤ w.length →
    B (CayleyTrees.total (subBlock w i l)) (CayleyTrees.total (subBlock w i l)) ≠ 0

omit [CharZero K] in
/-- The three three-letter channels of a five-letter word, read off `RegularWord`. -/
theorem three_channels_of_regular (B : LinearMap.BilinForm K V) (a b c d e : V)
    (h : RegularWord B [a, b, c, d, e]) :
    B (a + b + c) (a + b + c) ≠ 0 ∧ B (b + c + d) (b + c + d) ≠ 0 ∧
      B (c + d + e) (c + d + e) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [subBlock, CayleyTrees.total, add_assoc] using
      h 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [subBlock, CayleyTrees.total, add_assoc] using
      h 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [subBlock, CayleyTrees.total, add_assoc] using
      h 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### B. The equal-split NLSM vector at general even `n` (`eq:cn-definition`) -/

variable (K) in
/-- The equal-split disk word of the ordering `ρ`: `(k₁, k_ρ, P/2, P/2)`, i.e. the hard leg `1`,
the hard legs in the order `ρ` (a permutation of `2, …, n−2`), and the two half-parents
`k_{n−1} = k_n = P/2`. -/
def diskWord (k : ℕ → V) (P : V) (r : List ℕ) : List V :=
  [k 1] ++ r.map k ++ [(1 / 2 : K) • P, (1 / 2 : K) • P]

set_option linter.unusedVariables false in
/-- **`eq:cn-definition`.**  The NLSM (Cayley) amplitude of the ordering `ρ` at the equal split:
`C_ρ = A(1, ρ, n−1, n)` with `k_{n−1} = k_n = P/2`, evaluated by the actual root-last Cayley
recursion `YMEYM.CayleyTrees.amplitude`.  The argument `n` records the intended basis
`ρ ∈ DiskKernelRows.columns n` and does not occur in the value. -/
def Cvec (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) (r : List ℕ) : K :=
  CayleyTrees.amplitude B ([k 1] ++ r.map k ++ [(1 / 2 : K) • P, (1 / 2 : K) • P])

omit [CharZero K] in
theorem Cvec_eq_amplitude (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (r : List ℕ) : Cvec B k P n r = CayleyTrees.amplitude B (diskWord K k P r) := rfl

omit [CharZero K] in
/-- **The general-`n` vector at `n = 6` is the actual recursion vector of B0a/`CayleyEndpoint`.**
Definitional: `amp6` is `amplitude` on the six-letter list. -/
theorem Cvec_six (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (i : Fin 6) :
    Cvec B k P 6 (DiskKernelRows.colSix i) =
      CayleyEndpoint.recursiveVector B (k 1) (k 2) (k 3) (k 4) P i := by
  fin_cases i <;> rfl

/-! ### C. The general-`n` endpoint dictionary -/

variable (K) in
/-- The `n`-point equal-split legs: `leg i = kᵢ` for the hard labels `1 ≤ i ≤ n − 2`,
`leg (n−1) = leg n = P/2`, and `0` for every other label.  This generalises
`YMEYM.DiskKernelRows.endpointLeg` (see `endpointLegN_six`). -/
def endpointLegN (k : ℕ → V) (P : V) (n : ℕ) : ℕ → V := fun i =>
  if 1 ≤ i ∧ i ≤ n - 2 then k i else if i = n - 1 ∨ i = n then (1 / 2 : K) • P else 0

/-- The general-`n` equal-split Mandelstam table `s i j = 2 B(leg i, leg j)`.  In particular
`s_{i,n−1} = s_{i,n} = s_{iP}/2` and `s_{n−1,n} = B(P,P)/2` are *derived*, not assumed. -/
def mandelstam (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) : ℕ → ℕ → K :=
  fun i j => 2 * B (endpointLegN K k P n i) (endpointLegN K k P n j)

omit [CharZero K] in
theorem endpointLegN_six (k : ℕ → V) (P : V) (i : ℕ) :
    endpointLegN K k P 6 i = DiskKernelRows.endpointLeg K (k 1) (k 2) (k 3) (k 4) P i := by
  rcases Nat.lt_or_ge i 7 with hi | hi
  · interval_cases i <;> simp [endpointLegN, DiskKernelRows.endpointLeg]
  · rw [DiskKernelRows.endpointLeg.eq_def]
    simp only [endpointLegN, if_neg (show ¬(1 ≤ i ∧ i ≤ 6 - 2) by omega),
      if_neg (show ¬(i = 6 - 1 ∨ i = 6) by omega)]
    split <;> first | rfl | omega

omit [CharZero K] in
/-- **The general-`n` dictionary at `n = 6` is B0a's `endpointMandelstam`.** -/
theorem mandelstam_six (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) :
    mandelstam B k P 6 = DiskKernelRows.endpointMandelstam B (k 1) (k 2) (k 3) (k 4) P := by
  funext i j
  simp only [mandelstam, DiskKernelRows.endpointMandelstam, endpointLegN_six]

/-! ### D. The disk source object (`eq:source-definition`, left side of `eq:alln-target`) -/

/-- **`eq:source-definition`.**  The canonical cubic disk source
`𝒮_n = 2 (K₃ C + (1/6) K₁ (P₂ C))` of `DiskKernelRows.diskSourceCanonical`, evaluated on the
general-`n` equal-split dictionary `mandelstam B k P n` and on the actual Cayley vector
`Cvec B k P n`.  The period matrix `P₂` is a parameter: rows are indexed by the domain word,
columns by the integrand word, both ranging over `DiskKernelRows.columns n`. -/
def diskSource (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (P2 : List ℕ → List ℕ → K) : K :=
  DiskKernelRows.diskSourceCanonical n (mandelstam B k P n) P2 (Cvec B k P n)

/-- The standard hard word `(1, 2, …, n−2)` as a list of labels. -/
def stdWord (n : ℕ) : List ℕ := (List.range (n - 2)).map (· + 1)

/-- Relabelled momenta.  `w = (w₁, …, w_{n−2})` is the image of the standard hard word
`(1, …, n−2)` under a **bijection `σ` of the label set `{1, …, n−2}`**, `wᵢ = σ i`; then
`relabel k w` is the momentum assignment `i ↦ k_{σ i}` on the hard labels (and `i ↦ kᵢ` on every
other label, which the source never reads).  Nothing forces `w` to be a bijection in the
definition; if it is not, `relabel k w` is still a well-formed momentum assignment but the word
is not a relabelling of the hard word. -/
def relabel (k : ℕ → V) (w : List ℕ) : ℕ → V := fun i =>
  if 1 ≤ i ∧ i ≤ w.length then k (w.getD (i - 1) i) else k i

omit [AddCommGroup V] in
/-- The identity relabelling is the identity. -/
theorem relabel_stdWord (k : ℕ → V) (n : ℕ) : relabel k (stdWord n) = k := by
  funext i
  simp only [relabel, stdWord, List.length_map, List.length_range]
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h
    have hlt : i - 1 < ((List.range (n - 2)).map (· + 1)).length := by
      simp only [List.length_map, List.length_range]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [List.getElem_map, List.getElem_range]
    congr 1
    omega
  · rfl

/-- **The hard word by relabelling** (the paper: "all other hard words follow by relabelling").
`diskSourceWord B k P n P2 w` is the canonical source of the hard word
`(k_{w₁}, …, k_{w_{n−2}})`; see `relabel` for the meaning of `w`, and `diskSourceWord_stdWord`
for the identity relabelling. -/
def diskSourceWord (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (P2 : List ℕ → List ℕ → K) (w : List ℕ) : K :=
  diskSource B (relabel k w) P n P2

omit [CharZero K] in
theorem diskSourceWord_stdWord (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (P2 : List ℕ → List ℕ → K) :
    diskSourceWord B k P n P2 (stdWord n) = diskSource B k P n P2 := by
  rw [diskSourceWord, relabel_stdWord]

/-! ### E. Theorem 1 as a proposition (`thm:generic-d`, `eq:alln-target`) — NOT proved -/

/-- The hard word of momenta `(k₁, …, k_{n−2})`, literally
`(List.range (n - 2)).map fun i => k (i + 1)`. -/
def hardWord (k : ℕ → V) (n : ℕ) : List V := (List.range (n - 2)).map fun i => k (i + 1)

/-- **The regularity hypothesis of Theorem 1, stated explicitly.**  The finite channel-norm
exclusion set covering the denominators of *both* sides of `eq:alln-target`:

* `left`: for every basis ordering `ρ ∈ DiskKernelRows.columns n`, every contiguous odd
  sub-block of length `3 ≤ l ≤ n − 3` of the amputated disk word `(1, ρ, n−1)`
  (`= (diskWord K k P ρ).dropLast`, the word whose `CayleyTrees.numer` is `Cvec B k P n ρ`) has
  nonzero channel norm;
* `right`: for each of the `n − 2` cyclic rotations of the hard word `(k₁, …, k_{n−2})`, every
  contiguous odd sub-block of length `3 ≤ l ≤ n − 4` has nonzero channel norm — these are the
  denominators of the Cayley currents `J(B_i)` hanging off the single source vertex in
  `ChiralAction.treeSum`.

Both families are finite and are stated as norms of *momenta only*: no hypothesis here
constrains the value, degree or regularity of either side of `eq:alln-target`. -/
def RegularChannels (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) : Prop :=
  (∀ r ∈ DiskKernelRows.columns n, RegularWord B (diskWord K k P r).dropLast) ∧
    (∀ j < n - 2, RegularWord B ((hardWord k n).rotate j))

/-- Paper v1.14 Theorem 1 (`thm:generic-d`, `eq:alln-target`) for a given general-`n` period
family `P2fam : (n : ℕ) → (List ℕ → List ℕ → K)`: for every even `n ≥ 6`, i.e.
`2m = n − 2 ≥ 4` hard pions (the paper's `m ≥ 2`), every null conserved configuration with
regular channels, the disk source equals the local chiral source.

**This is a STATEMENT ONLY; nothing in this module or its imports proves it.**  Only the
`n = 6` clause is established, by `theorem1Statement_six_of_P2six`.

Hypotheses, all of them kinematic: `B` is symmetric (the metric); the hard legs `1, …, n−2` and
the parent `P` are null; momentum conservation `∑_{i=1}^{n−2} kᵢ + P = 0` (all outgoing, so `P`
is minus the hard sum); and `RegularChannels B k P n`, the finite channel-norm exclusion set of
both sides documented above.

Note on `P2fam`: as literally stated, the family is fixed *before* the configuration `(k, P)` is
quantified, so a period matrix depending on the Mandelstam invariants must be supplied through
the kinematics-aware variant `Theorem1StatementOf` (see `theorem1StatementOf_of_forall`). -/
def Theorem1Statement (B : LinearMap.BilinForm K V) (P2fam : ℕ → List ℕ → List ℕ → K) : Prop :=
  ∀ n, 6 ≤ n → n % 2 = 0 → ∀ (k : ℕ → V) (P : V),
    (∀ v w, B v w = B w v) →
    (∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0) → B P P = 0 →
    (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0 →
    RegularChannels B k P n →
    diskSource B k P n (P2fam n) =
      ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1))

/-- The kinematics-aware form of `Theorem1Statement`, with the same range of `n` (even
`n ≥ 6`, i.e. `2m = n − 2 ≥ 4` hard pions, the paper's `m ≥ 2`): the period matrix is supplied
as a function `P2of n s` of the level `n` and of the Mandelstam table `s`, and is evaluated at
the equal-split table `mandelstam B k P n` of the configuration at hand.  This is the form a
general-`n` Berends–Giele period family satisfies.  **Not proved.** -/
def Theorem1StatementOf (B : LinearMap.BilinForm K V)
    (P2of : ℕ → (ℕ → ℕ → K) → List ℕ → List ℕ → K) : Prop :=
  ∀ n, 6 ≤ n → n % 2 = 0 → ∀ (k : ℕ → V) (P : V),
    (∀ v w, B v w = B w v) →
    (∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0) → B P P = 0 →
    (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0 →
    RegularChannels B k P n →
    diskSource B k P n (P2of n (mandelstam B k P n)) =
      ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1))

omit [CharZero K] in
/-- The two forms are related exactly as expected: the literal statement, for every
configuration-adapted family, gives the kinematics-aware statement. -/
theorem theorem1StatementOf_of_forall (B : LinearMap.BilinForm K V)
    (P2of : ℕ → (ℕ → ℕ → K) → List ℕ → List ℕ → K)
    (h : ∀ (k : ℕ → V) (P : V),
      Theorem1Statement B (fun n => P2of n (mandelstam B k P n))) :
    Theorem1StatementOf B P2of := fun n hn hpar k P hsymm hnull hP hcons hreg =>
  h k P n hn hpar k P hsymm hnull hP hcons hreg

/-! ### F. The local chiral source of a four-letter hard word -/

omit [AddCommGroup V] in
/-- A four-letter word has exactly one source cut: the four singleton blocks. -/
theorem srcSplits_four (a b c d : V) :
    ChiralAction.srcSplits [a, b, c, d] = [[[a], [b], [c], [d]]] := by
  simp [ChiralAction.srcSplits, CayleyTrees.splits]

omit [CharZero K] in
/-- `V_{φ,4}` on four block variables (`ChiralAction.Vphi_four` through `Vlist`). -/
theorem Vlist_four (x y z w : K) : ChiralAction.Vlist [x, y, z, w] = x * y * z * w / 12 := by
  show ChiralAction.Vphi 4 (fun i : Fin 4 => ([x, y, z, w] : List K).getD (i : ℕ) 0) = _
  rw [ChiralAction.Vphi_four]
  norm_num

/-- **The four-pion local chiral source.**  For a four-letter hard word the only source
partition is the four singleton blocks (`srcSplits_four`), every singleton current is `1`
(`CayleyTrees.curr_singleton`), each of the four rotations contributes
`(1/4) · V_{φ,4}(t₁,t₂,t₃,t₄)`, and `V_{φ,4}(t) = t₁t₂t₃t₄/12` (`ChiralAction.Vphi_four`, from
`oddGapSum` on `Fin 4`).  Hence `treeSum B P [k₁,k₂,k₃,k₄] = t₁t₂t₃t₄/12` with
`tᵢ = 2 B(kᵢ, P)`.  No kinematic hypothesis is needed: a four-letter word has no channel
denominator. -/
theorem treeSum_four (B : LinearMap.BilinForm K V) (P a b c d : V) :
    ChiralAction.treeSum B P [a, b, c, d] =
      2 * B a P * (2 * B b P) * (2 * B c P) * (2 * B d P) / 12 := by
  have hrange : List.range ([a, b, c, d] : List V).length = [0, 1, 2, 3] := rfl
  have hrot0 : ([a, b, c, d] : List V).rotate 0 = [a, b, c, d] := rfl
  have hrot1 : ([a, b, c, d] : List V).rotate 1 = [b, c, d, a] := rfl
  have hrot2 : ([a, b, c, d] : List V).rotate 2 = [c, d, a, b] := rfl
  have hrot3 : ([a, b, c, d] : List V).rotate 3 = [d, a, b, c] := rfl
  unfold ChiralAction.treeSum
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrot0, hrot1, hrot2,
    hrot3, srcSplits_four, List.prod_cons, List.prod_nil, CayleyTrees.curr_singleton,
    List.length_cons, List.length_nil, Vlist_four, ChiralAction.tBlock, CayleyTrees.total,
    mul_one, add_zero]
  field_simp
  ring

/-! ### G. The six-point instance (`eq:five-state-normalization` ⇔ `eq:alln-target` at `n = 6`) -/

/-- The mixed channel `B(k₃ + k₄ + P/2, k₃ + k₄ + P/2) = B(k₁,k₂) + B(k₃,k₄)` at the equal
split (the identity `h345eq` inside `CayleyEndpoint.ordered_equal_split`, reproved here so that
`RegularChannels` can be converted into the hypotheses of `recursive_vector_eq`). -/
theorem mixed_channel (B : LinearMap.BilinForm K V) (a b c d P : V)
    (hsymm : ∀ v w, B v w = B w v) (ha : B a a = 0) (hb : B b b = 0) (hc : B c c = 0)
    (hd : B d d = 0) (hP : B P P = 0) (hcons : a + b + c + d + P = 0) :
    B (c + d + (1 / 2 : K) • P) (c + d + (1 / 2 : K) • P) = B a b + B c d := by
  have hp : P = -(a + b + c + d) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hcons
  have s21 := hsymm b a; have s31 := hsymm c a; have s32 := hsymm c b
  have s41 := hsymm d a; have s42 := hsymm d b; have s43 := hsymm d c
  have hsum : B a b + B a c + B a d + B b c + B b d + B c d = 0 := by
    rw [hp] at hP
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      ha, hb, hc, hd, s21, s31, s32, s41, s42, s43] at hP
    linear_combination hP / 2
  rw [hp]
  simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul, ha, hb, hc, hd, s21, s31, s32, s41, s42, s43]
  linear_combination (-1 / 2 : K) * hsum

/-- **The six-point instance, core form.**  Under exactly the kinematic hypotheses of
`CayleyEndpoint.recursive_vector_eq`, and for any period table agreeing with
`DiskKernelRows.P2six` on the six basis columns, the disk source equals the local chiral
source. -/
theorem diskSource_six_eq_treeSum (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (P2f : List ℕ → List ℕ → K)
    (hP2 : ∀ i j : Fin 6, P2f (DiskKernelRows.colSix i) (DiskKernelRows.colSix j) =
      DiskKernelRows.P2six (mandelstam B k P 6) i j)
    (hsymm : ∀ v w, B v w = B w v)
    (h1 : B (k 1) (k 1) = 0) (h2 : B (k 2) (k 2) = 0) (h3 : B (k 3) (k 3) = 0)
    (h4 : B (k 4) (k 4) = 0) (hP : B P P = 0)
    (hcons : k 1 + k 2 + k 3 + k 4 + P = 0)
    (hc1 : B (k 2 + k 3 + k 4) (k 2 + k 3 + k 4) ≠ 0)
    (hc2 : B (k 1 + k 3 + k 4) (k 1 + k 3 + k 4) ≠ 0)
    (hc3 : B (k 1 + k 2 + k 4) (k 1 + k 2 + k 4) ≠ 0)
    (hc4 : B (k 1 + k 2 + k 3) (k 1 + k 2 + k 3) ≠ 0)
    (hm0 : B (k 1) (k 2) + B (k 3) (k 4) ≠ 0)
    (hm1 : B (k 1) (k 3) + B (k 2) (k 4) ≠ 0)
    (hm2 : B (k 1) (k 4) + B (k 2) (k 3) ≠ 0) :
    diskSource B k P 6 P2f = ChiralAction.treeSum B P [k 1, k 2, k 3, k 4] := by
  rw [diskSource, DiskKernelRows.diskSourceCanonical_six]
  simp only [Cvec_six, hP2]
  rw [mandelstam_six, treeSum_four,
    DiskKernelRows.six_point_source B (k 1) (k 2) (k 3) (k 4) P hsymm h1 h2 h3 h4 hP hcons
      hc1 hc2 hc3 hc4 hm0 hm1 hm2]
  ring

/-- **`theorem1_six`** — the `n = 6` instance of `eq:alln-target` with the published six-point
period matrix, under exactly the kinematic hypotheses of
`YMEYM.CayleyEndpoint.recursive_vector_eq`: symmetry of `B`, the four hard legs and the parent
null, momentum conservation `k₁+k₂+k₃+k₄+P = 0`, the four three-hard-leg channels
`s_{234}, s_{134}, s_{124}, s_{123}` and the three mixed channels
`s₁₂+s₃₄, s₁₃+s₂₄, s₁₄+s₂₃` nonzero. -/
theorem theorem1_six (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v)
    (h1 : B (k 1) (k 1) = 0) (h2 : B (k 2) (k 2) = 0) (h3 : B (k 3) (k 3) = 0)
    (h4 : B (k 4) (k 4) = 0) (hP : B P P = 0)
    (hcons : k 1 + k 2 + k 3 + k 4 + P = 0)
    (hc1 : B (k 2 + k 3 + k 4) (k 2 + k 3 + k 4) ≠ 0)
    (hc2 : B (k 1 + k 3 + k 4) (k 1 + k 3 + k 4) ≠ 0)
    (hc3 : B (k 1 + k 2 + k 4) (k 1 + k 2 + k 4) ≠ 0)
    (hc4 : B (k 1 + k 2 + k 3) (k 1 + k 2 + k 3) ≠ 0)
    (hm0 : B (k 1) (k 2) + B (k 3) (k 4) ≠ 0)
    (hm1 : B (k 1) (k 3) + B (k 2) (k 4) ≠ 0)
    (hm2 : B (k 1) (k 4) + B (k 2) (k 3) ≠ 0) :
    diskSource B k P 6 (fun r r' => DiskKernelRows.P2six
        (DiskKernelRows.endpointMandelstam B (k 1) (k 2) (k 3) (k 4) P)
        (DiskKernelRows.idxSix r) (DiskKernelRows.idxSix r'))
      = ChiralAction.treeSum B P [k 1, k 2, k 3, k 4] :=
  diskSource_six_eq_treeSum B k P _
    (fun i j => by rw [DiskKernelRows.idxSix_colSix, DiskKernelRows.idxSix_colSix, mandelstam_six])
    hsymm h1 h2 h3 h4 hP hcons hc1 hc2 hc3 hc4 hm0 hm1 hm2

/-- **The `n = 6` clause of `Theorem1Statement`** holds for every period family whose value at
`n = 6` agrees with `DiskKernelRows.P2six` on the six basis columns.  The hypotheses are
*literally* the `n = 6` instance of the body of `Theorem1Statement` (plus that agreement), so a
general-`n` Berends–Giele period family proved to satisfy
`P2BG 6 s (colSix i) (colSix j) = P2six s i j` plugs in directly at `s = mandelstam B k P 6`.

In particular this verifies that the regularity clause `RegularChannels` is strong enough at
`n = 6`: the seven channel exclusions of `CayleyEndpoint.recursive_vector_eq` are *derived* from
it here (through `three_channels_of_regular` and `mixed_channel`), not assumed. -/
theorem theorem1Statement_six_of_P2six (B : LinearMap.BilinForm K V)
    (P2fam : ℕ → List ℕ → List ℕ → K) (k : ℕ → V) (P : V)
    (hP2 : ∀ i j : Fin 6, P2fam 6 (DiskKernelRows.colSix i) (DiskKernelRows.colSix j) =
      DiskKernelRows.P2six (mandelstam B k P 6) i j)
    (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ 6 - 2 → B (k i) (k i) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (6 - 2), k i) + P = 0)
    (hreg : RegularChannels B k P 6) :
    diskSource B k P 6 (P2fam 6) =
      ChiralAction.treeSum B P ((List.range (6 - 2)).map fun i => k (i + 1)) := by
  -- conservation in list form
  have hc : k 1 + k 2 + k 3 + k 4 + P = 0 := by
    rw [show Finset.Icc 1 (6 - 2) = ({1, 2, 3, 4} : Finset ℕ) from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hcons
    rw [show k 1 + k 2 + k 3 + k 4 + P = k 1 + (k 2 + (k 3 + k 4)) + P from by abel]
    exact hcons
  have h1 : B (k 1) (k 1) = 0 := hnull 1 (by norm_num) (by norm_num)
  have h2 : B (k 2) (k 2) = 0 := hnull 2 (by norm_num) (by norm_num)
  have h3 : B (k 3) (k 3) = 0 := hnull 3 (by norm_num) (by norm_num)
  have h4 : B (k 4) (k 4) = 0 := hnull 4 (by norm_num) (by norm_num)
  -- the six amputated disk words
  have hcol : ∀ r ∈ DiskKernelRows.columns 6, RegularWord B (diskWord K k P r).dropLast := hreg.1
  have hmem : ∀ r ∈ [[2, 3, 4], [3, 2, 4], [3, 4, 2], [2, 4, 3], [4, 2, 3], [4, 3, 2]],
      r ∈ DiskKernelRows.columns 6 := by
    rw [DiskKernelRows.columns_six]; exact fun r hr => hr
  have w234 := three_channels_of_regular B (k 1) (k 2) (k 3) (k 4) ((1 / 2 : K) • P)
    (hcol [2, 3, 4] (hmem _ (by simp)))
  have w324 := three_channels_of_regular B (k 1) (k 3) (k 2) (k 4) ((1 / 2 : K) • P)
    (hcol [3, 2, 4] (hmem _ (by simp)))
  have w342 := three_channels_of_regular B (k 1) (k 3) (k 4) (k 2) ((1 / 2 : K) • P)
    (hcol [3, 4, 2] (hmem _ (by simp)))
  have w243 := three_channels_of_regular B (k 1) (k 2) (k 4) (k 3) ((1 / 2 : K) • P)
    (hcol [2, 4, 3] (hmem _ (by simp)))
  have w423 := three_channels_of_regular B (k 1) (k 4) (k 2) (k 3) ((1 / 2 : K) • P)
    (hcol [4, 2, 3] (hmem _ (by simp)))
  -- the four three-hard-leg channels
  have hc4' : B (k 1 + k 2 + k 3) (k 1 + k 2 + k 3) ≠ 0 := w234.1
  have hc1' : B (k 2 + k 3 + k 4) (k 2 + k 3 + k 4) ≠ 0 := w234.2.1
  have hc2' : B (k 1 + k 3 + k 4) (k 1 + k 3 + k 4) ≠ 0 := w342.1
  have hc3' : B (k 1 + k 2 + k 4) (k 1 + k 2 + k 4) ≠ 0 := w243.1
  -- the three mixed channels
  have hm0' : B (k 1) (k 2) + B (k 3) (k 4) ≠ 0 := by
    rw [← mixed_channel B (k 1) (k 2) (k 3) (k 4) P hsymm h1 h2 h3 h4 hP hc]
    exact w234.2.2
  have hm1' : B (k 1) (k 3) + B (k 2) (k 4) ≠ 0 := by
    rw [← mixed_channel B (k 1) (k 3) (k 2) (k 4) P hsymm h1 h3 h2 h4 hP
      (by rw [show k 1 + k 3 + k 2 + k 4 + P = k 1 + k 2 + k 3 + k 4 + P from by abel]; exact hc)]
    exact w324.2.2
  have hm2' : B (k 1) (k 4) + B (k 2) (k 3) ≠ 0 := by
    rw [← mixed_channel B (k 1) (k 4) (k 2) (k 3) P hsymm h1 h4 h2 h3 hP
      (by rw [show k 1 + k 4 + k 2 + k 3 + P = k 1 + k 2 + k 3 + k 4 + P from by abel]; exact hc)]
    exact w423.2.2
  rw [show ((List.range (6 - 2)).map fun i => k (i + 1)) = [k 1, k 2, k 3, k 4] from rfl]
  exact diskSource_six_eq_treeSum B k P (P2fam 6) hP2 hsymm h1 h2 h3 h4 hP hc
    hc1' hc2' hc3' hc4' hm0' hm1' hm2'

end

end YMEYM.DiskSource
