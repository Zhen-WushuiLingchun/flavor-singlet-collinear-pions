/-
# The off-shell one-leg row identity `R1` for the actual Cayley current

For the ordered Cayley generator of `YMEYM.CayleyTrees` we study, for a word
`S = (x₁, …, x_m)` of *hard* letters and one extra letter `a`, the row-weighted sum

```
rowSumNumer B S a  =  Σ_{i=1}^{m} (-1)^{m+i} · (2 B xᵢ a) · Σ_{r ∈ orderings(S,i)} numer B (r ++ [a])
```

where `orderings(S,i)` shuffles the letters before `xᵢ` (in order) with the letters after `xᵢ`
(in reversed order) and appends `xᵢ`.  This is the Kleiss–Kuijf transform of the fundamental BCJ
relation in the row form of the disk master kernel `K₁` (`YMEYM.DiskKernelRows.K1row`), and it is
the key lemma of the all-multiplicity proof of `B^[0] = 0`.  The root is **off shell**: no
momentum conservation is used, only nullness of the letters.

## Contents

* `cuts`, `cutsNE`, `cuts1` – the three list-decomposition enumerators
  (`l = c ++ v`, the same with `v ≠ []`, and `l = A ++ x :: C`), with their exact membership
  characterisations.
* `evenSplits` – ordered partitions into an *even* number `≥ 2` of nonempty odd blocks, defined
  from `CayleyTrees.splits` exactly as `CayleyTrees.oddSplits` is.
* `numer_append_eq` – the **master decomposition**: `numer B (u ++ [a])` expanded by the block
  containing the last letter `a`.  The block is `v ++ [a]` for a suffix `v` of `u`, and what is
  left of the partition is an even split of the complementary prefix.
* `E0` – for an even word `W` of null letters with regular sub-intervals,
  `Σ_{q ∈ evenSplits W} (-1)^{|q|/2} B(oddSum q)(oddSum q) ∏ curr q = 0`; proved from the frozen
  single-soft theorem `CayleySingleSoft.numer_soft_even` applied to `W ++ [0]`.
* `sum_cuts_shuffles` – a suffix of a shuffle is a shuffle of suffixes (in summed form).
* `rowSumNumer_eq_zero` – the main theorem, modulo the single open sub-lemma stated as the
  explicit hypothesis `CrossTermVanishes` (see below).
* `rowSumNumer_eq_K1row_form` – the dictionary to the literal `K₁`-row weights of
  `YMEYM.DiskKernelRows` (`hardLabels`, `orderings`, `eta`).

## The one open sub-lemma

`CrossTermVanishes B S a` is the statement `Σ_i (-1)^{m+i} (B xᵢ a) · B a (Y_i) = 0` with
`Y_i` the vector `Σ_{r ∈ orderings(S,i)} Σ_{p ∈ evenSplits r} (-1)^{|p|/2} (∏ curr p) • oddSum p`.
It is *not* proved here in general (it is verified by exact computer algebra at `|S| = 2,4,6,8`);
it appears as a named hypothesis of `rowSumNumer_eq_zero` and is *only* used for the cross term of
the singleton `a`-block.  It is proved here unconditionally for `|S| = 2`
(`crossTermVanishes_two`).
-/
import Mathlib.Tactic
import YMEYM.CayleySingleSoft
import YMEYM.DiskKernelRows

set_option autoImplicit false

namespace YMEYM.CayleyRowIdentity

open YMEYM.CayleyTrees YMEYM.CayleySingleSoft YMEYM.DiskKernelRows

/-! ### A. List decompositions -/

section Cuts

variable {α β : Type*}

/-- All cuts `l = c ++ v`, ordered by increasing length of the prefix `c`. -/
def cuts : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: l => ([], x :: l) :: (cuts l).map fun cv => (x :: cv.1, cv.2)

/-- The cuts `l = c ++ v` with `v ≠ []`. -/
def cutsNE : List α → List (List α × List α)
  | [] => []
  | x :: l => ([], x :: l) :: (cutsNE l).map fun cv => (x :: cv.1, cv.2)

/-- All decompositions `l = A ++ x :: C`. -/
def cuts1 : List α → List (List α × α × List α)
  | [] => []
  | x :: l => ([], x, l) :: (cuts1 l).map fun t => (x :: t.1, t.2.1, t.2.2)

theorem cuts_nil : cuts ([] : List α) = [([], [])] := rfl

theorem cuts_cons (x : α) (l : List α) :
    cuts (x :: l) = ([], x :: l) :: (cuts l).map fun cv => (x :: cv.1, cv.2) := rfl

theorem cutsNE_nil : cutsNE ([] : List α) = [] := rfl

theorem cutsNE_cons (x : α) (l : List α) :
    cutsNE (x :: l) = ([], x :: l) :: (cutsNE l).map fun cv => (x :: cv.1, cv.2) := rfl

theorem cuts1_nil : cuts1 ([] : List α) = [] := rfl

theorem cuts1_cons (x : α) (l : List α) :
    cuts1 (x :: l) = ([], x, l) :: (cuts1 l).map fun t => (x :: t.1, t.2.1, t.2.2) := rfl

/-- **Exact semantics of `cuts`.** -/
theorem mem_cuts {l : List α} {cv : List α × List α} : cv ∈ cuts l ↔ cv.1 ++ cv.2 = l := by
  induction l generalizing cv with
  | nil =>
    simp only [cuts_nil, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · intro h
      obtain ⟨c, v⟩ := cv
      simp only [List.append_eq_nil_iff] at h
      simp [h.1, h.2]
  | cons x l ih =>
    simp only [cuts_cons, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨cw, hcw, rfl⟩)
      · simp
      · simp only []
        rw [List.cons_append, ih.mp hcw]
    · intro h
      obtain ⟨c, v⟩ := cv
      cases c with
      | nil => left; simp at h ⊢; exact h
      | cons y c =>
        right
        refine ⟨(c, v), ih.mpr ?_, ?_⟩
        · simp only [List.cons_append, List.cons.injEq] at h
          exact h.2
        · simp only [List.cons_append, List.cons.injEq] at h
          simp [h.1]

/-- **Exact semantics of `cutsNE`.** -/
theorem mem_cutsNE {l : List α} {cv : List α × List α} :
    cv ∈ cutsNE l ↔ cv.1 ++ cv.2 = l ∧ cv.2 ≠ [] := by
  induction l generalizing cv with
  | nil =>
    simp only [cutsNE_nil, List.not_mem_nil, false_iff, not_and]
    intro h
    obtain ⟨c, v⟩ := cv
    simp only [List.append_eq_nil_iff] at h
    simp [h.2]
  | cons x l ih =>
    simp only [cutsNE_cons, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨cw, hcw, rfl⟩)
      · simp
      · obtain ⟨h1, h2⟩ := ih.mp hcw
        refine ⟨?_, h2⟩
        simp only []
        rw [List.cons_append, h1]
    · rintro ⟨h, hne⟩
      obtain ⟨c, v⟩ := cv
      cases c with
      | nil => left; simp at h ⊢; exact h
      | cons y c =>
        right
        simp only [List.cons_append, List.cons.injEq] at h
        exact ⟨(c, v), ih.mpr ⟨h.2, hne⟩, by simp [h.1]⟩

/-- **Exact semantics of `cuts1`.** -/
theorem mem_cuts1 {l : List α} {t : List α × α × List α} :
    t ∈ cuts1 l ↔ t.1 ++ t.2.1 :: t.2.2 = l := by
  induction l generalizing t with
  | nil =>
    simp only [cuts1_nil, List.not_mem_nil, false_iff]
    intro h
    obtain ⟨A, y, C⟩ := t
    simp at h
  | cons x l ih =>
    simp only [cuts1_cons, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · simp
      · simp only []
        rw [List.cons_append, ih.mp hu]
    · intro h
      obtain ⟨A, y, C⟩ := t
      cases A with
      | nil => left; simp at h ⊢; tauto
      | cons z A =>
        right
        simp only [List.cons_append, List.cons.injEq] at h
        exact ⟨(A, y, C), ih.mpr h.2, by simp [h.1]⟩

/-- `cuts` is `cutsNE` plus the trivial cut at the end. -/
theorem cuts_eq_cutsNE_concat (l : List α) : cuts l = cutsNE l ++ [(l, [])] := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [cuts_cons, cutsNE_cons, ih, List.map_append]; simp

/-- Cutting a list with one more letter at the end. -/
theorem cuts_concat (l : List α) (x : α) :
    cuts (l ++ [x]) = ((cuts l).map fun cv => (cv.1, cv.2 ++ [x])) ++ [(l ++ [x], [])] := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [List.cons_append, cuts_cons, ih, cuts_cons]
    simp [Function.comp_def]

/-- The nonempty-suffix cuts of `w ++ [x]` are exactly the cuts of `w` with `x` appended. -/
theorem cutsNE_concat (w : List α) (x : α) :
    cutsNE (w ++ [x]) = (cuts w).map fun cv => (cv.1, cv.2 ++ [x]) := by
  have h : cutsNE (w ++ [x]) ++ [(w ++ [x], [])]
      = ((cuts w).map fun cv => (cv.1, cv.2 ++ [x])) ++ [(w ++ [x], [])] := by
    rw [← cuts_eq_cutsNE_concat, cuts_concat]
  exact List.append_cancel_right h

theorem nodup_cuts (l : List α) : (cuts l).Nodup := by
  induction l with
  | nil => simp [cuts_nil]
  | cons x l ih =>
    rw [cuts_cons, List.nodup_cons]
    refine ⟨?_, ih.map ?_⟩
    · simp only [List.mem_map, not_exists, not_and]
      rintro ⟨c, v⟩ - h
      simp at h
    · rintro ⟨c, v⟩ ⟨c', v'⟩ hab
      simp only [Prod.mk.injEq, List.cons.injEq, true_and] at hab
      rw [hab.1, hab.2]

theorem nodup_cuts1 (l : List α) : (cuts1 l).Nodup := by
  induction l with
  | nil => simp [cuts1_nil]
  | cons x l ih =>
    rw [cuts1_cons, List.nodup_cons]
    refine ⟨?_, ih.map ?_⟩
    · simp only [List.mem_map, not_exists, not_and]
      rintro ⟨A, y, C⟩ - h
      simp at h
    · rintro ⟨A, y, C⟩ ⟨A', y', C'⟩ hab
      simp only [Prod.mk.injEq, List.cons.injEq, true_and] at hab
      rw [hab.1, hab.2.1, hab.2.2]

theorem cuts_map (f : α → β) (l : List α) :
    cuts (l.map f) = (cuts l).map fun cv => (cv.1.map f, cv.2.map f) := by
  induction l with
  | nil => simp [cuts_nil]
  | cons x l ih => rw [List.map_cons, cuts_cons, cuts_cons, ih, List.map_map]; simp [Function.comp_def]

theorem cuts1_map (f : α → β) (l : List α) :
    cuts1 (l.map f) = (cuts1 l).map fun t => (t.1.map f, f t.2.1, t.2.2.map f) := by
  induction l with
  | nil => simp [cuts1_nil]
  | cons x l ih =>
    rw [List.map_cons, cuts1_cons, cuts1_cons, ih, List.map_map]
    simp [Function.comp_def]

end Cuts

/-! ### B. Sums over the decomposition enumerators -/

section CutSums

variable {α β : Type*} {M : Type*} [AddCommMonoid M]

theorem sum_map_flatMap (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih]

/-- Reversing a list mirrors its cuts. -/
theorem sum_cuts_reverse : ∀ (l : List α) (F : List α × List α → M),
    ((cuts l.reverse).map F).sum = ((cuts l).map fun cv => F (cv.2.reverse, cv.1.reverse)).sum := by
  intro l
  induction l with
  | nil => intro F; simp [cuts_nil]
  | cons x l ih =>
    intro F
    rw [List.reverse_cons, cuts_concat, List.map_append, List.sum_append, List.map_map]
    simp only [Function.comp_def]
    rw [ih fun cv => F (cv.1, cv.2 ++ [x])]
    simp only [cuts_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      List.reverse_cons, List.reverse_nil, List.map_nil, List.sum_nil, add_zero]
    rw [add_comm]

end CutSums

/-! ### C. Even splits -/

section EvenSplits

variable {α : Type*}

/-- Ordered partitions of a word into an **even** number `≥ 2` of nonempty blocks of odd length:
the companion of `CayleyTrees.oddSplits`, defined from `CayleyTrees.splits` in the same way. -/
def evenSplits (w : List α) : List (List (List α)) :=
  (splits w).filter fun p => p.length % 2 = 0 && 2 ≤ p.length && p.all fun b => b.length % 2 = 1

/-- **Exact semantics of `evenSplits`.** -/
theorem mem_evenSplits_iff {w : List α} {p : List (List α)} :
    p ∈ evenSplits w ↔
      p.flatten = w ∧ (∀ b ∈ p, b ≠ []) ∧ p.length % 2 = 0 ∧ 2 ≤ p.length ∧
        ∀ b ∈ p, b.length % 2 = 1 := by
  simp only [evenSplits, List.mem_filter, mem_splits_iff, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  tauto

theorem nodup_evenSplits (w : List α) : (evenSplits w).Nodup := (nodup_splits w).filter _

theorem evenSplits_nil : evenSplits ([] : List α) = [] := rfl

/-- A sum of an even number of odd block lengths is even. -/
theorem length_mod_two_of_odd_blocks : ∀ (q : List (List α)), (∀ b ∈ q, b.length % 2 = 1) →
    (q.map List.length).sum % 2 = q.length % 2
  | [], _ => by simp
  | c :: cs, hq => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hc := hq c (List.mem_cons_self ..)
    have := length_mod_two_of_odd_blocks cs fun b hb => hq b (List.mem_cons_of_mem _ hb)
    omega

/-- A word admitting an even split has even length. -/
theorem length_even_of_mem_evenSplits {w : List α} {p : List (List α)} (hp : p ∈ evenSplits w) :
    w.length % 2 = 0 := by
  obtain ⟨hf, -, hlen, -, hodd⟩ := mem_evenSplits_iff.mp hp
  have h1 : w.length = (p.map List.length).sum := by rw [← hf, List.length_flatten]
  have h2 := length_mod_two_of_odd_blocks p hodd
  omega

end EvenSplits

/-! ### D. Shuffles: relabelling, and the cut/shuffle factorisation -/

section Shuffle

variable {α β : Type*} {M : Type*} [AddCommMonoid M]

theorem sum_map_add (l : List α) (f g : α → M) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

/-- `shuffles` commutes with relabelling. -/
theorem shuffles_map (f : α → β) : ∀ (xs ys : List α),
    shuffles (xs.map f) (ys.map f) = (shuffles xs ys).map (List.map f) := by
  intro xs
  induction xs with
  | nil => intro ys; simp
  | cons x xs ih =>
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih2 =>
      show shuffles (f x :: xs.map f) (f y :: ys.map f) = _
      rw [shuffles_cons_cons]
      have h1 : shuffles (xs.map f) (f y :: ys.map f)
          = (shuffles xs (y :: ys)).map (List.map f) := ih (y :: ys)
      have h2 : shuffles (f x :: xs.map f) (ys.map f)
          = (shuffles (x :: xs) ys).map (List.map f) := ih2
      rw [h1, h2, shuffles_cons_cons, List.map_append, List.map_map, List.map_map,
        List.map_map, List.map_map]
      simp [Function.comp_def]

/-- The sum of `F` over all cuts of a word. -/
def cutSum (F : List α → List α → M) (w : List α) : M :=
  ((cuts w).map fun cv => F cv.1 cv.2).sum

/-- The sum of `F` over a pair of shuffles. -/
def shPair (F : List α → List α → M) (A₁ A₂ D₁ D₂ : List α) : M :=
  ((shuffles A₁ D₁).map fun c => ((shuffles A₂ D₂).map fun v => F c v).sum).sum

/-- The inner sum of `rhsSum`: cuts of the second list, at a fixed cut of the first. -/
def innerSum (F : List α → List α → M) (A₁ A₂ D : List α) : M :=
  ((cuts D).map fun dc => shPair F A₁ A₂ dc.1 dc.2).sum

/-- Left-hand side of the cut/shuffle factorisation: cuts of the shuffles. -/
def lhsSum (F : List α → List α → M) (A D : List α) : M :=
  ((shuffles A D).map fun w => cutSum F w).sum

/-- Right-hand side of the cut/shuffle factorisation: shuffles of the cuts. -/
def rhsSum (F : List α → List α → M) (A D : List α) : M :=
  ((cuts A).map fun ac => innerSum F ac.1 ac.2 D).sum

theorem cutSum_cons (F : List α → List α → M) (x : α) (w : List α) :
    cutSum F (x :: w) = F [] (x :: w) + cutSum (fun c v => F (x :: c) v) w := by
  simp [cutSum, cuts_cons, List.map_map, Function.comp_def]

theorem shPair_nil_left (F : List α → List α → M) (A₂ D₁ D₂ : List α) :
    shPair F [] A₂ D₁ D₂ = ((shuffles A₂ D₂).map fun v => F D₁ v).sum := by
  simp [shPair]

theorem shPair_nil_mid (F : List α → List α → M) (A₁ A₂ D₂ : List α) :
    shPair F A₁ A₂ [] D₂ = ((shuffles A₂ D₂).map fun v => F A₁ v).sum := by
  simp [shPair]

theorem shPair_cons_cons (F : List α → List α → M) (x : α) (a₁ A₂ : List α)
    (y : α) (d₁ D₂ : List α) :
    shPair F (x :: a₁) A₂ (y :: d₁) D₂
      = shPair (fun c v => F (x :: c) v) a₁ A₂ (y :: d₁) D₂
        + shPair (fun c v => F (y :: c) v) (x :: a₁) A₂ d₁ D₂ := by
  simp [shPair, shuffles_cons_cons, List.map_map, Function.comp_def]

theorem innerSum_cons (F : List α → List α → M) (A₁ A₂ : List α) (y : α) (ys : List α) :
    innerSum F A₁ A₂ (y :: ys)
      = shPair F A₁ A₂ [] (y :: ys)
        + ((cuts ys).map fun dc => shPair F A₁ A₂ (y :: dc.1) dc.2).sum := by
  simp [innerSum, cuts_cons, List.map_map, Function.comp_def]

theorem innerSum_nil_cons (F : List α → List α → M) (x : α) (xs : List α) (y : α) (ys : List α) :
    innerSum F [] (x :: xs) (y :: ys)
      = ((shuffles (x :: xs) (y :: ys)).map fun w => F [] w).sum
        + innerSum (fun c v => F (y :: c) v) [] (x :: xs) ys := by
  rw [innerSum_cons, shPair_nil_mid, innerSum]
  have key : ∀ dc : List α × List α,
      shPair F [] (x :: xs) (y :: dc.1) dc.2
        = shPair (fun c v => F (y :: c) v) [] (x :: xs) dc.1 dc.2 := by
    intro dc
    rw [shPair_nil_left, shPair_nil_left]
  simp only [key]

theorem innerSum_cons_left (F : List α → List α → M) (x : α) (a₁ A₂ : List α)
    (y : α) (ys : List α) :
    innerSum F (x :: a₁) A₂ (y :: ys)
      = innerSum (fun c v => F (x :: c) v) a₁ A₂ (y :: ys)
        + innerSum (fun c v => F (y :: c) v) (x :: a₁) A₂ ys := by
  rw [innerSum_cons, innerSum_cons, innerSum]
  rw [shPair_nil_mid, shPair_nil_mid]
  have hsplit : ((cuts ys).map fun dc => shPair F (x :: a₁) A₂ (y :: dc.1) dc.2).sum
      = ((cuts ys).map fun dc =>
            shPair (fun c v => F (x :: c) v) a₁ A₂ (y :: dc.1) dc.2
              + shPair (fun c v => F (y :: c) v) (x :: a₁) A₂ dc.1 dc.2).sum := by
    congr 1
    exact List.map_congr_left fun dc _ => shPair_cons_cons F x a₁ A₂ y dc.1 dc.2
  rw [hsplit, sum_map_add]
  abel

theorem rhsSum_cons_left (F : List α → List α → M) (x : α) (xs D : List α) :
    rhsSum F (x :: xs) D
      = innerSum F [] (x :: xs) D
        + ((cuts xs).map fun ac => innerSum F (x :: ac.1) ac.2 D).sum := by
  simp [rhsSum, cuts_cons, List.map_map, Function.comp_def]

theorem lhsSum_nil_left (F : List α → List α → M) (D : List α) :
    lhsSum F [] D = cutSum F D := by simp [lhsSum]

theorem lhsSum_nil_right (F : List α → List α → M) (A : List α) :
    lhsSum F A [] = cutSum F A := by simp [lhsSum]

theorem rhsSum_nil_left (F : List α → List α → M) (D : List α) :
    rhsSum F [] D = cutSum F D := by
  simp [rhsSum, cuts_nil, innerSum, shPair, cutSum]

theorem rhsSum_nil_right (F : List α → List α → M) (A : List α) :
    rhsSum F A [] = cutSum F A := by
  simp [rhsSum, cuts_nil, innerSum, shPair, cutSum]

theorem lhsSum_cons_cons (F : List α → List α → M) (x : α) (xs : List α) (y : α) (ys : List α) :
    lhsSum F (x :: xs) (y :: ys)
      = ((shuffles (x :: xs) (y :: ys)).map fun w => F [] w).sum
        + lhsSum (fun c v => F (x :: c) v) xs (y :: ys)
        + lhsSum (fun c v => F (y :: c) v) (x :: xs) ys := by
  rw [lhsSum, lhsSum, lhsSum, shuffles_cons_cons]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, cutSum_cons]
  rw [sum_map_add, sum_map_add]
  abel

theorem rhsSum_cons_cons (F : List α → List α → M) (x : α) (xs : List α) (y : α) (ys : List α) :
    rhsSum F (x :: xs) (y :: ys)
      = ((shuffles (x :: xs) (y :: ys)).map fun w => F [] w).sum
        + rhsSum (fun c v => F (x :: c) v) xs (y :: ys)
        + rhsSum (fun c v => F (y :: c) v) (x :: xs) ys := by
  rw [rhsSum_cons_left, innerSum_nil_cons, rhsSum_cons_left (x := x) (xs := xs) (D := ys)]
  have hsplit : ((cuts xs).map fun ac => innerSum F (x :: ac.1) ac.2 (y :: ys)).sum
      = ((cuts xs).map fun ac =>
            innerSum (fun c v => F (x :: c) v) ac.1 ac.2 (y :: ys)
              + innerSum (fun c v => F (y :: c) v) (x :: ac.1) ac.2 ys).sum := by
    congr 1
    exact List.map_congr_left fun ac _ => innerSum_cons_left F x ac.1 ac.2 y ys
  rw [hsplit, sum_map_add, rhsSum]
  abel

/-- **Cut/shuffle factorisation.**  Splitting each shuffle of `A` with `D` into a prefix and a
suffix is the same as splitting `A` and `D` and shuffling the two halves separately. -/
theorem lhsSum_eq_rhsSum : ∀ (A D : List α) (F : List α → List α → M),
    lhsSum F A D = rhsSum F A D := by
  intro A
  induction A with
  | nil => intro D F; rw [lhsSum_nil_left, rhsSum_nil_left]
  | cons x xs ihA =>
    intro D
    induction D with
    | nil => intro F; rw [lhsSum_nil_right, rhsSum_nil_right]
    | cons y ys ihD =>
      intro F
      rw [lhsSum_cons_cons, rhsSum_cons_cons, ihA, ihD]

end Shuffle

/-! ### E. The odd partitions grouped by the block containing the last letter -/

section LastBlock

variable {α : Type*}

/-- The odd partitions of `u ++ [a]`, enumerated by the block containing `a`: that block is
`v ++ [a]` for a suffix `v` of `u` of even length, and what is left is an even split of the
complementary prefix. -/
def lastBlocks (u : List α) (a : α) : List (List (List α)) :=
  (cuts u).flatMap fun cv =>
    if cv.2.length % 2 = 0 then (evenSplits cv.1).map fun q => q ++ [cv.2 ++ [a]] else []

theorem mem_lastBlocks {u : List α} {a : α} {p : List (List α)} :
    p ∈ lastBlocks u a ↔ ∃ c v : List α, c ++ v = u ∧ v.length % 2 = 0 ∧
      ∃ q ∈ evenSplits c, p = q ++ [v ++ [a]] := by
  simp only [lastBlocks, List.mem_flatMap]
  constructor
  · rintro ⟨cv, hcv, hp⟩
    by_cases h : cv.2.length % 2 = 0
    · rw [if_pos h] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨cv.1, cv.2, mem_cuts.mp hcv, h, q, hq, rfl⟩
    · rw [if_neg h] at hp
      simp at hp
  · rintro ⟨c, v, hcv, hv, q, hq, rfl⟩
    refine ⟨(c, v), mem_cuts.mpr hcv, ?_⟩
    rw [if_pos hv]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩

theorem nodup_lastBlocks (u : List α) (a : α) : (lastBlocks u a).Nodup := by
  have key : ∀ (dw : List α × List α), ∀ p ∈ (if dw.2.length % 2 = 0 then
      (evenSplits dw.1).map (fun q => q ++ [dw.2 ++ [a]]) else []),
      ∃ q, p = q ++ [dw.2 ++ [a]] := by
    intro dw p hdw
    by_cases h : dw.2.length % 2 = 0
    · rw [if_pos h] at hdw
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hdw
      exact ⟨q, rfl⟩
    · rw [if_neg h] at hdw
      simp at hdw
  rw [lastBlocks, List.nodup_flatMap]
  constructor
  · intro cv _
    by_cases h : cv.2.length % 2 = 0
    · rw [if_pos h]
      exact (nodup_evenSplits cv.1).map fun q q' hqq => List.append_cancel_right hqq
    · rw [if_neg h]
      exact List.nodup_nil
  · refine (nodup_cuts u).pairwise_of_forall_ne ?_
    rintro ⟨c, v⟩ hcv ⟨c', v'⟩ hcv' hne
    simp only [Function.onFun]
    intro p hp hp'
    obtain ⟨q, hq⟩ := key (c, v) p hp
    obtain ⟨q', hq'⟩ := key (c', v') p hp'
    refine hne ?_
    have he : q ++ [v ++ [a]] = q' ++ [v' ++ [a]] := hq.symm.trans hq'
    have hrev := congrArg List.reverse he
    rw [List.reverse_append, List.reverse_append] at hrev
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq] at hrev
    have h2 : v = v' := List.append_cancel_right hrev.1
    have h1 : c = c' := by
      have hu : c ++ v = c' ++ v' := (mem_cuts.mp hcv).trans (mem_cuts.mp hcv').symm
      rw [h2] at hu
      exact List.append_cancel_right hu
    rw [h1, h2]

/-- **The enumeration is exact:** `lastBlocks u a` is a permutation of `oddSplits (u ++ [a])`. -/
theorem perm_lastBlocks (u : List α) (a : α) :
    (lastBlocks u a).Perm (oddSplits (u ++ [a])) := by
  refine (List.perm_ext_iff_of_nodup (nodup_lastBlocks u a) (nodup_oddSplits _)).mpr ?_
  intro p
  rw [mem_lastBlocks, mem_oddSplits_iff]
  constructor
  · rintro ⟨c, v, rfl, hv, q, hq, rfl⟩
    obtain ⟨hf, hne, hlen, h2, hodd⟩ := mem_evenSplits_iff.mp hq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.flatten_append, hf]
      simp
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hne b hb
      · simp only [List.mem_singleton] at hb
        subst hb
        simp
    · simp only [List.length_append, List.length_singleton]
      omega
    · simp only [List.length_append, List.length_singleton]
      omega
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hodd b hb
      · simp only [List.mem_singleton] at hb
        subst hb
        simp only [List.length_append, List.length_singleton]
        omega
  · rintro ⟨hf, hne, hlen, h3, hodd⟩
    have hp0 : p ≠ [] := by
      intro h
      rw [h] at h3
      simp at h3
    set b := p.getLast hp0 with hbdef
    have hpb : p.dropLast ++ [b] = p := List.dropLast_append_getLast hp0
    have hbmem : b ∈ p := List.getLast_mem hp0
    have hbne : b ≠ [] := hne b hbmem
    have hbodd : b.length % 2 = 1 := hodd b hbmem
    have hblast : b.dropLast ++ [b.getLast hbne] = b := List.dropLast_append_getLast hbne
    have hflat : (p.dropLast.flatten ++ b.dropLast) ++ [b.getLast hbne] = p.flatten := by
      conv_rhs => rw [← hpb]
      rw [List.flatten_append]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      conv_rhs => rw [← hblast]
      rw [List.append_assoc]
    rw [hf] at hflat
    obtain ⟨hfl, hlast⟩ := List.append_inj' hflat (by simp)
    have ha : b.getLast hbne = a := by simpa using hlast
    have hlenp : p.dropLast.length + 1 = p.length := by
      conv_rhs => rw [← hpb]
      simp
    refine ⟨p.dropLast.flatten, b.dropLast, hfl, ?_, p.dropLast, ?_, ?_⟩
    · have hbl : b.dropLast.length = b.length - 1 := by simp
      have hb1 : 1 ≤ b.length := List.length_pos_of_ne_nil hbne
      omega
    · refine mem_evenSplits_iff.mpr ⟨rfl, ?_, by omega, by omega, ?_⟩
      · exact fun c hc => hne c (List.dropLast_subset p hc)
      · exact fun c hc => hodd c (List.dropLast_subset p hc)
    · have hb2 : b.dropLast ++ [a] = b := by rw [← ha]; exact hblast
      rw [hb2]
      exact hpb.symm

end LastBlock

/-! ### F. The master decomposition of `numer B (u ++ [a])` -/

section Master

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- The vertex/propagator factor of all partitions whose last block is `v ++ [a]`, with
`P = total v + a` the momentum of that block. -/
noncomputable def blockFactor (c : List V) (P : V) : K :=
  ((evenSplits c).map fun q =>
    (-1 : K) ^ (q.length / 2) * B (oddSum q + P) (oddSum q + P) * (q.map (curr B)).prod).sum

theorem blockFactor_nil (P : V) : blockFactor B [] P = 0 := by
  rw [blockFactor, evenSplits_nil]
  simp

/-- Even-length words carry no current. -/
theorem curr_of_even {w : List V} (h : w.length % 2 = 0) : curr B w = 0 := by
  rcases Nat.eq_zero_or_pos w.length with h0 | h0
  · have hw : w = [] := List.eq_nil_of_length_eq_zero h0
    subst hw
    rw [curr_eq]
    simp [numer, numerFuel_nil]
  · rw [curr_of_length_ne_one B (by omega), numer_of_even B h]
    simp

theorem total_concat (v : List V) (a : V) : total (v ++ [a]) = total v + a := by
  simp [total]

/-- Appending a block at an odd (one-based) position adds its momentum to the odd-position sum. -/
theorem oddSum_concat {q : List (List V)} (hq : q.length % 2 = 0) (b : List V) :
    oddSum (q ++ [b]) = oddSum q + total b := by
  rw [oddSum, oddSum, alt_append, if_pos hq]
  simp [alt_singleton, total]

/-- **Master decomposition.**  The amputated numerator of `u ++ [a]`, organised by the block
containing the last letter `a`. -/
theorem numer_append_eq (u : List V) (a : V) :
    numer B (u ++ [a]) =
      ((cuts u).map fun cv => blockFactor B cv.1 (total cv.2 + a) * curr B (cv.2 ++ [a])).sum := by
  have hperm := (perm_lastBlocks u a).map (fun p => vertex B p * (p.map (curr B)).prod)
  rw [numer_eq, ← hperm.sum_eq, lastBlocks, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun cv _ => ?_)
  by_cases h : cv.2.length % 2 = 0
  · rw [if_pos h, List.map_map, blockFactor, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    have hqlen : q.length % 2 = 0 := (mem_evenSplits_iff.mp hq).2.2.1
    simp only [Function.comp_def]
    rw [vertex, oddSum_concat hqlen, total_concat, List.map_append, List.prod_append]
    simp only [List.length_append, List.length_singleton, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [show (q.length + 1 - 1) / 2 = q.length / 2 by omega, ← add_assoc]
    ring
  · rw [if_neg h]
    have : curr B (cv.2 ++ [a]) = 0 := by
      refine curr_of_even B ?_
      simp only [List.length_append, List.length_singleton]
      omega
    rw [this]
    simp

end Master

/-! ### G. The `E0` identity, from the frozen single-soft theorem -/

section E0Section

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- **E0.**  For a word `W` of even length whose letters are null and whose relevant
sub-intervals are regular (`CayleySingleSoft.Reg B (W ++ [0])`),
`Σ_{q ∈ evenSplits W} (-1)^{|q|/2} B(oddSum q)(oddSum q) ∏ curr q = 0`.

This is the singleton-block part of `numer B (W ++ [0]) = 0`
(`CayleySingleSoft.numer_soft_even`): all other blocks containing the zero letter have a
vanishing current by `CayleySingleSoft.curr_soft`. -/
theorem E0 (W : List V) (hnull : ∀ x ∈ W, B x x = 0) (hreg : Reg B (W ++ [(0 : V)]))
    (hW : W.length % 2 = 0) :
    ((evenSplits W).map fun q =>
      (-1 : K) ^ (q.length / 2) * B (oddSum q) (oddSum q) * (q.map (curr B)).prod).sum = 0 := by
  have hsoft : numer B (W ++ [(0 : V)]) = 0 :=
    numer_soft_even (B := B) W [] (by simpa using hnull) hreg
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hW
  rw [numer_append_eq, cuts_eq_cutsNE_concat, List.map_append, List.sum_append] at hsoft
  have hzero : ((cutsNE W).map fun cv =>
      blockFactor B cv.1 (total cv.2 + (0 : V)) * curr B (cv.2 ++ [(0 : V)])).sum = 0 := by
    refine List.sum_eq_zero ?_
    intro z hz
    obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hcv1, hcv2⟩ := mem_cutsNE.mp hcv
    rcases eq_or_ne cv.1 [] with h | h
    · rw [h, blockFactor_nil]
      ring
    · have hlen := congrArg List.length hcv1
      simp only [List.length_append] at hlen
      have hpos : 1 ≤ cv.1.length := List.length_pos_of_ne_nil h
      have hlt : cv.2.length < W.length := by omega
      have hc0 : curr B (cv.2 ++ [(0 : V)]) = 0 := by
        by_cases hpar : cv.2.length % 2 = 0
        · have hne1 : 1 ≤ cv.2.length := List.length_pos_of_ne_nil hcv2
          have hsuf : cv.2 ++ [(0 : V)] <:+ W ++ [(0 : V)] :=
            ⟨cv.1, by rw [← List.append_assoc, hcv1]⟩
          have hreg2 : Reg B (cv.2 ++ [(0 : V)]) := Reg.mono B hreg hsuf.isInfix
          have hlen2 : (cv.2 ++ [(0 : V)]).length = cv.2.length + 1 := by simp
          have hprop : prop B (cv.2 ++ [(0 : V)]) ≠ 0 := by
            refine hreg _ hsuf.isInfix ?_ ?_ ?_
            · rw [hlen2]; omega
            · rw [hlen2]; omega
            · rw [hlen2]; simp only [List.length_append, List.length_singleton]; omega
          have hcs := curr_soft (B := B) cv.2 []
            (fun v hv => hnull v (by rw [← hcv1]; exact List.mem_append_right _ (by simpa using hv)))
            hreg2 (by rw [hlen2]; omega) (by rw [hlen2]; omega) hprop
          rw [if_neg (by omega)] at hcs
          exact hcs
        · refine curr_of_even B ?_
          simp only [List.length_append, List.length_singleton]
          omega
      rw [hc0]
      ring
  rw [hzero, zero_add] at hsoft
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsoft
  have h0 : total ([] : List V) = (0 : V) := by simp [total]
  rw [h0, List.nil_append, curr_singleton, mul_one, blockFactor] at hsoft
  simpa using hsoft

end E0Section

/-! ### H. The row sums, the cross-term predicate and the regularity hypothesis -/

section Row

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- The canonical orderings attached to a decomposition `S = A ++ x :: C`: the letters before `x`
(in their order) shuffled with the letters after `x` (in reversed order), then `x` appended.
This is `DiskKernelRows.orderings` written on lists of vectors. -/
def ordAt (A : List V) (x : V) (C : List V) : List (List V) :=
  (shuffles A C.reverse).map (· ++ [x])

omit [AddCommGroup V] in
theorem perm_mem_ordAt {A C : List V} {x : V} {r : List V} (hr : r ∈ ordAt A x C) :
    r.Perm (A ++ x :: C) := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
  refine ((perm_of_mem_shuffles _ _ _ hw).append_right [x]).trans ?_
  rw [List.append_assoc]
  refine List.Perm.append_left A ?_
  have h1 : (C.reverse ++ [x]).Perm (x :: C.reverse) := List.perm_append_comm
  exact h1.trans ((List.reverse_perm C).cons x)

omit [AddCommGroup V] in
theorem length_mem_ordAt {A C : List V} {x : V} {r : List V} (hr : r ∈ ordAt A x C) :
    r.length = (A ++ x :: C).length := (perm_mem_ordAt hr).length_eq

theorem total_mem_ordAt {A C : List V} {x : V} {r : List V} (hr : r ∈ ordAt A x C) :
    total r = total (A ++ x :: C) := (perm_mem_ordAt hr).sum_eq

omit [AddCommGroup V] in
theorem subset_mem_ordAt {A C : List V} {x : V} {r : List V} (hr : r ∈ ordAt A x C) :
    r ⊆ A ++ x :: C := (perm_mem_ordAt hr).subset

/-- `Σ_i (-1)^{m+i} (2 B xᵢ a) Σ_{r ∈ orderings(S,i)} numer B (r ++ [a])`, with `m = |S|`
and the decomposition `S = A ++ xᵢ :: C` ranging over `cuts1 S`. -/
noncomputable def rowSumNumer (S : List V) (a : V) : K :=
  ((cuts1 S).map fun t =>
    (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
      ((ordAt t.1 t.2.1 t.2.2).map fun r => numer B (r ++ [a])).sum).sum

/-- The same sum with the current in place of the amputated numerator. -/
noncomputable def rowSumCurr (S : List V) (a : V) : K :=
  ((cuts1 S).map fun t =>
    (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
      ((ordAt t.1 t.2.1 t.2.2).map fun r => curr B (r ++ [a])).sum).sum

/-- `Y(r) = Σ_{p ∈ evenSplits r} (-1)^{|p|/2} (∏ curr p) • oddSum p`. -/
noncomputable def Yword (r : List V) : V :=
  ((evenSplits r).map fun q => ((-1 : K) ^ (q.length / 2) * (q.map (curr B)).prod) • oddSum q).sum

/-- `Y_i = Σ_{r ∈ orderings(S,i)} Y(r)`. -/
noncomputable def Yvec (A : List V) (x : V) (C : List V) : V :=
  ((ordAt A x C).map (Yword B)).sum

/-- **The one open sub-lemma (L2)**, stated literally:
`Σ_i (-1)^{m+i} (B xᵢ a) · B a (Y_i) = 0`.  It is *not* proved here for general `S`; it is a
named hypothesis of `rowSumNumer_eq_zero` and is used only for the cross term of the singleton
`a`-block. -/
def CrossTermVanishes (S : List V) (a : V) : Prop :=
  ((cuts1 S).map fun t =>
    (-1 : K) ^ (S.length + t.1.length + 1) * B t.2.1 a * B a (Yvec B t.1 t.2.1 t.2.2)).sum = 0

/-- The regularity hypothesis: every ordering word occurring in the row sum of a contiguous
sub-word of `S`, extended by a zero letter, has nonvanishing norms on its odd sub-intervals of
length `≥ 3` (`CayleySingleSoft.Reg`).  This is exactly what `E0` needs. -/
def RowReg (S : List V) : Prop :=
  ∀ S' : List V, S' <:+: S → ∀ t ∈ cuts1 S', ∀ r ∈ ordAt t.1 t.2.1 t.2.2, Reg B (r ++ [(0 : V)])

theorem RowReg.mono {S S' : List V} (h : RowReg B S) (hS : S' <:+: S) : RowReg B S' :=
  fun S'' hS'' t ht r hr => h S'' (hS''.trans hS) t ht r hr

/-- A convenient sufficient condition for `RowReg`: regularity of *every* rearrangement of a
contiguous sub-word. -/
theorem rowReg_of_perm {S : List V}
    (h : ∀ S' : List V, S' <:+: S → ∀ r : List V, r.Perm S' → Reg B (r ++ [(0 : V)])) :
    RowReg B S := by
  intro S' hS' t ht r hr
  refine h S' hS' r ?_
  have := perm_mem_ordAt hr
  rwa [mem_cuts1.mp ht] at this

theorem rowSumCurr_nil (a : V) : rowSumCurr B [] a = 0 := by
  rw [rowSumCurr, cuts1_nil]
  simp

/-- For a word of odd length every ordering word `r ++ [a]` has even length, so the row sum of
currents vanishes term by term. -/
theorem rowSumCurr_eq_zero_of_odd {S : List V} {a : V} (hS : S.length % 2 = 1) :
    rowSumCurr B S a = 0 := by
  rw [rowSumCurr]
  refine List.sum_eq_zero ?_
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  have hin : ((ordAt t.1 t.2.1 t.2.2).map fun r => curr B (r ++ [a])).sum = 0 := by
    refine List.sum_eq_zero ?_
    intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    refine curr_of_even B ?_
    have hl := length_mem_ordAt hr
    rw [mem_cuts1.mp ht] at hl
    simp only [List.length_append, List.length_singleton]
    omega
  rw [hin, mul_zero]

/-- The row sum of currents vanishes as soon as the row sum of numerators does (all the words
`r ++ [a]` have the same total momentum, hence the same propagator). -/
theorem rowSumCurr_eq_zero_of_numer {S : List V} {a : V} (hS : S ≠ [])
    (h : rowSumNumer B S a = 0) : rowSumCurr B S a = 0 := by
  rw [rowSumNumer] at h
  have hterm : ∀ t ∈ cuts1 S,
      (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
          ((ordAt t.1 t.2.1 t.2.2).map fun r => curr B (r ++ [a])).sum
        = (-(B (total S + a) (total S + a))⁻¹) *
          ((-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
            ((ordAt t.1 t.2.1 t.2.2).map fun r => numer B (r ++ [a])).sum) := by
    intro t ht
    have hin : ((ordAt t.1 t.2.1 t.2.2).map fun r => curr B (r ++ [a])).sum
        = (-(B (total S + a) (total S + a))⁻¹) *
            ((ordAt t.1 t.2.1 t.2.2).map fun r => numer B (r ++ [a])).sum := by
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
      have hl := length_mem_ordAt hr
      rw [mem_cuts1.mp ht] at hl
      have hSpos : 1 ≤ S.length := List.length_pos_of_ne_nil hS
      have hlen : (r ++ [a]).length ≠ 1 := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hprop : prop B (r ++ [a]) = B (total S + a) (total S + a) := by
        rw [prop, total_concat, total_mem_ordAt hr, mem_cuts1.mp ht]
      rw [curr_of_length_ne_one B hlen, hprop, div_eq_mul_inv]
      ring
    rw [hin]
    ring
  rw [rowSumCurr, List.map_congr_left hterm, List.sum_map_mul_left, h, mul_zero]

end Row

/-! ### I. Regrouping a decomposition `S = P ++ A ++ x :: C ++ Q` -/

section Regroup

variable {α : Type*} {M : Type*} [AddCommMonoid M]

/-- Cut the tail of a one-letter decomposition. -/
def regroupL (H : List α → α → List α → List α → M) (L : List α) : M :=
  ((cuts1 L).map fun t => ((cuts t.2.2).map fun cq => H t.1 t.2.1 cq.1 cq.2).sum).sum

/-- Take a one-letter decomposition of the head of a cut. -/
def regroupR (H : List α → α → List α → List α → M) (L : List α) : M :=
  ((cuts L).map fun sq => ((cuts1 sq.1).map fun t => H t.1 t.2.1 t.2.2 sq.2).sum).sum

theorem regroupL_cons (H : List α → α → List α → List α → M) (z : α) (L : List α) :
    regroupL H (z :: L) = ((cuts L).map fun cq => H [] z cq.1 cq.2).sum
      + regroupL (fun A x C Q => H (z :: A) x C Q) L := by
  rw [regroupL, cuts1_cons, List.map_cons, List.sum_cons, List.map_map, regroupL]
  simp [Function.comp_def]

theorem regroupR_cons (H : List α → α → List α → List α → M) (z : α) (L : List α) :
    regroupR H (z :: L) = ((cuts L).map fun cq => H [] z cq.1 cq.2).sum
      + regroupR (fun A x C Q => H (z :: A) x C Q) L := by
  rw [regroupR, cuts_cons, List.map_cons, List.sum_cons, List.map_map]
  simp only [Function.comp_def, cuts1_nil, cuts1_cons, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.map_map, zero_add]
  rw [sum_map_add, regroupR]

/-- **Regrouping, one-letter version.**  Both sides enumerate the decompositions
`L = A ++ x :: C ++ Q`. -/
theorem regroupL_eq_regroupR : ∀ (L : List α) (H : List α → α → List α → List α → M),
    regroupL H L = regroupR H L := by
  intro L
  induction L with
  | nil => intro H; simp [regroupL, regroupR, cuts1_nil, cuts_nil]
  | cons z L ih => intro H; rw [regroupL_cons, regroupR_cons, ih]

/-- Cut both sides of a one-letter decomposition. -/
def bigL (G : List α → List α → α → List α → List α → M) (S : List α) : M :=
  ((cuts1 S).map fun t =>
    ((cuts t.1).map fun ac =>
      ((cuts t.2.2).map fun cq => G ac.1 ac.2 t.2.1 cq.1 cq.2).sum).sum).sum

/-- Take a one-letter decomposition of the middle piece of a double cut. -/
def bigR (G : List α → List α → α → List α → List α → M) (S : List α) : M :=
  ((cuts S).map fun pr =>
    ((cuts pr.2).map fun sq =>
      ((cuts1 sq.1).map fun u => G pr.1 u.1 u.2.1 u.2.2 sq.2).sum).sum).sum

theorem bigL_cons (G : List α → List α → α → List α → List α → M) (z : α) (S : List α) :
    bigL G (z :: S) = ((cuts S).map fun cq => G [] [] z cq.1 cq.2).sum
      + regroupL (fun A x C Q => G [] (z :: A) x C Q) S
      + bigL (fun P A x C Q => G (z :: P) A x C Q) S := by
  rw [bigL, cuts1_cons, List.map_cons, List.sum_cons, List.map_map]
  simp only [Function.comp_def, cuts_nil, cuts_cons, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, List.map_map]
  rw [sum_map_add, regroupL, bigL]
  abel

theorem bigR_cons (G : List α → List α → α → List α → List α → M) (z : α) (S : List α) :
    bigR G (z :: S) = ((cuts S).map fun cq => G [] [] z cq.1 cq.2).sum
      + regroupR (fun A x C Q => G [] (z :: A) x C Q) S
      + bigR (fun P A x C Q => G (z :: P) A x C Q) S := by
  have h1 : ((cuts (z :: S)).map fun sq =>
      ((cuts1 sq.1).map fun u => G [] u.1 u.2.1 u.2.2 sq.2).sum).sum
      = regroupR (fun A x C Q => G [] A x C Q) (z :: S) := rfl
  rw [bigR, cuts_cons, List.map_cons, List.sum_cons, List.map_map, h1, regroupR_cons, bigR]
  simp only [Function.comp_def]

/-- **Regrouping.**  Both sides enumerate the decompositions `S = P ++ A ++ x :: C ++ Q`;
on the left the outer datum is the position of `x`, on the right it is the sub-interval
`A ++ x :: C`. -/
theorem bigL_eq_bigR : ∀ (S : List α) (G : List α → List α → α → List α → List α → M),
    bigL G S = bigR G S := by
  intro S
  induction S with
  | nil => intro G; simp [bigL, bigR, cuts1_nil, cuts_nil]
  | cons z S ih => intro G; rw [bigL_cons, bigR_cons, regroupL_eq_regroupR, ih]

end Regroup

/-! ### J. The one-leg row identity -/

section Main

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

theorem map_sum_left (l : List V) (a : V) : B l.sum a = (l.map fun v => B v a).sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp [ih]

omit [AddCommGroup V] [Module K V] in
theorem neg_one_pow_add_two_mul (m k : ℕ) : (-1 : K) ^ (m + 2 * k) = (-1 : K) ^ m := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Split the master decomposition into the terms with a nonempty `a`-block and the single
term whose `a`-block is the singleton `[a]`. -/
theorem numer_append_split (u : List V) (a : V) :
    numer B (u ++ [a]) =
      ((cutsNE u).map fun cv => blockFactor B cv.1 (total cv.2 + a) * curr B (cv.2 ++ [a])).sum
        + blockFactor B u a := by
  rw [numer_append_eq, cuts_eq_cutsNE_concat, List.map_append, List.sum_append]
  congr 1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show total ([] : List V) = 0 from by simp [total], zero_add, List.nil_append,
    curr_singleton, mul_one]

/-- The singleton-`a`-block factor reduces, by `E0`, to the cross term. -/
theorem blockFactor_eq_cross (hsymm : ∀ v w, B v w = B w v) {a : V} (ha : B a a = 0)
    {r : List V} (hr : r.length % 2 = 0) (hrnull : ∀ y ∈ r, B y y = 0)
    (hrreg : Reg B (r ++ [(0 : V)])) :
    blockFactor B r a = 2 * B (Yword B r) a := by
  rw [blockFactor]
  have hexpand : ∀ q : List (List V),
      (-1 : K) ^ (q.length / 2) * B (oddSum q + a) (oddSum q + a) * (q.map (curr B)).prod
        = ((-1 : K) ^ (q.length / 2) * B (oddSum q) (oddSum q) * (q.map (curr B)).prod)
          + 2 * (((-1 : K) ^ (q.length / 2) * (q.map (curr B)).prod) * B (oddSum q) a) := by
    intro q
    have h1 : B (oddSum q + a) (oddSum q + a) = B (oddSum q) (oddSum q) + 2 * B (oddSum q) a := by
      simp only [map_add, LinearMap.add_apply]
      rw [hsymm a (oddSum q), ha]
      ring
    rw [h1]
    ring
  rw [List.map_congr_left fun q _ => hexpand q, sum_map_add, E0 B r hrnull hrreg hr, zero_add,
    Yword, map_sum_left, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  simp only [Function.comp_def, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem sum_blockFactor_ordAt (hsymm : ∀ v w, B v w = B w v) {a : V} (ha : B a a = 0)
    {A C : List V} {x : V} (hlen : ∀ r ∈ ordAt A x C, r.length % 2 = 0)
    (hnull : ∀ r ∈ ordAt A x C, ∀ y ∈ r, B y y = 0)
    (hreg : ∀ r ∈ ordAt A x C, Reg B (r ++ [(0 : V)])) :
    ((ordAt A x C).map fun r => blockFactor B r a).sum = 2 * B (Yvec B A x C) a := by
  rw [Yvec, map_sum_left, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  simp only [Function.comp_def]
  exact blockFactor_eq_cross B hsymm ha (hlen r hr) (hnull r hr) (hreg r hr)

/-- **Part A**: the singleton-`a`-block terms.  `E0` kills the `(oddSum p)²` part and what is
left is exactly `CrossTermVanishes`. -/
theorem partA_eq_zero {S : List V} {a : V} (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ x ∈ S, B x x = 0) (ha : B a a = 0) (hm : S.length % 2 = 0)
    (hreg : RowReg B S) (hcross : CrossTermVanishes B S a) :
    ((cuts1 S).map fun t => (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
      ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B r a).sum).sum = 0 := by
  have hc : ((cuts1 S).map fun t =>
      (-1 : K) ^ (S.length + t.1.length + 1) * B t.2.1 a * B a (Yvec B t.1 t.2.1 t.2.2)).sum = 0 :=
    hcross
  have key : ∀ t ∈ cuts1 S,
      (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
          ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B r a).sum
        = 4 * ((-1 : K) ^ (S.length + t.1.length + 1) * B t.2.1 a *
            B a (Yvec B t.1 t.2.1 t.2.2)) := by
    intro t ht
    have hS : t.1 ++ t.2.1 :: t.2.2 = S := mem_cuts1.mp ht
    have h1 : ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B r a).sum
        = 2 * B (Yvec B t.1 t.2.1 t.2.2) a := by
      refine sum_blockFactor_ordAt B hsymm ha ?_ ?_ ?_
      · intro r hr
        have hl := length_mem_ordAt hr
        rw [hS] at hl
        omega
      · intro r hr y hy
        have hsub := subset_mem_ordAt hr
        rw [hS] at hsub
        exact hnull y (hsub hy)
      · intro r hr
        exact hreg S (List.infix_refl S) t ht r hr
    rw [h1, hsymm (Yvec B t.1 t.2.1 t.2.2) a]
    ring
  rw [List.map_congr_left key, List.sum_map_mul_left, hc, mul_zero]

/-- The regrouped summand of the nonempty-`a`-block part of the row sum, indexed by the
decomposition `S = P ++ A ++ x :: C ++ Q`. -/
noncomputable def rowG (S : List V) (a : V) (P A : List V) (x : V) (C Q : List V) : K :=
  (-1 : K) ^ (S.length + (P.length + A.length) + 1) * (2 * B x a) *
    ((shuffles P Q.reverse).map fun c => blockFactor B c (total (A ++ x :: C) + a)).sum *
    ((ordAt A x C).map fun r => curr B (r ++ [a])).sum

/-- **Part B**: the terms with a nonempty `a`-block.  Grouping by the letter content of that
block turns them into `(prefix factor) × rowSumCurr` of a proper contiguous sub-word, which
vanishes by the induction hypothesis; the full sub-word contributes an empty prefix, hence a
vanishing prefix factor. -/
theorem partB_eq_zero {S : List V} {a : V}
    (ih : ∀ S' : List V, S' <:+: S → S'.length < S.length → rowSumCurr B S' a = 0) :
    ((cuts1 S).map fun t => (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
      ((ordAt t.1 t.2.1 t.2.2).map fun r =>
        ((cutsNE r).map fun cv =>
          blockFactor B cv.1 (total cv.2 + a) * curr B (cv.2 ++ [a])).sum).sum).sum = 0 := by
  have key : ∀ t ∈ cuts1 S,
      (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
          ((ordAt t.1 t.2.1 t.2.2).map fun r =>
            ((cutsNE r).map fun cv =>
              blockFactor B cv.1 (total cv.2 + a) * curr B (cv.2 ++ [a])).sum).sum
        = ((cuts t.1).map fun ac =>
            ((cuts t.2.2).map fun cq => rowG B S a ac.1 ac.2 t.2.1 cq.1 cq.2).sum).sum := by
    intro t ht
    have h1 : ((ordAt t.1 t.2.1 t.2.2).map fun r =>
        ((cutsNE r).map fun cv =>
          blockFactor B cv.1 (total cv.2 + a) * curr B (cv.2 ++ [a])).sum).sum
        = lhsSum (fun c v => blockFactor B c (total (v ++ [t.2.1]) + a)
            * curr B ((v ++ [t.2.1]) ++ [a])) t.1 t.2.2.reverse := by
      rw [lhsSum, ordAt, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
      simp only [Function.comp_def]
      rw [cutsNE_concat, List.map_map, cutSum]
      rfl
    rw [h1, lhsSum_eq_rhsSum, rhsSum, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun ac hac => ?_)
    rw [innerSum, sum_cuts_reverse, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun cq _ => ?_)
    have hlen1 : t.1.length = ac.1.length + ac.2.length := by
      rw [← mem_cuts.mp hac]
      simp
    have hinner : ∀ c : List V,
        ((shuffles ac.2 cq.1.reverse).map fun v =>
            blockFactor B c (total (v ++ [t.2.1]) + a) * curr B ((v ++ [t.2.1]) ++ [a])).sum
          = blockFactor B c (total (ac.2 ++ t.2.1 :: cq.1) + a) *
            ((ordAt ac.2 t.2.1 cq.1).map fun r => curr B (r ++ [a])).sum := by
      intro c
      rw [← List.sum_map_mul_left, ordAt, List.map_map]
      simp only [Function.comp_def]
      refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
      have hmem : v ++ [t.2.1] ∈ ordAt ac.2 t.2.1 cq.1 := List.mem_map.mpr ⟨v, hv, rfl⟩
      rw [total_mem_ordAt hmem]
    rw [shPair, rowG, hlen1]
    rw [List.map_congr_left fun c _ => hinner c, List.sum_map_mul_right]
    ring
  rw [List.map_congr_left key]
  have hgoal : ((cuts1 S).map fun t => ((cuts t.1).map fun ac =>
      ((cuts t.2.2).map fun cq => rowG B S a ac.1 ac.2 t.2.1 cq.1 cq.2).sum).sum).sum
      = bigL (rowG B S a) S := rfl
  rw [hgoal, bigL_eq_bigR, bigR]
  refine List.sum_eq_zero ?_
  intro z hz
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hz
  refine List.sum_eq_zero ?_
  intro y hy
  obtain ⟨sq, hsq, rfl⟩ := List.mem_map.mp hy
  have hpr1 : pr.1 ++ pr.2 = S := mem_cuts.mp hpr
  have hsq1 : sq.1 ++ sq.2 = pr.2 := mem_cuts.mp hsq
  have hinfix : sq.1 <:+: S := ⟨pr.1, sq.2, by rw [List.append_assoc, hsq1, hpr1]⟩
  have hlens : pr.1.length + (sq.1.length + sq.2.length) = S.length := by
    rw [← hpr1, ← hsq1]
    simp
  by_cases hcase : sq.1.length = S.length
  · have hP : pr.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hQ : sq.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine List.sum_eq_zero ?_
    intro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    rw [rowG, hP, hQ]
    simp [blockFactor_nil]
  · have hlt : sq.1.length < S.length := by omega
    have hzero := ih sq.1 hinfix hlt
    rw [rowSumCurr] at hzero
    have key2 : ∀ u ∈ cuts1 sq.1, rowG B S a pr.1 u.1 u.2.1 u.2.2 sq.2
        = ((-1 : K) ^ (S.length + pr.1.length + sq.1.length) *
            ((shuffles pr.1 sq.2.reverse).map fun c => blockFactor B c (total sq.1 + a)).sum) *
          ((-1 : K) ^ (sq.1.length + u.1.length + 1) * (2 * B u.2.1 a) *
            ((ordAt u.1 u.2.1 u.2.2).map fun r => curr B (r ++ [a])).sum) := by
      intro u hu
      have hu1 : u.1 ++ u.2.1 :: u.2.2 = sq.1 := mem_cuts1.mp hu
      rw [rowG, hu1]
      have hsign : (-1 : K) ^ (S.length + (pr.1.length + u.1.length) + 1)
          = (-1 : K) ^ (S.length + pr.1.length + sq.1.length)
            * (-1 : K) ^ (sq.1.length + u.1.length + 1) := by
        rw [← pow_add, show S.length + pr.1.length + sq.1.length + (sq.1.length + u.1.length + 1)
          = (S.length + (pr.1.length + u.1.length) + 1) + 2 * sq.1.length by omega,
          neg_one_pow_add_two_mul]
      rw [hsign]
      ring
    rw [List.map_congr_left key2, List.sum_map_mul_left, hzero, mul_zero]

/-- The inductive step of the row identity. -/
theorem rowSumNumer_of_IH {S : List V} {a : V}
    (ih : ∀ S' : List V, S' <:+: S → S'.length < S.length → rowSumCurr B S' a = 0)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ x ∈ S, B x x = 0) (ha : B a a = 0)
    (hm : S.length % 2 = 0) (hreg : RowReg B S) (hcross : CrossTermVanishes B S a) :
    rowSumNumer B S a = 0 := by
  rw [rowSumNumer]
  have hsplit : ∀ t ∈ cuts1 S,
      (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
          ((ordAt t.1 t.2.1 t.2.2).map fun r => numer B (r ++ [a])).sum
        = ((-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
            ((ordAt t.1 t.2.1 t.2.2).map fun r =>
              ((cutsNE r).map fun cv =>
                blockFactor B cv.1 (total cv.2 + a) * curr B (cv.2 ++ [a])).sum).sum)
          + ((-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
            ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B r a).sum) := by
    intro t ht
    rw [← mul_add, ← sum_map_add]
    exact congrArg (fun z => (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) * z)
      (congrArg List.sum (List.map_congr_left fun r _ => numer_append_split B r a))
  rw [List.map_congr_left hsplit, sum_map_add, partB_eq_zero B ih,
    partA_eq_zero B hsymm hnull ha hm hreg hcross, add_zero]

theorem rowSumNumer_eq_zero_aux : ∀ (N : ℕ) (S : List V) (a : V), S.length ≤ N →
    (∀ v w, B v w = B w v) → (∀ x ∈ S, B x x = 0) → B a a = 0 → S.length % 2 = 0 →
    RowReg B S → (∀ S' : List V, S' <:+: S → S'.length % 2 = 0 → CrossTermVanishes B S' a) →
    rowSumNumer B S a = 0 := by
  intro N
  induction N with
  | zero =>
    intro S a hN _ _ _ _ _ _
    have hS : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hS
    rw [rowSumNumer, cuts1_nil]
    simp
  | succ N ihN =>
    intro S a hN hsymm hnull ha hm hreg hcross
    refine rowSumNumer_of_IH B ?_ hsymm hnull ha hm hreg (hcross S (List.infix_refl S) hm)
    intro S' hS' hlt
    rcases Nat.even_or_odd S'.length with hpar | hpar
    · rcases eq_or_ne S' [] with h0 | h0
      · rw [h0]
        exact rowSumCurr_nil B a
      · refine rowSumCurr_eq_zero_of_numer B h0 ?_
        refine ihN S' a (by omega) hsymm (fun x hx => hnull x (hS'.subset hx)) ha
          (Nat.even_iff.mp hpar) (RowReg.mono B hreg hS') ?_
        intro S'' hS'' hm''
        exact hcross S'' (hS''.trans hS') hm''
    · exact rowSumCurr_eq_zero_of_odd B (Nat.odd_iff.mp hpar)

/-- **The off-shell one-leg row identity `R1`** for the actual Cayley numerator.

`B` symmetric, every letter of `S` null, `a` null, `|S|` even, the ordering words regular
(`RowReg`), and the open sub-lemma `CrossTermVanishes` for every contiguous sub-word of even
length.  No momentum conservation and no condition on the root `-(∑ S + a)` are used. -/
theorem rowSumNumer_eq_zero {S : List V} {a : V} (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ x ∈ S, B x x = 0) (ha : B a a = 0) (hm : Even S.length)
    (hreg : RowReg B S)
    (hcross : ∀ S' : List V, S' <:+: S → Even S'.length → CrossTermVanishes B S' a) :
    rowSumNumer B S a = 0 :=
  rowSumNumer_eq_zero_aux B S.length S a le_rfl hsymm hnull ha (Nat.even_iff.mp hm) hreg
    fun S' hS' h => hcross S' hS' (Nat.even_iff.mpr h)

/-- The same identity for the current. -/
theorem rowSumCurr_eq_zero {S : List V} {a : V} (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ x ∈ S, B x x = 0) (ha : B a a = 0) (hm : Even S.length)
    (hreg : RowReg B S)
    (hcross : ∀ S' : List V, S' <:+: S → Even S'.length → CrossTermVanishes B S' a) :
    rowSumCurr B S a = 0 := by
  rcases eq_or_ne S [] with h0 | h0
  · rw [h0]
    exact rowSumCurr_nil B a
  · exact rowSumCurr_eq_zero_of_numer B h0
      (rowSumNumer_eq_zero B hsymm hnull ha hm hreg hcross)

end Main

/-! ### K. Dictionary to the disk master-kernel row `K₁` -/

section Dictionary

/-- The one-letter decompositions of an integer interval. -/
theorem cuts1_range' : ∀ (len s : ℕ),
    cuts1 (List.range' s len)
      = (List.range' s len).map fun l =>
          (List.range' s (l - s), l, List.range' (l + 1) (s + len - l - 1)) := by
  intro len
  induction len with
  | zero => intro s; rfl
  | succ len ih =>
    intro s
    rw [List.range'_succ, cuts1_cons, ih (s + 1), List.map_map, List.map_cons]
    congr 1
    · have e1 : s - s = 0 := by omega
      have e2 : s + (len + 1) - s - 1 = len := by omega
      rw [e1, e2]
      rfl
    · refine List.map_congr_left fun l hl => ?_
      have hls : s + 1 ≤ l := (List.mem_range'_1.mp hl).1
      simp only [Function.comp_def]
      have e1 : List.range' s (l - s) = s :: List.range' (s + 1) (l - (s + 1)) := by
        rw [show l - s = (l - (s + 1)) + 1 by omega, List.range'_succ]
      have e2 : s + 1 + len - l - 1 = s + (len + 1) - l - 1 := by omega
      rw [e1, e2]

section Dict

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

omit [AddCommGroup V] in
/-- The vector orderings attached to a label are the relabelled `DiskKernelRows.orderings`. -/
theorem ordAt_map (n l : ℕ) (k : ℕ → V) :
    ordAt ((lowerBlock l).map k) (k l) ((List.range' (l + 1) (n - 2 - l)).map k)
      = (orderings n l).map (List.map k) := by
  rw [ordAt, orderings, ← List.map_reverse, shuffles_map, List.map_map, List.map_map, upperBlock]
  refine List.map_congr_left fun w _ => ?_
  simp

/-- **H1.5, the dictionary.**  For `n = h + 2` and hard labels `2, …, n−2`, the row sum of the
vector word `S = (hardLabels n).map k` is the literal `K₁`-row-weighted sum of
`YMEYM.DiskKernelRows` (signs `eta n ℓ = (−1)^{n+ℓ}`, orderings `orderings n ℓ`,
frequencies `q_ℓ = s_{ℓa} = 2 B (k ℓ) a`). -/
theorem rowSumNumer_eq_K1row_form (n : ℕ) (hn : 4 ≤ n) (k : ℕ → V) (a : V) :
    rowSumNumer B ((hardLabels n).map k) a
      = ((hardLabels n).map fun l => (eta n l : K) * (2 * B (k l) a) *
          ((orderings n l).map fun r => numer B (r.map k ++ [a])).sum).sum := by
  rw [rowSumNumer, cuts1_map, List.map_map, hardLabels, cuts1_range', List.map_map]
  refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
  obtain ⟨hl2, hln⟩ := List.mem_range'_1.mp hl
  have hlu : l ≤ n - 2 := by omega
  simp only [Function.comp_def]
  have hlen : ((List.range' 2 (n - 3)).map k).length = n - 3 := by simp
  have hlow : List.range' 2 (l - 2) = lowerBlock l := rfl
  have hup : 2 + (n - 3) - l - 1 = n - 2 - l := by omega
  have hsign : (-1 : K) ^ (((List.range' 2 (n - 3)).map k).length
      + ((List.range' 2 (l - 2)).map k).length + 1) = (eta n l : K) := by
    rw [hlen, List.length_map, List.length_range', eta]
    push_cast
    rw [show n + l = (n - 3 + (l - 2) + 1) + 2 * 2 by omega, neg_one_pow_add_two_mul]
  rw [hsign, hup, hlow, ordAt_map, List.map_map]
  congr 2

/-- Concrete check of the combinatorics at `n = 6`. -/
theorem cuts1_hardLabels_six : cuts1 (hardLabels 6) = [([], 2, [3, 4]), ([2], 3, [4]),
    ([2, 3], 4, [])] := rfl

/-- Concrete check of the combinatorics at `n = 4`. -/
theorem cuts1_hardLabels_four : cuts1 (hardLabels 4) = [([], 2, [])] := rfl

/-- The `n = 6` orderings, matching `DiskKernelRows.terms_six`. -/
theorem orderings_six_values :
    (orderings 6 2, orderings 6 3, orderings 6 4)
      = ([[4, 3, 2]], [[2, 4, 3], [4, 2, 3]], [[2, 3, 4]]) := rfl

/-- The `n = 4` ordering. -/
theorem orderings_four_value : orderings 4 2 = [[2]] := rfl

omit [AddCommGroup V] in
/-- The vector-level orderings at `n = 6`, middle label, checked by `rfl`. -/
theorem ordAt_six_three (k : ℕ → V) :
    ordAt ((List.range' 2 1).map k) (k 3) ((List.range' 4 1).map k)
      = (orderings 6 3).map (List.map k) := rfl

omit [AddCommGroup V] in
/-- The vector-level orderings at `n = 4`, checked by `rfl`. -/
theorem ordAt_four_two (k : ℕ → V) :
    ordAt ((List.range' 2 0).map k) (k 2) ((List.range' 3 0).map k)
      = (orderings 4 2).map (List.map k) := rfl

end Dict

end Dictionary

/-! ### L. The cross term at `|S| = 2` -/

section Two

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

theorem evenSplits_pair {α : Type*} (u v : α) : evenSplits [u, v] = [[[u], [v]]] := by
  simp [evenSplits, splits_cons, splits_nil]

theorem Yword_pair (u v : V) : Yword B [u, v] = -u := by
  rw [Yword, evenSplits_pair]
  simp [oddSum, alt, curr_singleton]

/-- **(L2) at `|S| = 2`**: it is the antisymmetry of `(-1)^i c_{ij}` in the simplest case
(`Y_1 = -x₂`, `Y_2 = -x₁`). -/
theorem crossTermVanishes_two (hsymm : ∀ v w, B v w = B w v) (x y a : V) :
    CrossTermVanishes B [x, y] a := by
  have hcut : cuts1 [x, y] = [(([] : List V), x, [y]), ([x], y, ([] : List V))] := rfl
  have e1 : Yvec B [] x [y] = -y := by
    rw [Yvec, show ordAt ([] : List V) x [y] = [[y, x]] from rfl]
    simp [Yword_pair]
  have e2 : Yvec B [x] y [] = -x := by
    rw [Yvec, show ordAt [x] y ([] : List V) = [[x, y]] from rfl]
    simp [Yword_pair]
  have key : ((cuts1 [x, y]).map fun t =>
      (-1 : K) ^ (([x, y] : List V).length + t.1.length + 1) * B t.2.1 a *
        B a (Yvec B t.1 t.2.1 t.2.2)).sum = 0 := by
    rw [hcut]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil]
    rw [e1, e2]
    simp only [map_neg]
    rw [hsymm a y, hsymm a x]
    ring
  exact key

/-- Regularity is automatic at `|S| = 2`: every ordering word has length `≤ 3` after appending
the zero letter. -/
theorem rowReg_two (x y : V) : RowReg B [x, y] := by
  intro S' hS' t ht r hr
  refine Reg_of_length_le_three ?_
  have hl := length_mem_ordAt hr
  rw [mem_cuts1.mp ht] at hl
  have hle : S'.length ≤ 2 := by
    have := hS'.length_le
    simpa using this
  simp only [List.length_append, List.length_singleton]
  omega

/-- **The row identity is unconditional at `|S| = 2`**: no `CrossTermVanishes` hypothesis and no
regularity hypothesis are needed. -/
theorem rowSumNumer_two_eq_zero (hsymm : ∀ v w, B v w = B w v) (x y a : V)
    (hx : B x x = 0) (hy : B y y = 0) (ha : B a a = 0) :
    rowSumNumer B [x, y] a = 0 := by
  refine rowSumNumer_eq_zero B hsymm ?_ ha (by simp) (rowReg_two B x y) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  · intro S' hS' hev
    have hle : S'.length ≤ 2 := by
      have := hS'.length_le
      simpa using this
    rcases Nat.lt_or_ge S'.length 2 with hlt | hge
    · have h0 : S' = [] := List.eq_nil_of_length_eq_zero (by
        rcases Nat.even_iff.mp hev with h; omega)
      rw [h0]
      have : ((cuts1 ([] : List V)).map fun t =>
          (-1 : K) ^ (([] : List V).length + t.1.length + 1) * B t.2.1 a *
            B a (Yvec B t.1 t.2.1 t.2.2)).sum = 0 := by
        rw [cuts1_nil]
        simp
      exact this
    · have h2 : S' = [x, y] := hS'.eq_of_length (by simp; omega)
      rw [h2]
      exact crossTermVanishes_two B hsymm x y a

end Two

/-! ### M. The cross term at `|S| = 4` -/

section Four

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- The three even splits of a four-letter word. -/
theorem evenSplits_quad {α : Type*} (u1 u2 u3 u4 : α) :
    evenSplits [u1, u2, u3, u4]
      = [[[u1], [u2], [u3], [u4]], [[u1, u2, u3], [u4]], [[u1], [u2, u3, u4]]] := by
  simp [evenSplits, splits_cons, splits_nil]

/-- `Y(r)` paired with `a`, for a four-letter word. -/
theorem B_Yword_quad (a u1 u2 u3 u4 : V) :
    B a (Yword B [u1, u2, u3, u4])
      = B a u1 + B a u3 - curr B [u1, u2, u3] * (B a u1 + B a u2 + B a u3)
        - curr B [u2, u3, u4] * B a u1 := by
  rw [Yword, evenSplits_quad]
  simp [oddSum, alt, curr_singleton, map_add, map_smul]
  ring

/-- The three-letter current in terms of the bilinear form on null letters. -/
theorem curr_three_expand (hsymm : ∀ v w, B v w = B w v) (u v w : V)
    (hu : B u u = 0) (hv : B v v = 0) (hw : B w w = 0) :
    curr B [u, v, w] = (2 * B u w) / (2 * (B u v + B u w + B v w)) := by
  rw [curr_three]
  congr 1
  · simp only [map_add, LinearMap.add_apply, hu, hw, hsymm w u]
    ring
  · simp only [map_add, LinearMap.add_apply, hu, hv, hw, hsymm v u, hsymm w u, hsymm w v]
    ring

/-- **(L2) at `|S| = 4`**, proved by direct computation.  Only the four three-letter channel
norms are assumed nonzero; nothing about `a` beyond `B` being symmetric is used (in particular
`B a a = 0` is *not* needed), and no dimension hypothesis enters. -/
theorem crossTermVanishes_four (hsymm : ∀ v w, B v w = B w v) (x0 x1 x2 x3 a : V)
    (h0 : B x0 x0 = 0) (h1 : B x1 x1 = 0) (h2 : B x2 x2 = 0) (h3 : B x3 x3 = 0)
    (d012 : B (x0 + x1 + x2) (x0 + x1 + x2) ≠ 0)
    (d013 : B (x0 + x1 + x3) (x0 + x1 + x3) ≠ 0)
    (d023 : B (x0 + x2 + x3) (x0 + x2 + x3) ≠ 0)
    (d123 : B (x1 + x2 + x3) (x1 + x2 + x3) ≠ 0) :
    CrossTermVanishes B [x0, x1, x2, x3] a := by
  have e012 : B (x0 + x1 + x2) (x0 + x1 + x2) = 2 * (B x0 x1 + B x0 x2 + B x1 x2) := by
    simp only [map_add, LinearMap.add_apply, h0, h1, h2, hsymm x1 x0, hsymm x2 x0, hsymm x2 x1]
    ring
  have e013 : B (x0 + x1 + x3) (x0 + x1 + x3) = 2 * (B x0 x1 + B x0 x3 + B x1 x3) := by
    simp only [map_add, LinearMap.add_apply, h0, h1, h3, hsymm x1 x0, hsymm x3 x0, hsymm x3 x1]
    ring
  have e023 : B (x0 + x2 + x3) (x0 + x2 + x3) = 2 * (B x0 x2 + B x0 x3 + B x2 x3) := by
    simp only [map_add, LinearMap.add_apply, h0, h2, h3, hsymm x2 x0, hsymm x3 x0, hsymm x3 x2]
    ring
  have e123 : B (x1 + x2 + x3) (x1 + x2 + x3) = 2 * (B x1 x2 + B x1 x3 + B x2 x3) := by
    simp only [map_add, LinearMap.add_apply, h1, h2, h3, hsymm x2 x1, hsymm x3 x1, hsymm x3 x2]
    ring
  rw [e012] at d012; rw [e013] at d013; rw [e023] at d023; rw [e123] at d123
  have c321 : curr B [x3, x2, x1] = (2 * B x1 x3) / (2 * (B x1 x2 + B x1 x3 + B x2 x3)) := by
    rw [curr_three_expand B hsymm x3 x2 x1 h3 h2 h1, hsymm x3 x1, hsymm x3 x2, hsymm x2 x1]
    ring
  have c210 : curr B [x2, x1, x0] = (2 * B x0 x2) / (2 * (B x0 x1 + B x0 x2 + B x1 x2)) := by
    rw [curr_three_expand B hsymm x2 x1 x0 h2 h1 h0, hsymm x2 x0, hsymm x2 x1, hsymm x1 x0]
    ring
  have c032 : curr B [x0, x3, x2] = (2 * B x0 x2) / (2 * (B x0 x2 + B x0 x3 + B x2 x3)) := by
    rw [curr_three_expand B hsymm x0 x3 x2 h0 h3 h2, hsymm x3 x2]
    ring
  have c302 : curr B [x3, x0, x2] = (2 * B x2 x3) / (2 * (B x0 x2 + B x0 x3 + B x2 x3)) := by
    rw [curr_three_expand B hsymm x3 x0 x2 h3 h0 h2, hsymm x3 x2, hsymm x3 x0]
    ring
  have c021 : curr B [x0, x2, x1] = (2 * B x0 x1) / (2 * (B x0 x1 + B x0 x2 + B x1 x2)) := by
    rw [curr_three_expand B hsymm x0 x2 x1 h0 h2 h1, hsymm x2 x1]
    ring
  have c320 : curr B [x3, x2, x0] = (2 * B x0 x3) / (2 * (B x0 x2 + B x0 x3 + B x2 x3)) := by
    rw [curr_three_expand B hsymm x3 x2 x0 h3 h2 h0, hsymm x3 x0, hsymm x3 x2, hsymm x2 x0]
    ring
  have c201 : curr B [x2, x0, x1] = (2 * B x1 x2) / (2 * (B x0 x1 + B x0 x2 + B x1 x2)) := by
    rw [curr_three_expand B hsymm x2 x0 x1 h2 h0 h1, hsymm x2 x1, hsymm x2 x0]
    ring
  have c013 : curr B [x0, x1, x3] = (2 * B x0 x3) / (2 * (B x0 x1 + B x0 x3 + B x1 x3)) := by
    rw [curr_three_expand B hsymm x0 x1 x3 h0 h1 h3]
  have c132 : curr B [x1, x3, x2] = (2 * B x1 x2) / (2 * (B x1 x2 + B x1 x3 + B x2 x3)) := by
    rw [curr_three_expand B hsymm x1 x3 x2 h1 h3 h2, hsymm x3 x2]
    ring
  have c031 : curr B [x0, x3, x1] = (2 * B x0 x1) / (2 * (B x0 x1 + B x0 x3 + B x1 x3)) := by
    rw [curr_three_expand B hsymm x0 x3 x1 h0 h3 h1, hsymm x3 x1]
    ring
  have c312 : curr B [x3, x1, x2] = (2 * B x2 x3) / (2 * (B x1 x2 + B x1 x3 + B x2 x3)) := by
    rw [curr_three_expand B hsymm x3 x1 x2 h3 h1 h2, hsymm x3 x2, hsymm x3 x1]
    ring
  have c301 : curr B [x3, x0, x1] = (2 * B x1 x3) / (2 * (B x0 x1 + B x0 x3 + B x1 x3)) := by
    rw [curr_three_expand B hsymm x3 x0 x1 h3 h0 h1, hsymm x3 x1, hsymm x3 x0]
    ring
  have c012 : curr B [x0, x1, x2] = (2 * B x0 x2) / (2 * (B x0 x1 + B x0 x2 + B x1 x2)) := by
    rw [curr_three_expand B hsymm x0 x1 x2 h0 h1 h2]
  have c123 : curr B [x1, x2, x3] = (2 * B x1 x3) / (2 * (B x1 x2 + B x1 x3 + B x2 x3)) := by
    rw [curr_three_expand B hsymm x1 x2 x3 h1 h2 h3]
  set D012 : K := 2 * (B x0 x1 + B x0 x2 + B x1 x2) with hD012
  set D013 : K := 2 * (B x0 x1 + B x0 x3 + B x1 x3) with hD013
  set D023 : K := 2 * (B x0 x2 + B x0 x3 + B x2 x3) with hD023
  set D123 : K := 2 * (B x1 x2 + B x1 x3 + B x2 x3) with hD123
  clear_value D012 D013 D023 D123
  have key : ((cuts1 [x0, x1, x2, x3]).map fun t =>
      (-1 : K) ^ (([x0, x1, x2, x3] : List V).length + t.1.length + 1) * B t.2.1 a *
        B a (Yvec B t.1 t.2.1 t.2.2)).sum = 0 := by
    rw [show cuts1 [x0, x1, x2, x3]
        = [(([] : List V), x0, [x1, x2, x3]), ([x0], x1, [x2, x3]), ([x0, x1], x2, [x3]),
           ([x0, x1, x2], x3, ([] : List V))] from rfl]
    simp only [Yvec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil,
      show ordAt ([] : List V) x0 [x1, x2, x3] = [[x3, x2, x1, x0]] from rfl,
      show ordAt ([x0] : List V) x1 [x2, x3]
        = [[x0, x3, x2, x1], [x3, x0, x2, x1], [x3, x2, x0, x1]] from rfl,
      show ordAt ([x0, x1] : List V) x2 [x3]
        = [[x0, x1, x3, x2], [x0, x3, x1, x2], [x3, x0, x1, x2]] from rfl,
      show ordAt ([x0, x1, x2] : List V) x3 ([] : List V) = [[x0, x1, x2, x3]] from rfl]
    simp only [map_add, B_Yword_quad, c321, c210, c032, c302, c021, c320, c201, c013, c132,
      c031, c312, c301, c012, c123, hsymm a x0, hsymm a x1, hsymm a x2, hsymm a x3]
    field_simp [d012, d013, d023, d123]
    rw [hD012, hD013, hD023, hD123]
    ring
  exact key

omit [AddCommGroup V] in
/-- The contiguous sub-words of length two of a four-letter word. -/
theorem infix_pair_cases (x0 x1 x2 x3 : V) {S' : List V}
    (hS' : S' <:+: [x0, x1, x2, x3]) (hlen : S'.length = 2) :
    S' = [x0, x1] ∨ S' = [x1, x2] ∨ S' = [x2, x3] := by
  obtain ⟨s, t, hst⟩ := hS'
  have hl := congrArg List.length hst
  simp only [List.length_append, hlen, List.length_cons, List.length_nil] at hl
  have hdrop : ([x0, x1, x2, x3] : List V).drop s.length = S' ++ t := by
    rw [← hst, List.append_assoc, List.drop_left]
  have hS'eq : S' = (([x0, x1, x2, x3] : List V).drop s.length).take 2 := by
    rw [hdrop, ← hlen, List.take_left]
  have hcase : s.length = 0 ∨ s.length = 1 ∨ s.length = 2 := by omega
  rcases hcase with h | h | h <;> rw [h] at hS'eq
  · exact Or.inl (by rw [hS'eq]; rfl)
  · exact Or.inr (Or.inl (by rw [hS'eq]; rfl))
  · exact Or.inr (Or.inr (by rw [hS'eq]; rfl))

/-- **The row identity is unconditional at `|S| = 4`** apart from the kinematic regularity
hypotheses: no `CrossTermVanishes` hypothesis is needed. -/
theorem rowSumNumer_four_eq_zero (hsymm : ∀ v w, B v w = B w v) (x0 x1 x2 x3 a : V)
    (h0 : B x0 x0 = 0) (h1 : B x1 x1 = 0) (h2 : B x2 x2 = 0) (h3 : B x3 x3 = 0)
    (ha : B a a = 0) (hreg : RowReg B [x0, x1, x2, x3])
    (d012 : B (x0 + x1 + x2) (x0 + x1 + x2) ≠ 0)
    (d013 : B (x0 + x1 + x3) (x0 + x1 + x3) ≠ 0)
    (d023 : B (x0 + x2 + x3) (x0 + x2 + x3) ≠ 0)
    (d123 : B (x1 + x2 + x3) (x1 + x2 + x3) ≠ 0) :
    rowSumNumer B [x0, x1, x2, x3] a = 0 := by
  refine rowSumNumer_eq_zero B hsymm ?_ ha ⟨2, by simp⟩ hreg ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3]
  · intro S' hS' hev
    have hle : S'.length ≤ 4 := by
      have := hS'.length_le
      simpa using this
    have hpar := Nat.even_iff.mp hev
    have hcase : S'.length = 0 ∨ S'.length = 2 ∨ S'.length = 4 := by omega
    rcases hcase with hc | hc | hc
    · have h0' : S' = [] := List.eq_nil_of_length_eq_zero hc
      rw [h0']
      have : ((cuts1 ([] : List V)).map fun t =>
          (-1 : K) ^ (([] : List V).length + t.1.length + 1) * B t.2.1 a *
            B a (Yvec B t.1 t.2.1 t.2.2)).sum = 0 := by
        rw [cuts1_nil]
        simp
      exact this
    · rcases infix_pair_cases x0 x1 x2 x3 hS' hc with rfl | rfl | rfl
      exacts [crossTermVanishes_two B hsymm x0 x1 a, crossTermVanishes_two B hsymm x1 x2 a,
        crossTermVanishes_two B hsymm x2 x3 a]
    · have h4 : S' = [x0, x1, x2, x3] := hS'.eq_of_length (by simp [hc])
      rw [h4]
      exact crossTermVanishes_four B hsymm x0 x1 x2 x3 a h0 h1 h2 h3 d012 d013 d023 d123

end Four

end YMEYM.CayleyRowIdentity
