/-
# The ordinary disk coefficient `K₁C` vanishes at every even `n ≥ 4`

This module assembles the off-shell one-leg row identity `R1` of `YMEYM.CayleyRowIdentity` (H1)
with the cyclic reroot of `YMEYM.CayleyReroot` and the single-soft theorem of
`YMEYM.CayleySingleSoft` into the **physical** statement about the actual ordinary disk
coefficient `YMEYM.DiskOrdinary.diskOrdinarySource`.

## The physical object keeps the distinguished hard leg in front

`DiskSource.Cvec B k P n ρ = numer B ([k 1] ++ ρ.map k ++ [(1/2 : K) • P])` (`Cvec_eq_prefixed`),
so the row sum that occurs in `diskOrdinarySource` is H1's `rowSumNumer` with the *extra prefix
letter* `x = k 1` in front of every ordering word.  For even disk input `n` the hard word
`S = (hardLabels n).map k` has **odd** length `n − 3`, so H1's unprefixed row sum is a parity
zero and is not the physical object.  The prefixed row sum

```
rowSumNumerPre B x S a = Σ_{t ∈ cuts1 S} (-1)^{|S|+|t.1|+1} (2 B t.2.1 a)
                            Σ_{r ∈ ordAt t.1 t.2.1 t.2.2} numer B ((x :: r) ++ [a])
```

is the right object: `x :: r` has even length, so H1's machinery applies to it.

## Route

1. `numer_cons_append_split` — the master decomposition of `numer B ((x :: r) ++ [a])` by the
   block containing the last letter `a`; the `a`-block is never all of `x :: r` because the
   prefix factor `blockFactor B [x] _` vanishes (`blockFactor_singleton`).
2. `partB_pre_eq_zero` — the terms with a nonempty `a`-block inside `r` vanish: exactly H1's
   `partB_eq_zero` with the prefix factor `blockFactor B (x :: c)` in place of `blockFactor B c`
   (the prefix factor depends neither on the row label nor on the suffix shuffle).
3. `partA_pre_eq` — the singleton-`a`-block terms are `4 Qpre`, a quadratic form in `a`
   (`blockFactor_eq_cross`, i.e. H1's `E0`).
4. `rowSumNumerPre_eq_quadratic` — `rowSumNumerPre B x S a = 4 Qpre B x S a`.
5. `Qpre_smul` — `Qpre B x S (c • a) = c² Qpre B x S a`.
6. `rowSumNumerPre_conserved_eq_zero` — at `a = P` with `x + Σ S + P = 0` every single term
   vanishes (`CayleyReroot.numer_reroot_zero` followed by `CayleySingleSoft.numer_soft_even`).
7. `rowSumNumerPre_half_eq_zero` — combining 4–6 at `a = P` and `a = (1/2) • P`.
8. `diskOrdinarySource_eq_rowSumNumerPre` — the dictionary from the literal `K₁` row of
   `YMEYM.DiskKernelRows` to `rowSumNumerPre`.
9. `diskOrdinarySource_eq_zero` — the all-even-`n` theorem, conditional only on kinematics and on
   H1's named `CrossTermVanishes` hypothesis for the even contiguous sub-words of `S`.
10. `diskOrdinarySource_four_of_kinematics`, `diskOrdinarySource_six_of_kinematics`,
    `diskOrdinarySource_eight_of_kinematics` — at `n = 4, 6, 8` the `CrossTermVanishes`
    hypotheses are *discharged* by H1's `crossTermVanishes_two` / `crossTermVanishes_four`, so
    these three statements are unconditional (given kinematics).

## Scope

Nothing here proves `CrossTermVanishes` for general `S`; it stays a named hypothesis of
`diskOrdinarySource_eq_zero`, exactly as in H1.  No hypothesis constrains the value, degree or
regularity of `numer`, `curr`, `Yword` or the contraction itself.
-/
import Mathlib.Tactic
import YMEYM.CayleyRowIdentity
import YMEYM.CayleyReroot
import YMEYM.DiskOrdinary

set_option autoImplicit false

namespace YMEYM.DiskOrdinaryAllN

open YMEYM.CayleyTrees YMEYM.CayleySingleSoft YMEYM.CayleyRowIdentity YMEYM.DiskKernelRows

/-! ### A. Two elementary list facts -/

section ListFacts

variable {α : Type*}

/-- A one-letter word has no even split (an even number `≥ 2` of nonempty blocks needs at least
two letters). -/
theorem evenSplits_singleton (x : α) : evenSplits [x] = [] := by
  simp [evenSplits, splits_cons, splits_nil]

/-- Every contiguous sub-word is a `take` of a `drop`. -/
theorem infix_eq_take_drop {S' l : List α} (h : S' <:+: l) :
    ∃ i : ℕ, i + S'.length ≤ l.length ∧ S' = (l.drop i).take S'.length := by
  obtain ⟨s, t, hst⟩ := h
  refine ⟨s.length, ?_, ?_⟩
  · have hl := congrArg List.length hst
    simp only [List.length_append] at hl
    omega
  · have hdrop : l.drop s.length = S' ++ t := by
      rw [← hst, List.append_assoc, List.drop_left]
    rw [hdrop, List.take_left]

end ListFacts

/-! ### B. The prefixed row sum, the prefixed `Y`-vector and the prefixed quadratic form -/

section Defs

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- **The prefixed row sum.**  H1's `CayleyRowIdentity.rowSumNumer` with the distinguished letter
`x` in front of every ordering word. -/
noncomputable def rowSumNumerPre (x : V) (S : List V) (a : V) : K :=
  ((cuts1 S).map fun t =>
    (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
      ((ordAt t.1 t.2.1 t.2.2).map fun r => numer B ((x :: r) ++ [a])).sum).sum

/-- `YvecPre B x A y C = Σ_{r ∈ ordAt A y C} Yword B (x :: r)`; a vector, independent of `a`. -/
noncomputable def YvecPre (x : V) (A : List V) (y : V) (C : List V) : V :=
  ((ordAt A y C).map fun r => Yword B (x :: r)).sum

/-- The prefixed quadratic form
`Qpre B x S a = Σ_t (-1)^{|S|+|t.1|+1} (B t.2.1 a) (B (YvecPre …) a)`. -/
noncomputable def Qpre (x : V) (S : List V) (a : V) : K :=
  ((cuts1 S).map fun t =>
    (-1 : K) ^ (S.length + t.1.length + 1) * B t.2.1 a *
      B (YvecPre B x t.1 t.2.1 t.2.2) a).sum

/-- The singleton prefix factor vanishes: a single letter has no even split. -/
theorem blockFactor_singleton (x P : V) : blockFactor B [x] P = 0 := by
  rw [blockFactor, evenSplits_singleton]
  simp

/-- **The prefixed master decomposition.**  `numer B ((x :: r) ++ [a])` split by the block
containing the last letter `a`: the `a`-block is `v ++ [a]` for a nonempty suffix `v` of `r`, or
the singleton `[a]`.  The term whose `a`-block letter content is all of `x :: r` is absent
because its prefix factor is `blockFactor B [] _ = 0`. -/
theorem numer_cons_append_split (x : V) (r : List V) (a : V) :
    numer B ((x :: r) ++ [a]) =
      ((cutsNE r).map fun cv =>
        blockFactor B (x :: cv.1) (total cv.2 + a) * curr B (cv.2 ++ [a])).sum
        + blockFactor B (x :: r) a := by
  rw [numer_append_split B (x :: r) a, cutsNE_cons]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, blockFactor_nil,
    zero_mul, zero_add]

end Defs

/-! ### C. Part B′: the terms with a nonempty `a`-block inside `r` -/

section PartB

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- The regrouped summand of the nonempty-`a`-block part of the prefixed row sum, indexed by the
decomposition `S = P ++ A ++ y :: C ++ Q`.  Compare `CayleyRowIdentity.rowG`: only the prefix
letter `x` is added to the shuffled block. -/
noncomputable def rowGpre (x : V) (S : List V) (a : V) (P A : List V) (y : V) (C Q : List V) : K :=
  (-1 : K) ^ (S.length + (P.length + A.length) + 1) * (2 * B y a) *
    ((shuffles P Q.reverse).map fun c => blockFactor B (x :: c) (total (A ++ y :: C) + a)).sum *
    ((ordAt A y C).map fun r => curr B (r ++ [a])).sum

/-- **Part B′.**  Exactly H1's `CayleyRowIdentity.partB_eq_zero` with the prefix factor
`blockFactor B (x :: c)` in place of `blockFactor B c`.  Grouping by the letter content of the
`a`-block factorises each term as `(prefix factor) × rowSumCurr` of a contiguous sub-word; the
sub-words strictly shorter than `S` vanish by the induction hypothesis, and the term whose
`a`-block content is all of `S` has prefix factor `blockFactor B [x] _ = 0`. -/
theorem partB_pre_eq_zero {x : V} {S : List V} {a : V}
    (ih : ∀ S' : List V, S' <:+: S → S'.length < S.length → rowSumCurr B S' a = 0) :
    ((cuts1 S).map fun t => (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
      ((ordAt t.1 t.2.1 t.2.2).map fun r =>
        ((cutsNE r).map fun cv =>
          blockFactor B (x :: cv.1) (total cv.2 + a) * curr B (cv.2 ++ [a])).sum).sum).sum = 0 := by
  have key : ∀ t ∈ cuts1 S,
      (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
          ((ordAt t.1 t.2.1 t.2.2).map fun r =>
            ((cutsNE r).map fun cv =>
              blockFactor B (x :: cv.1) (total cv.2 + a) * curr B (cv.2 ++ [a])).sum).sum
        = ((cuts t.1).map fun ac =>
            ((cuts t.2.2).map fun cq => rowGpre B x S a ac.1 ac.2 t.2.1 cq.1 cq.2).sum).sum := by
    intro t ht
    have h1 : ((ordAt t.1 t.2.1 t.2.2).map fun r =>
        ((cutsNE r).map fun cv =>
          blockFactor B (x :: cv.1) (total cv.2 + a) * curr B (cv.2 ++ [a])).sum).sum
        = lhsSum (fun c v => blockFactor B (x :: c) (total (v ++ [t.2.1]) + a)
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
            blockFactor B (x :: c) (total (v ++ [t.2.1]) + a) * curr B ((v ++ [t.2.1]) ++ [a])).sum
          = blockFactor B (x :: c) (total (ac.2 ++ t.2.1 :: cq.1) + a) *
            ((ordAt ac.2 t.2.1 cq.1).map fun r => curr B (r ++ [a])).sum := by
      intro c
      rw [← List.sum_map_mul_left, ordAt, List.map_map]
      simp only [Function.comp_def]
      refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
      have hmem : v ++ [t.2.1] ∈ ordAt ac.2 t.2.1 cq.1 := List.mem_map.mpr ⟨v, hv, rfl⟩
      rw [total_mem_ordAt hmem]
    rw [shPair, rowGpre, hlen1]
    rw [List.map_congr_left fun c _ => hinner c, List.sum_map_mul_right]
    ring
  rw [List.map_congr_left key]
  have hgoal : ((cuts1 S).map fun t => ((cuts t.1).map fun ac =>
      ((cuts t.2.2).map fun cq => rowGpre B x S a ac.1 ac.2 t.2.1 cq.1 cq.2).sum).sum).sum
      = bigL (rowGpre B x S a) S := rfl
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
    rw [rowGpre, hP, hQ]
    simp [blockFactor_singleton]
  · have hlt : sq.1.length < S.length := by omega
    have hzero := ih sq.1 hinfix hlt
    rw [rowSumCurr] at hzero
    have key2 : ∀ u ∈ cuts1 sq.1, rowGpre B x S a pr.1 u.1 u.2.1 u.2.2 sq.2
        = ((-1 : K) ^ (S.length + pr.1.length + sq.1.length) *
            ((shuffles pr.1 sq.2.reverse).map fun c =>
              blockFactor B (x :: c) (total sq.1 + a)).sum) *
          ((-1 : K) ^ (sq.1.length + u.1.length + 1) * (2 * B u.2.1 a) *
            ((ordAt u.1 u.2.1 u.2.2).map fun r => curr B (r ++ [a])).sum) := by
      intro u hu
      have hu1 : u.1 ++ u.2.1 :: u.2.2 = sq.1 := mem_cuts1.mp hu
      rw [rowGpre, hu1]
      have hsign : (-1 : K) ^ (S.length + (pr.1.length + u.1.length) + 1)
          = (-1 : K) ^ (S.length + pr.1.length + sq.1.length)
            * (-1 : K) ^ (sq.1.length + u.1.length + 1) := by
        rw [← pow_add, show S.length + pr.1.length + sq.1.length + (sq.1.length + u.1.length + 1)
          = (S.length + (pr.1.length + u.1.length) + 1) + 2 * sq.1.length by omega,
          neg_one_pow_add_two_mul]
      rw [hsign]
      ring
    rw [List.map_congr_left key2, List.sum_map_mul_left, hzero, mul_zero]

end PartB

/-! ### D. Part A′: the singleton-`a`-block terms, and the quadratic form -/

section PartA

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- **Part A′.**  By `blockFactor_eq_cross` (H1's `E0`) the singleton-`a`-block factor of the
prefixed word `x :: r` is `2 B (Yword B (x :: r)) a`, so the singleton part of the prefixed row
sum is `4 Qpre`. -/
theorem partA_pre_eq {x : V} {S : List V} {a : V} (hsymm : ∀ v w, B v w = B w v)
    (ha : B a a = 0) (hx : B x x = 0) (hnull : ∀ y ∈ S, B y y = 0)
    (hodd : S.length % 2 = 1)
    (hregE0 : ∀ t ∈ cuts1 S, ∀ r ∈ ordAt t.1 t.2.1 t.2.2, Reg B ((x :: r) ++ [(0 : V)])) :
    ((cuts1 S).map fun t => (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
      ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B (x :: r) a).sum).sum
      = 4 * Qpre B x S a := by
  rw [Qpre]
  have key : ∀ t ∈ cuts1 S,
      (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
          ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B (x :: r) a).sum
        = 4 * ((-1 : K) ^ (S.length + t.1.length + 1) * B t.2.1 a *
            B (YvecPre B x t.1 t.2.1 t.2.2) a) := by
    intro t ht
    have hS : t.1 ++ t.2.1 :: t.2.2 = S := mem_cuts1.mp ht
    have h1 : ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B (x :: r) a).sum
        = 2 * B (YvecPre B x t.1 t.2.1 t.2.2) a := by
      rw [YvecPre, map_sum_left, List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
      simp only [Function.comp_def]
      refine blockFactor_eq_cross B hsymm ha ?_ ?_ (hregE0 t ht r hr)
      · have hl := length_mem_ordAt hr
        rw [hS] at hl
        simp only [List.length_cons]
        omega
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · have hsub := subset_mem_ordAt hr
          rw [hS] at hsub
          exact hnull y (hsub hy')
    rw [h1]
    ring
  rw [List.map_congr_left key, List.sum_map_mul_left]

/-- **The prefixed row sum is a quadratic form in `a`.**  Part B′ vanishes by the row identity for
the strictly shorter contiguous sub-words, and part A′ is `4 Qpre`. -/
theorem rowSumNumerPre_eq_quadratic {x : V} {S : List V} {a : V} (hsymm : ∀ v w, B v w = B w v)
    (hx : B x x = 0) (hnull : ∀ y ∈ S, B y y = 0) (ha : B a a = 0)
    (hodd : S.length % 2 = 1) (hrowreg : RowReg B S)
    (hregE0 : ∀ t ∈ cuts1 S, ∀ r ∈ ordAt t.1 t.2.1 t.2.2, Reg B ((x :: r) ++ [(0 : V)]))
    (hcross : ∀ S' : List V, S' <:+: S → Even S'.length → CrossTermVanishes B S' a) :
    rowSumNumerPre B x S a = 4 * Qpre B x S a := by
  have ih : ∀ S' : List V, S' <:+: S → S'.length < S.length → rowSumCurr B S' a = 0 := by
    intro S' hS' _
    rcases Nat.even_or_odd S'.length with hpar | hpar
    · exact rowSumCurr_eq_zero B hsymm (fun y hy => hnull y (hS'.subset hy)) ha hpar
        (RowReg.mono B hrowreg hS') fun S'' hS'' hev => hcross S'' (hS''.trans hS') hev
    · exact rowSumCurr_eq_zero_of_odd B (Nat.odd_iff.mp hpar)
  rw [rowSumNumerPre]
  have hsplit : ∀ t ∈ cuts1 S,
      (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
          ((ordAt t.1 t.2.1 t.2.2).map fun r => numer B ((x :: r) ++ [a])).sum
        = ((-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
            ((ordAt t.1 t.2.1 t.2.2).map fun r =>
              ((cutsNE r).map fun cv =>
                blockFactor B (x :: cv.1) (total cv.2 + a) * curr B (cv.2 ++ [a])).sum).sum)
          + ((-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
            ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B (x :: r) a).sum) := by
    intro t ht
    rw [← mul_add, ← sum_map_add]
    exact congrArg (fun z => (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) * z)
      (congrArg List.sum (List.map_congr_left fun r _ => numer_cons_append_split B x r a))
  rw [List.map_congr_left hsplit, sum_map_add, partB_pre_eq_zero B ih, zero_add,
    partA_pre_eq B hsymm ha hx hnull hodd hregE0]

/-- **Homogeneity of `Qpre`** (bilinearity of `B`; `YvecPre` does not depend on `a`). -/
theorem Qpre_smul (x : V) (S : List V) (a : V) (c : K) :
    Qpre B x S (c • a) = c ^ 2 * Qpre B x S a := by
  rw [Qpre, Qpre, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [map_smul, smul_eq_mul]
  ring

end PartA

/-! ### E. The root Adler zero: the prefixed row sum at the conserved leg -/

section Adler

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- **The `a = P` evaluation is a termwise zero.**  Under total conservation `x + Σ S + a = 0`
each single word `(x :: r) ++ [a]` reroots (`CayleyReroot.numer_reroot_zero`) to the soft word
`(r ++ [a]) ++ [0]`, whose numerator vanishes because the soft letter sits at an odd one-based
position (`CayleySingleSoft.numer_soft_even`).  No symmetry of `B` and no `CrossTermVanishes`
hypothesis is used. -/
theorem rowSumNumerPre_conserved_eq_zero {x : V} {S : List V} {a : V}
    (hcons : x + S.sum + a = 0) (ha : B a a = 0) (hnull : ∀ y ∈ S, B y y = 0)
    (hodd : S.length % 2 = 1)
    (hregSoft : ∀ t ∈ cuts1 S, ∀ r ∈ ordAt t.1 t.2.1 t.2.2, Reg B ((r ++ [a]) ++ [(0 : V)])) :
    rowSumNumerPre B x S a = 0 := by
  rw [rowSumNumerPre]
  refine List.sum_eq_zero ?_
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  have hS : t.1 ++ t.2.1 :: t.2.2 = S := mem_cuts1.mp ht
  have hin : ((ordAt t.1 t.2.1 t.2.2).map fun r => numer B ((x :: r) ++ [a])).sum = 0 := by
    refine List.sum_eq_zero ?_
    intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    have hlen : r.length = S.length := by
      have hl := length_mem_ordAt hr
      rw [hS] at hl
      exact hl
    have hsum : r.sum = S.sum := by
      have hs := total_mem_ordAt hr
      rw [hS] at hs
      exact hs
    have hsub : r ⊆ S := by
      have hs := subset_mem_ordAt hr
      rw [hS] at hs
      exact hs
    have hw2 : (r ++ [a]).length % 2 = 0 := by
      simp only [List.length_append, List.length_singleton, hlen]
      omega
    have hcons' : x + (r ++ [a]).sum = 0 := by
      rw [List.sum_append, List.sum_singleton, hsum, ← add_assoc]
      exact hcons
    have h1 : numer B ((x :: r) ++ [a]) = numer B ((r ++ [a]) ++ [(0 : V)]) := by
      rw [List.cons_append]
      exact CayleyReroot.numer_reroot_zero B x (r ++ [a]) hw2 hcons'
    rw [h1]
    refine numer_soft_even (B := B) (r ++ [a]) [] ?_ ?_ ?_ hw2
    · intro v hv
      simp only [List.append_nil, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hnull v (hsub hv)
      · exact ha
    · exact hregSoft t ht r hr
    · simp only [List.length_append, List.length_cons, List.length_nil, hlen]
      omega
  rw [hin, mul_zero]

/-- **The prefixed row sum vanishes at the half-parent `(1/2) • P`.**  By the quadratic form
(`rowSumNumerPre_eq_quadratic`) and its homogeneity (`Qpre_smul`), the root Adler zero at `a = P`
propagates to `a = (1/2) • P`.  No characteristic hypothesis is needed: the factor `4` is never
divided out. -/
theorem rowSumNumerPre_half_eq_zero {x : V} {S : List V} {P : V} (hsymm : ∀ v w, B v w = B w v)
    (hx : B x x = 0) (hnull : ∀ y ∈ S, B y y = 0) (hP : B P P = 0)
    (hodd : S.length % 2 = 1) (hrowreg : RowReg B S)
    (hregE0 : ∀ t ∈ cuts1 S, ∀ r ∈ ordAt t.1 t.2.1 t.2.2, Reg B ((x :: r) ++ [(0 : V)]))
    (hregSoft : ∀ t ∈ cuts1 S, ∀ r ∈ ordAt t.1 t.2.1 t.2.2, Reg B ((r ++ [P]) ++ [(0 : V)]))
    (hcons : x + S.sum + P = 0)
    (hcross : ∀ S' : List V, S' <:+: S → Even S'.length →
      CrossTermVanishes B S' P ∧ CrossTermVanishes B S' ((1 / 2 : K) • P)) :
    rowSumNumerPre B x S ((1 / 2 : K) • P) = 0 := by
  have hhalf : B ((1 / 2 : K) • P) ((1 / 2 : K) • P) = 0 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hP, mul_zero]
  have hzeroP : rowSumNumerPre B x S P = 0 :=
    rowSumNumerPre_conserved_eq_zero B hcons hP hnull hodd hregSoft
  have hQP : (4 : K) * Qpre B x S P = 0 := by
    rw [← rowSumNumerPre_eq_quadratic B hsymm hx hnull hP hodd hrowreg hregE0
      fun S' hS' hev => (hcross S' hS' hev).1]
    exact hzeroP
  rw [rowSumNumerPre_eq_quadratic B hsymm hx hnull hhalf hodd hrowreg hregE0
    (fun S' hS' hev => (hcross S' hS' hev).2), Qpre_smul,
    show (4 : K) * ((1 / 2 : K) ^ 2 * Qpre B x S P)
      = (1 / 2 : K) ^ 2 * (4 * Qpre B x S P) from by ring, hQP, mul_zero]

end Adler

/-! ### F. The dictionary: from the literal `K₁` row to the prefixed row sum -/

section Regrouping

/-- **Regrouping a basis-indexed double sum.**  If the basis `L` is `Nodup` and every term of `T`
is attached (through `key`) to a basis element, then summing over the basis the terms attached to
each basis element is the same as summing over all terms. -/
theorem sum_map_filter_key {α β M : Type*} [AddCommMonoid M] [DecidableEq β]
    (key : α → β) (g : α → M) :
    ∀ L : List β, L.Nodup → ∀ T : List α, (∀ t ∈ T, key t ∈ L) →
      (L.map fun b => ((T.filter fun t => decide (key t = b)).map g).sum).sum
        = (T.map g).sum := by
  intro L
  induction L with
  | nil =>
    intro _ T hT
    have hT0 : T = [] := by
      cases T with
      | nil => rfl
      | cons t ts => exact absurd (hT t (List.mem_cons_self ..)) (by simp)
    subst hT0
    simp
  | cons b L ih =>
    intro hnd T hT
    obtain ⟨hbL, hL⟩ := List.nodup_cons.mp hnd
    have hsum : ((T.filter fun t => decide (key t = b)).map g).sum
        + ((T.filter fun t => !decide (key t = b)).map g).sum = (T.map g).sum := by
      have h := ((List.filter_append_perm (fun t => decide (key t = b)) T).map g).sum_eq
      rwa [List.map_append, List.sum_append] at h
    have hmemT : ∀ t ∈ T.filter (fun t => !decide (key t = b)), key t ∈ L := by
      intro t ht
      rw [List.mem_filter] at ht
      have hne : key t ≠ b := by simpa using ht.2
      rcases List.mem_cons.mp (hT t ht.1) with heq | h
      · exact absurd heq hne
      · exact h
    have hfil : ∀ b' ∈ L,
        ((T.filter fun t => !decide (key t = b)).filter fun t => decide (key t = b'))
          = T.filter fun t => decide (key t = b') := by
      intro b' hb'
      rw [List.filter_filter]
      refine List.filter_congr fun t _ => ?_
      by_cases h : key t = b'
      · have hne : b' ≠ b := by
          rintro rfl
          exact hbL hb'
        simp [h, hne]
      · simp [h]
    have hIH : (L.map fun b' => ((T.filter fun t => decide (key t = b')).map g).sum).sum
        = ((T.filter fun t => !decide (key t = b)).map g).sum := by
      rw [← ih hL (T.filter fun t => !decide (key t = b)) hmemT]
      exact congrArg List.sum (List.map_congr_left fun b' hb' => by rw [hfil b' hb'])
    simp only [List.map_cons, List.sum_cons]
    rw [hIH]
    exact hsum

end Regrouping

section Dict

variable {K : Type*} [Field K]

/-- The basis columns are pairwise distinct. -/
theorem columns_nodup (n : ℕ) : (columns n).Nodup :=
  (List.permutations_perm_permutations' (hardLabels n)).nodup_iff.mp
    (List.nodup_permutations _ List.nodup_range')

/-- Every signed term of a canonical row is attached to a basis column
(`perm_hardLabels_of_mem_orderings` plus `List.mem_permutations'`). -/
theorem mem_columns_of_mem_terms (n : ℕ) (hn : 4 ≤ n) {t : ℕ × List ℕ} (ht : t ∈ terms n) :
    t.2 ∈ columns n := by
  rw [terms, List.mem_flatMap] at ht
  obtain ⟨l, hl, ht'⟩ := ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht'
  have hl' : l ∈ List.range' 2 (n - 3) := hl
  obtain ⟨h2, hlt⟩ := List.mem_range'_1.mp hl'
  exact List.mem_permutations'.mpr (perm_hardLabels_of_mem_orderings n l h2 (by omega) r hr)

/-- **The `K₁` contraction regrouped by the row label.**  Every ordering `ρ ∈ orderings n ℓ` is a
permutation of the hard labels, hence occurs exactly once among the basis columns; regrouping the
double sum over `columns n × termsOf n ρ` as the sum over `terms n` gives
`Σ_ℓ η_ℓ q_ℓ Σ_{ρ ∈ orderings n ℓ} C_ρ`. -/
theorem diskOrdinary_eq_sum_terms (n : ℕ) (hn : 4 ≤ n) (s : ℕ → ℕ → K) (C : List ℕ → K) :
    DiskOrdinary.diskOrdinary n s C
      = ((hardLabels n).map fun l =>
          (eta n l : K) * q n s l * ((orderings n l).map C).sum).sum := by
  have step1 : DiskOrdinary.diskOrdinary n s C
      = ((columns n).map fun r =>
          (((terms n).filter fun t => decide (t.2 = r)).map fun t =>
            (eta n t.1 : K) * q n s t.1 * C t.2).sum).sum := by
    rw [DiskOrdinary.diskOrdinary]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    rw [K1row, termsOf, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have h2 : t.2 = r := by
      rw [List.mem_filter] at ht
      simpa using ht.2
    rw [h2]
  have hkey := sum_map_filter_key (fun t : ℕ × List ℕ => t.2)
    (fun t : ℕ × List ℕ => (eta n t.1 : K) * q n s t.1 * C t.2) (columns n) (columns_nodup n)
    (terms n) fun t ht => mem_columns_of_mem_terms n hn ht
  rw [step1, hkey, terms, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  rw [List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun r _ => rfl)

end Dict

section Physical

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- **The hard-leg/parent entry of the general-`n` equal-split dictionary.**  For a hard label
`ℓ ∈ hardLabels n` the frequency `q_ℓ = s_{ℓ,n−1}` is `2 B (k ℓ) (P/2)`. -/
theorem mandelstam_hard_parent (k : ℕ → V) (P : V) (n : ℕ) (hn : 4 ≤ n) {l : ℕ}
    (hl : l ∈ hardLabels n) :
    DiskSource.mandelstam B k P n l (n - 1) = 2 * B (k l) ((1 / 2 : K) • P) := by
  have hl' : l ∈ List.range' 2 (n - 3) := hl
  obtain ⟨h2, hlt⟩ := List.mem_range'_1.mp hl'
  have e1 : DiskSource.endpointLegN K k P n l = k l := by
    have hc : 1 ≤ l ∧ l ≤ n - 2 := by omega
    simp [DiskSource.endpointLegN, hc]
  have e2 : DiskSource.endpointLegN K k P n (n - 1) = (1 / 2 : K) • P := by
    show (if 1 ≤ n - 1 ∧ n - 1 ≤ n - 2 then k (n - 1) else
      if n - 1 = n - 1 ∨ n - 1 = n then (1 / 2 : K) • P else 0) = (1 / 2 : K) • P
    rw [if_neg (show ¬(1 ≤ n - 1 ∧ n - 1 ≤ n - 2) by omega),
      if_pos (show n - 1 = n - 1 ∨ n - 1 = n from Or.inl rfl)]
  show 2 * B (DiskSource.endpointLegN K k P n l)
      (DiskSource.endpointLegN K k P n (n - 1)) = _
  rw [e1, e2]

/-- **The physical disk column keeps the distinguished hard leg in front.**  `Cvec` is the
root-last Cayley amplitude of `(k₁, k_ρ, P/2, P/2)`, whose amputated word is
`[k₁] ++ ρ.map k ++ [P/2]`. -/
theorem Cvec_eq_prefixed (k : ℕ → V) (P : V) (n : ℕ) (r : List ℕ) :
    DiskSource.Cvec B k P n r = numer B ([k 1] ++ r.map k ++ [(1 / 2 : K) • P]) := by
  rw [DiskSource.Cvec, amplitude,
    show ([k 1] ++ r.map k ++ [(1 / 2 : K) • P, (1 / 2 : K) • P] : List V)
      = ([k 1] ++ r.map k ++ [(1 / 2 : K) • P]) ++ [(1 / 2 : K) • P] from by
        simp [List.append_assoc],
    List.dropLast_concat]

/-- **The prefixed dictionary (H1.5 with the prefix letter).**  The prefixed row sum of the
vector word `S = (hardLabels n).map k` is the literal `K₁`-row-weighted sum of
`YMEYM.DiskKernelRows` (signs `eta n ℓ`, orderings `orderings n ℓ`, frequencies
`2 B (k ℓ) a`). -/
theorem rowSumNumerPre_eq_K1row_form (n : ℕ) (hn : 4 ≤ n) (k : ℕ → V) (x a : V) :
    rowSumNumerPre B x ((hardLabels n).map k) a
      = ((hardLabels n).map fun l => (eta n l : K) * (2 * B (k l) a) *
          ((orderings n l).map fun r => numer B ((x :: r.map k) ++ [a])).sum).sum := by
  rw [rowSumNumerPre, cuts1_map, List.map_map, hardLabels, cuts1_range', List.map_map]
  refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
  obtain ⟨hl2, hln⟩ := List.mem_range'_1.mp hl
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

/-- **H2.8.**  The actual ordinary disk coefficient is the prefixed row sum of the hard word at
the half-parent `(1/2) • P`. -/
theorem diskOrdinarySource_eq_rowSumNumerPre (k : ℕ → V) (P : V) (n : ℕ) (hn : 4 ≤ n) :
    DiskOrdinary.diskOrdinarySource B k P n
      = rowSumNumerPre B (k 1) ((hardLabels n).map k) ((1 / 2 : K) • P) := by
  rw [DiskOrdinary.diskOrdinarySource, diskOrdinary_eq_sum_terms n hn,
    rowSumNumerPre_eq_K1row_form B n hn k (k 1) ((1 / 2 : K) • P)]
  refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
  rw [q, mandelstam_hard_parent B k P n hn hl]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun r _ => Cvec_eq_prefixed B k P n r)

omit [AddCommGroup V] in
/-- The decompositions of the mapped hard word are the relabelled `DiskKernelRows.orderings`. -/
theorem ordAt_of_mem_cuts1_hardLabels (n : ℕ) (hn : 4 ≤ n) (k : ℕ → V)
    {t : List V × V × List V} (ht : t ∈ cuts1 ((hardLabels n).map k)) :
    ∃ l ∈ hardLabels n, ordAt t.1 t.2.1 t.2.2 = (orderings n l).map (List.map k) := by
  rw [hardLabels, cuts1_map] at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  rw [cuts1_range'] at hu
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu
  refine ⟨l, hl, ?_⟩
  have hup : 2 + (n - 3) - l - 1 = n - 2 - l := by omega
  have h := ordAt_map (V := V) n l k
  rw [← hup] at h
  exact h

/-- The cross term of the empty word is the empty sum. -/
theorem crossTermVanishes_nil (a : V) : CrossTermVanishes B [] a := by
  have h : ((cuts1 ([] : List V)).map fun t =>
      (-1 : K) ^ (([] : List V).length + t.1.length + 1) * B t.2.1 a *
        B a (Yvec B t.1 t.2.1 t.2.2)).sum = 0 := by
    rw [cuts1_nil]
    simp
  exact h

/-! ### G. The all-even-`n` theorem -/

/-- **`B^{[0]} = 0` at every even `n ≥ 4` (raw `K₁C` form).**  The actual ordinary once-inserted
disk coefficient `DiskOrdinary.diskOrdinarySource B k P n` vanishes for every even `n ≥ 4`.

Hypotheses.  `B` symmetric; the distinguished hard leg `k 1` and every hard leg `k ℓ`
(`ℓ ∈ hardLabels n`) and the parent `P` null; momentum conservation
`k₁ + Σ_{ℓ} k_ℓ + P = 0`; the row-regularity `RowReg` of the hard word and the two explicit
channel-norm families `hregE0` (for the `E0` identity of the prefixed ordering words) and
`hregSoft` (for the single-soft identity of the rerooted words); and H1's named sub-lemma
`CrossTermVanishes` for every contiguous sub-word of even length, at `P` and at `(1/2) • P`.

No hypothesis constrains the value, degree or regularity of `numer`, `curr`, `Yword` or the
contraction itself. -/
theorem diskOrdinarySource_eq_zero (n : ℕ) (hn : 4 ≤ n) (heven : Even n) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v) (hx : B (k 1) (k 1) = 0)
    (hnull : ∀ l ∈ hardLabels n, B (k l) (k l) = 0) (hP : B P P = 0)
    (hcons : k 1 + ((hardLabels n).map k).sum + P = 0)
    (hrowreg : RowReg B ((hardLabels n).map k))
    (hregE0 : ∀ l ∈ hardLabels n, ∀ r ∈ orderings n l, Reg B (k 1 :: r.map k ++ [(0 : V)]))
    (hregSoft : ∀ l ∈ hardLabels n, ∀ r ∈ orderings n l, Reg B (r.map k ++ [P] ++ [(0 : V)]))
    (hcross : ∀ S' : List V, S' <:+: (hardLabels n).map k → Even S'.length →
      CrossTermVanishes B S' P ∧ CrossTermVanishes B S' ((1 / 2 : K) • P)) :
    DiskOrdinary.diskOrdinarySource B k P n = 0 := by
  rw [diskOrdinarySource_eq_rowSumNumerPre B k P n hn]
  refine rowSumNumerPre_half_eq_zero B hsymm hx ?_ hP ?_ hrowreg ?_ ?_ hcons hcross
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
    exact hnull l hl
  · obtain ⟨m, hm⟩ := heven
    simp only [List.length_map, hardLabels, List.length_range']
    omega
  · intro t ht r hr
    obtain ⟨l, hl, heq⟩ := ordAt_of_mem_cuts1_hardLabels n hn k ht
    rw [heq] at hr
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hr
    exact hregE0 l hl ρ hρ
  · intro t ht r hr
    obtain ⟨l, hl, heq⟩ := ordAt_of_mem_cuts1_hardLabels n hn k ht
    rw [heq] at hr
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hr
    exact hregSoft l hl ρ hρ

/-! ### H. `n = 4, 6, 8`: the `CrossTermVanishes` hypotheses are discharged -/

/-- **`n = 4`, unconditional.**  The hard word is `[k 2]`; its only even contiguous sub-word is
the empty one, so no `CrossTermVanishes` hypothesis survives. -/
theorem diskOrdinarySource_four_of_kinematics (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v) (hx : B (k 1) (k 1) = 0)
    (hnull : ∀ l ∈ hardLabels 4, B (k l) (k l) = 0) (hP : B P P = 0)
    (hcons : k 1 + ((hardLabels 4).map k).sum + P = 0)
    (hrowreg : RowReg B ((hardLabels 4).map k))
    (hregE0 : ∀ l ∈ hardLabels 4, ∀ r ∈ orderings 4 l, Reg B (k 1 :: r.map k ++ [(0 : V)]))
    (hregSoft : ∀ l ∈ hardLabels 4, ∀ r ∈ orderings 4 l, Reg B (r.map k ++ [P] ++ [(0 : V)])) :
    DiskOrdinary.diskOrdinarySource B k P 4 = 0 := by
  refine diskOrdinarySource_eq_zero B 4 le_rfl ⟨2, rfl⟩ k P hsymm hx hnull hP hcons hrowreg
    hregE0 hregSoft ?_
  intro S' hS' hev
  have hS4 : ((hardLabels 4).map k) = [k 2] := rfl
  rw [hS4] at hS'
  obtain ⟨i, hi, -⟩ := infix_eq_take_drop hS'
  have hlen1 : ([k 2] : List V).length = 1 := rfl
  rw [hlen1] at hi
  have hpar := Nat.even_iff.mp hev
  have h0 : S' = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst h0
  exact ⟨crossTermVanishes_nil B P, crossTermVanishes_nil B _⟩

/-- **`n = 6`, unconditional.**  The hard word is `[k 2, k 3, k 4]`; its even contiguous
sub-words are the empty word and the two adjacent pairs, all discharged by H1's
`crossTermVanishes_two`. -/
theorem diskOrdinarySource_six_of_kinematics (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v) (hx : B (k 1) (k 1) = 0)
    (hnull : ∀ l ∈ hardLabels 6, B (k l) (k l) = 0) (hP : B P P = 0)
    (hcons : k 1 + ((hardLabels 6).map k).sum + P = 0)
    (hrowreg : RowReg B ((hardLabels 6).map k))
    (hregE0 : ∀ l ∈ hardLabels 6, ∀ r ∈ orderings 6 l, Reg B (k 1 :: r.map k ++ [(0 : V)]))
    (hregSoft : ∀ l ∈ hardLabels 6, ∀ r ∈ orderings 6 l, Reg B (r.map k ++ [P] ++ [(0 : V)])) :
    DiskOrdinary.diskOrdinarySource B k P 6 = 0 := by
  refine diskOrdinarySource_eq_zero B 6 (by norm_num) ⟨3, rfl⟩ k P hsymm hx hnull hP hcons
    hrowreg hregE0 hregSoft ?_
  intro S' hS' hev
  have hS6 : ((hardLabels 6).map k) = [k 2, k 3, k 4] := rfl
  rw [hS6] at hS'
  obtain ⟨i, hi, hS⟩ := infix_eq_take_drop hS'
  have hlen3 : ([k 2, k 3, k 4] : List V).length = 3 := rfl
  rw [hlen3] at hi
  have hpar := Nat.even_iff.mp hev
  have hcase : S'.length = 0 ∨ S'.length = 2 := by omega
  rcases hcase with hc | hc
  · have h0 : S' = [] := List.eq_nil_of_length_eq_zero hc
    subst h0
    exact ⟨crossTermVanishes_nil B P, crossTermVanishes_nil B _⟩
  · rw [hc] at hS
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · rw [show S' = [k 2, k 3] from hS]
      exact ⟨crossTermVanishes_two B hsymm _ _ _, crossTermVanishes_two B hsymm _ _ _⟩
    · rw [show S' = [k 3, k 4] from hS]
      exact ⟨crossTermVanishes_two B hsymm _ _ _, crossTermVanishes_two B hsymm _ _ _⟩

/-- **`n = 8`, unconditional given the seven three-hard-leg channel norms.**  The hard word is
`[k 2, k 3, k 4, k 5, k 6]`; its even contiguous sub-words are the empty word, the four adjacent
pairs (H1's `crossTermVanishes_two`) and the two adjacent quadruples (H1's
`crossTermVanishes_four`, which needs exactly the four three-letter channel norms of the
quadruple and nothing about `a`).  This is the paper's `n = 8` instance of `eq:ordinary-alln`. -/
theorem diskOrdinarySource_eight_of_kinematics (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v) (hx : B (k 1) (k 1) = 0)
    (hnull : ∀ l ∈ hardLabels 8, B (k l) (k l) = 0) (hP : B P P = 0)
    (hcons : k 1 + ((hardLabels 8).map k).sum + P = 0)
    (hrowreg : RowReg B ((hardLabels 8).map k))
    (hregE0 : ∀ l ∈ hardLabels 8, ∀ r ∈ orderings 8 l, Reg B (k 1 :: r.map k ++ [(0 : V)]))
    (hregSoft : ∀ l ∈ hardLabels 8, ∀ r ∈ orderings 8 l, Reg B (r.map k ++ [P] ++ [(0 : V)]))
    (d234 : B (k 2 + k 3 + k 4) (k 2 + k 3 + k 4) ≠ 0)
    (d235 : B (k 2 + k 3 + k 5) (k 2 + k 3 + k 5) ≠ 0)
    (d245 : B (k 2 + k 4 + k 5) (k 2 + k 4 + k 5) ≠ 0)
    (d345 : B (k 3 + k 4 + k 5) (k 3 + k 4 + k 5) ≠ 0)
    (d346 : B (k 3 + k 4 + k 6) (k 3 + k 4 + k 6) ≠ 0)
    (d356 : B (k 3 + k 5 + k 6) (k 3 + k 5 + k 6) ≠ 0)
    (d456 : B (k 4 + k 5 + k 6) (k 4 + k 5 + k 6) ≠ 0) :
    DiskOrdinary.diskOrdinarySource B k P 8 = 0 := by
  have hmem : ∀ j : ℕ, j ∈ ([2, 3, 4, 5, 6] : List ℕ) → B (k j) (k j) = 0 := fun j hj => hnull j hj
  have n2 : B (k 2) (k 2) = 0 := hmem 2 (by simp)
  have n3 : B (k 3) (k 3) = 0 := hmem 3 (by simp)
  have n4 : B (k 4) (k 4) = 0 := hmem 4 (by simp)
  have n5 : B (k 5) (k 5) = 0 := hmem 5 (by simp)
  have n6 : B (k 6) (k 6) = 0 := hmem 6 (by simp)
  refine diskOrdinarySource_eq_zero B 8 (by norm_num) ⟨4, rfl⟩ k P hsymm hx hnull hP hcons
    hrowreg hregE0 hregSoft ?_
  intro S' hS' hev
  have hS8 : ((hardLabels 8).map k) = [k 2, k 3, k 4, k 5, k 6] := rfl
  rw [hS8] at hS'
  obtain ⟨i, hi, hS⟩ := infix_eq_take_drop hS'
  have hlen5 : ([k 2, k 3, k 4, k 5, k 6] : List V).length = 5 := rfl
  rw [hlen5] at hi
  have hpar := Nat.even_iff.mp hev
  have hcase : S'.length = 0 ∨ S'.length = 2 ∨ S'.length = 4 := by omega
  rcases hcase with hc | hc | hc
  · have h0 : S' = [] := List.eq_nil_of_length_eq_zero hc
    subst h0
    exact ⟨crossTermVanishes_nil B P, crossTermVanishes_nil B _⟩
  · rw [hc] at hS
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · rw [show S' = [k 2, k 3] from hS]
      exact ⟨crossTermVanishes_two B hsymm _ _ _, crossTermVanishes_two B hsymm _ _ _⟩
    · rw [show S' = [k 3, k 4] from hS]
      exact ⟨crossTermVanishes_two B hsymm _ _ _, crossTermVanishes_two B hsymm _ _ _⟩
    · rw [show S' = [k 4, k 5] from hS]
      exact ⟨crossTermVanishes_two B hsymm _ _ _, crossTermVanishes_two B hsymm _ _ _⟩
    · rw [show S' = [k 5, k 6] from hS]
      exact ⟨crossTermVanishes_two B hsymm _ _ _, crossTermVanishes_two B hsymm _ _ _⟩
  · rw [hc] at hS
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · rw [show S' = [k 2, k 3, k 4, k 5] from hS]
      exact ⟨crossTermVanishes_four B hsymm _ _ _ _ _ n2 n3 n4 n5 d234 d235 d245 d345,
        crossTermVanishes_four B hsymm _ _ _ _ _ n2 n3 n4 n5 d234 d235 d245 d345⟩
    · rw [show S' = [k 3, k 4, k 5, k 6] from hS]
      exact ⟨crossTermVanishes_four B hsymm _ _ _ _ _ n3 n4 n5 n6 d345 d346 d356 d456,
        crossTermVanishes_four B hsymm _ _ _ _ _ n3 n4 n5 n6 d345 d346 d356 d456⟩

end Physical

end YMEYM.DiskOrdinaryAllN
