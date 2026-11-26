import YMEYM.FirstDifferenceInduction
import YMEYM.DiskSource

/-!
# Difference and reindexing algebra of `ShiftData`, and the two three-state zeros

This module is **generic algebra plus one finite (`n = 4`) computation** on the frozen
definitions of `YMEYM.FirstDifferenceData`, `YMEYM.PoleRemoval`, `YMEYM.DiskKernelRows`,
`YMEYM.DiskSource` and `YMEYM.ChiralAction`.  Nothing physical is assumed: every hypothesis
below is either an equality of pion counts, a degree bound on a supplied polynomial, or a
statement about momenta (nullness, conservation, symmetry of the metric).

## Contents

* **A. Reindexing.**  `ShiftData.reindex h d` transports a `ShiftData K n` along `h : n = n'`,
  keeping the numerator and the channel set and precomposing the soft-point table with
  `Option.map (Fin.cast h.symm)`.  All four data fields and the three conditions
  (`pionSoft`, `singletSoft`, `zeroResidues`) are transported unchanged.

* **B. Differences.**  `ShiftData.sub d N' hdeg` is the `ShiftData` whose numerator is
  `N' - d.numerator`, all other fields copied; its degree bound comes from
  `Polynomial.natDegree_sub_le`.  The value at the undeformed point, the two soft conditions and
  the residue condition are computed for it.  `simpleResidue` is additive in the numerator and
  homogeneous under multiplication by a constant polynomial, so the residue condition on a
  difference is exactly equality of the two residue tables.

* **C. The three-state zeros.**  Both sides of the paper's all-`n` target vanish identically at
  three states, i.e. at `n = 4` (`2m = n − 2 = 2` hard pions, below the paper's `m ≥ 2`):

  - local side: `treeSum_length_lt_four` — `ChiralAction.treeSum B P w = 0` whenever
    `w.length < 4`, because `ChiralAction.srcSplits` of a word shorter than four is empty
    (a source cut has at least four nonempty blocks);
  - disk side: `diskSource_three_state_zero` — `DiskSource.diskSource B k P 4 P2 = 0` **for every
    period table `P2`** and with no hypothesis whatsoever on the Cayley vector, because at
    `n = 4` the only basis column is `[2]` and both row coefficients `K₁` and `K₃` are built from
    the single invariant `s₂₃ = B(k₂, P)`, which vanishes on a null, conserved three-state
    configuration.

Nothing here proves anything about `n ≥ 6`; `DiskSource.Theorem1Statement` remains unproved.
-/

namespace YMEYM

noncomputable section

open Polynomial

/-! ### A. Reindexing a `ShiftData` -/

section Reindex

variable {K : Type*} [Field K] {n n' : ℕ}

/-- **Transport of `ShiftData` along an equality of pion counts.**  The numerator, the channel
set and the degree bound are unchanged; the soft-point table is precomposed with
`Option.map (Fin.cast h.symm)`, which is a bijection of `Option (Fin n')` with `Option (Fin n)`
fixing `none`. -/
def ShiftData.reindex (h : n = n') (d : ShiftData K n) : ShiftData K n' where
  numerator := d.numerator
  channels := d.channels
  softPoint := fun o => d.softPoint (o.map (Fin.cast h.symm))
  softPoint_injective := fun _ _ hab =>
    Option.map_injective (Fin.cast_injective h.symm) (d.softPoint_injective hab)
  softPoint_regular := fun i b hb => d.softPoint_regular (i.map (Fin.cast h.symm)) b hb
  zero_regular := d.zero_regular
  degree_bound := d.degree_bound

theorem ShiftData.reindex_numerator (h : n = n') (d : ShiftData K n) :
    (d.reindex h).numerator = d.numerator := rfl

theorem ShiftData.reindex_channels (h : n = n') (d : ShiftData K n) :
    (d.reindex h).channels = d.channels := rfl

theorem ShiftData.reindex_atZero (h : n = n') (d : ShiftData K n) :
    (d.reindex h).atZero = d.atZero := rfl

theorem ShiftData.reindex_softPoint_none (h : n = n') (d : ShiftData K n) :
    (d.reindex h).softPoint none = d.softPoint none := rfl

theorem ShiftData.reindex_softPoint_some (h : n = n') (d : ShiftData K n) (i : Fin n') :
    (d.reindex h).softPoint (some i) = d.softPoint (some (Fin.cast h.symm i)) := rfl

/-- The pion Adler conditions are transported by the reindexing bijection. -/
theorem ShiftData.reindex_pionSoft (h : n = n') (d : ShiftData K n) :
    (d.reindex h).pionSoft ↔ d.pionSoft :=
  ⟨fun hp i => hp (Fin.cast h i), fun hp i => hp (Fin.cast h.symm i)⟩

/-- The singlet condition does not see the pion labels at all. -/
theorem ShiftData.reindex_singletSoft (h : n = n') (d : ShiftData K n) :
    (d.reindex h).singletSoft ↔ d.singletSoft := Iff.rfl

end Reindex

section ReindexResidues

variable {K : Type*} [Field K] [DecidableEq K] {n n' : ℕ}

/-- The residue conditions only involve the numerator and the channels. -/
theorem ShiftData.reindex_zeroResidues (h : n = n') (d : ShiftData K n) :
    (d.reindex h).zeroResidues ↔ d.zeroResidues := Iff.rfl

end ReindexResidues

/-! ### B. The difference of two represented families -/

section Sub

variable {K : Type*} [Field K] {n : ℕ}

/-- **The difference of a second numerator with the same channel set.**  `d.sub N' hdeg`
represents `N'/D − numerator/D` with the same denominator `D = channelDenominator d.channels`,
the same soft points and the same channel set; the degree bound is
`Polynomial.natDegree_sub_le`. -/
def ShiftData.sub (d : ShiftData K n) (N' : K[X])
    (hdeg : N'.natDegree ≤ d.channels.card + 8) : ShiftData K n where
  numerator := N' - d.numerator
  channels := d.channels
  softPoint := d.softPoint
  softPoint_injective := d.softPoint_injective
  softPoint_regular := d.softPoint_regular
  zero_regular := d.zero_regular
  degree_bound := (natDegree_sub_le _ _).trans (max_le hdeg d.degree_bound)

variable (d : ShiftData K n) (N' : K[X]) (hdeg : N'.natDegree ≤ d.channels.card + 8)

theorem ShiftData.sub_numerator : (d.sub N' hdeg).numerator = N' - d.numerator := rfl

theorem ShiftData.sub_channels : (d.sub N' hdeg).channels = d.channels := rfl

theorem ShiftData.sub_softPoint : (d.sub N' hdeg).softPoint = d.softPoint := rfl

/-- The represented value at the undeformed point is the difference of the two values. -/
theorem ShiftData.sub_atZero :
    (d.sub N' hdeg).atZero =
      N'.eval 0 / (channelDenominator d.channels).eval 0 - d.atZero := by
  show (N' - d.numerator).eval 0 / (channelDenominator d.channels).eval 0 = _
  rw [eval_sub, sub_div]
  rfl

/-- Individual pion soft factors of both numerators give those of the difference. -/
theorem ShiftData.sub_pionSoft (hp : d.pionSoft)
    (hp' : ∀ i : Fin n, (X - C (d.softPoint (some i))) ∣ N') :
    (d.sub N' hdeg).pionSoft := fun i => dvd_sub (hp' i) (hp i)

/-- Order three at the singlet point for both numerators gives it for the difference. -/
theorem ShiftData.sub_singletSoft (hs : d.singletSoft)
    (hs' : (X - C (d.softPoint none)) ^ 3 ∣ N') :
    (d.sub N' hdeg).singletSoft := dvd_sub hs' hs

end Sub

section SubResidues

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

/-- `simpleResidue` is additive in the numerator. -/
theorem simpleResidue_sub (s : Finset K) (P Q : K[X]) (b : K) :
    simpleResidue s (P - Q) b = simpleResidue s P b - simpleResidue s Q b := by
  simp only [simpleResidue, eval_sub, sub_div]

/-- `simpleResidue` is homogeneous under multiplication of the numerator by a constant. -/
theorem simpleResidue_C_mul (s : Finset K) (c : K) (P : K[X]) (b : K) :
    simpleResidue s (C c * P) b = c * simpleResidue s P b := by
  simp only [simpleResidue, eval_mul, eval_C, mul_div_assoc]

/-- **Zero residues of a difference = equality of the two residue tables.** -/
theorem ShiftData.sub_zeroResidues_iff (d : ShiftData K n) (N' : K[X])
    (hdeg : N'.natDegree ≤ d.channels.card + 8) :
    (d.sub N' hdeg).zeroResidues ↔
      ∀ b ∈ d.channels,
        simpleResidue d.channels N' b = simpleResidue d.channels d.numerator b :=
  forall_congr' fun b => imp_congr_right fun _ => by
    show simpleResidue d.channels (N' - d.numerator) b = 0 ↔
      simpleResidue d.channels N' b = simpleResidue d.channels d.numerator b
    rw [simpleResidue_sub, sub_eq_zero]

end SubResidues

section ScaledDifference

variable {K : Type*} [Field K]

/-- The scaled form used downstream: a common constant factor `C c⁻¹` may be pulled out of the
difference of the two numerators, so `ShiftData.sub` may be applied either to the scaled
numerators or to the scaled difference. -/
theorem sub_numerator_C_mul (c : K) (num numDisk : K[X]) :
    C c⁻¹ * numDisk - C c⁻¹ * num = C c⁻¹ * (numDisk - num) := by ring

end ScaledDifference

/-! ### C1. The local three-state zero -/

section SrcSplits

/-- **A word shorter than four letters has no source cut.**  A member of `srcSplits w` is a list
of at least four nonempty blocks whose flatten is `w`, so `w.length ≥ 4`. -/
theorem srcSplits_eq_nil_of_length_lt_four {α : Type*} (w : List α) (hw : w.length < 4) :
    ChiralAction.srcSplits w = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  rw [ChiralAction.mem_srcSplits_iff] at hp
  obtain ⟨hflat, hne, hlen, -, -⟩ := hp
  have h1 : (p.map List.length).length ≤ (p.map List.length).sum :=
    List.length_le_sum_of_one_le _ (by
      intro i hi
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
      exact List.length_pos_iff.mpr (hne b hb))
  rw [List.length_map] at h1
  have h2 : w.length = (p.map List.length).sum := by rw [← hflat, List.length_flatten]
  omega

end SrcSplits

section LocalZero

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V)

/-- **The local chiral source of a word of fewer than four pions vanishes.**  Every rotation is
again shorter than four letters, so every inner sum ranges over the empty list of source cuts. -/
theorem treeSum_length_lt_four (P : V) {w : List V} (hw : w.length < 4) :
    ChiralAction.treeSum B P w = 0 := by
  unfold ChiralAction.treeSum
  have hz : ∀ j : ℕ, ChiralAction.srcSplits (w.rotate j) = ([] : List (List (List V))) := by
    intro j
    exact srcSplits_eq_nil_of_length_lt_four _ (by rw [List.length_rotate]; exact hw)
  simp [hz]

/-- **The three-state local source vanishes** (two hard pions: `n = 4`, `2m = 2`). -/
theorem treeSum_two (P u v : V) : ChiralAction.treeSum B P [u, v] = 0 :=
  treeSum_length_lt_four B P (by norm_num)

end LocalZero

/-! ### C2. The `n = 4` disk kernel rows -/

section FourRows

variable {K : Type*} [Field K] [CharZero K]

theorem hardLabels_four : DiskKernelRows.hardLabels 4 = [2] := rfl

theorem oddInner_four : DiskKernelRows.oddInner 4 = [] := rfl

theorem hardPairs_four : DiskKernelRows.hardPairs 4 = [] := rfl

theorem orderings_four : DiskKernelRows.orderings 4 2 = [[2]] := rfl

theorem terms_four : DiskKernelRows.terms 4 = [(2, [2])] := rfl

theorem termsOf_four : DiskKernelRows.termsOf 4 [2] = [(2, [2])] := rfl

/-- At `n = 4` the basis has the single column `ρ = [2]`. -/
theorem columns_four : DiskKernelRows.columns 4 = [[2]] := rfl

omit [Field K] [CharZero K] in
theorem q_four (s : ℕ → ℕ → K) : DiskKernelRows.q 4 s 2 = s 2 3 := rfl

omit [CharZero K] in
/-- The exponent of the single `n = 4` signed term: the two `s_{2,n−1}` contributions cancel
(`(−1)^ℓ = 1` at `ℓ = 2`) and both correction sums are empty. -/
theorem E_four (s : ℕ → ℕ → K) : DiskKernelRows.E 4 s 2 [2] = -s 1 4 := by
  rw [DiskKernelRows.E, oddInner_four, hardPairs_four]
  norm_num

omit [CharZero K] in
theorem K1row_four (s : ℕ → ℕ → K) : DiskKernelRows.K1row 4 s [2] = s 2 3 := by
  rw [DiskKernelRows.K1row, termsOf_four]
  norm_num [DiskKernelRows.eta, DiskKernelRows.q]

omit [CharZero K] in
theorem K3row_four (s : ℕ → ℕ → K) :
    DiskKernelRows.K3row 4 s [2] = -(s 2 3) * (s 1 4) ^ 2 / 2 - (s 2 3) ^ 3 / 6 := by
  rw [DiskKernelRows.K3row, termsOf_four]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, E_four]
  norm_num [DiskKernelRows.eta, DiskKernelRows.q]

omit [CharZero K] in
/-- The canonical source at `n = 4` on its one-column basis. -/
theorem diskSourceCanonical_four (s : ℕ → ℕ → K) (P2 : List ℕ → List ℕ → K) (Cf : List ℕ → K) :
    DiskKernelRows.diskSourceCanonical 4 s P2 Cf =
      2 * (DiskKernelRows.K3row 4 s [2] * Cf [2]
        + (1 / 6 : K) * (DiskKernelRows.K1row 4 s [2] * (P2 [2] [2] * Cf [2]))) := by
  rw [DiskKernelRows.diskSourceCanonical, columns_four]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

end FourRows

/-! ### C3. The three-state disk zero -/

section DiskZero

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V)

/-- `s₂₃ = 2 B(k₂, P/2) = B(k₂, P)` at `n = 4`. -/
theorem mandelstam_four_two_three (k : ℕ → V) (P : V) :
    DiskSource.mandelstam B k P 4 2 3 = B (k 2) P := by
  show 2 * B (DiskSource.endpointLegN K k P 4 2) (DiskSource.endpointLegN K k P 4 3) = _
  norm_num [DiskSource.endpointLegN]
  ring

/-- `s₁₄ = 2 B(k₁, P/2) = B(k₁, P)` at `n = 4`. -/
theorem mandelstam_four_one_four (k : ℕ → V) (P : V) :
    DiskSource.mandelstam B k P 4 1 4 = B (k 1) P := by
  show 2 * B (DiskSource.endpointLegN K k P 4 1) (DiskSource.endpointLegN K k P 4 4) = _
  norm_num [DiskSource.endpointLegN]
  ring

/-- **The three-state disk source vanishes, for every period table.**  At `n = 4` the basis has
the single column `ρ = [2]`, the single signed term is `(ℓ, ρ) = (2, [2])`, and both rows are
proportional to `s₂₃ = B(k₂, P)`.  On a null, conserved three-state configuration
(`k₁ + k₂ + P = 0`, `B(k₁,k₁) = B(k₂,k₂) = B(P,P) = 0`) one has `B(k₁,k₂) = 0` and hence
`B(k₁,P) = B(k₂,P) = 0`, so `K₁ = K₃ = 0` and the source vanishes whatever the period table `P2`
and whatever the Cayley vector are.  No hypothesis is placed on `P2` or on `Cvec`. -/
theorem diskSource_three_state_zero (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ 2 → B (k i) (k i) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 2, k i) + P = 0)
    (P2 : List ℕ → List ℕ → K) :
    DiskSource.diskSource B k P 4 P2 = 0 := by
  -- conservation in list form
  have hc : k 1 + k 2 + P = 0 := by
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton] at hcons
    exact hcons
  have h1 : B (k 1) (k 1) = 0 := hnull 1 le_rfl (by norm_num)
  have h2 : B (k 2) (k 2) = 0 := hnull 2 (by norm_num) le_rfl
  have hp : P = -(k 1 + k 2) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hc
  have s21 := hsymm (k 2) (k 1)
  -- nullness of the parent forces the single hard pairing to vanish
  have h12 : B (k 1) (k 2) = 0 := by
    have h := hP
    rw [hp] at h
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, h1, h2, s21] at h
    linear_combination h / 2
  have hk1P : B (k 1) P = 0 := by
    rw [hp]; simp only [map_add, map_neg, h1, h12]; ring
  have hk2P : B (k 2) P = 0 := by
    rw [hp]; simp only [map_add, map_neg, h2, s21, h12]; ring
  rw [DiskSource.diskSource, diskSourceCanonical_four, K1row_four, K3row_four,
    mandelstam_four_two_three, mandelstam_four_one_four, hk1P, hk2P]
  ring

/-- **The same statement in the shape of `DiskSource.Theorem1StatementOf` at `n = 4`**, i.e. with
the hypotheses written through `n - 2` and `Finset.Icc 1 (n - 2)`. -/
theorem diskSource_three_state_zero' (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ 4 - 2 → B (k i) (k i) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (4 - 2), k i) + P = 0)
    (P2 : List ℕ → List ℕ → K) :
    DiskSource.diskSource B k P 4 P2 = 0 :=
  diskSource_three_state_zero B k P hsymm hnull hP hcons P2

end DiskZero

end

end YMEYM
