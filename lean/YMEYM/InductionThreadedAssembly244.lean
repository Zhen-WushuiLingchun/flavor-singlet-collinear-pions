import YMEYM.RowLevelAssembly239
import YMEYM.HardRowIdentities232
import YMEYM.SourceCutCyclic

/-!
# 244 — induction-threaded assembly: `LowerCyclicInvariance` from the lower-order hypothesis

**This is a conditional assembly. It does not close Theorem 1 of the paper, which remains open.**

239 `RowLevelAssembly239.RowInputs` contains, inside its node-H field `hcyc`, the 234 `Prop`
`LowerCyclicInvariance G q_b Q_b (N + 2) q` for cyclic intervals `q` with `q.1 ≠ 0`: the actual disk
source of 234's Z-factorised lower configuration (hard legs `lowerLegs`, marker `K_T` at the position
of `min T₀`) equals the actual disk source of 229's contracted configuration (hard legs
`K_T :: R₀`).  This file shows:

* AD1 (`lowerWord_rotate`, `lowerLegs_rotate`, `contractedList_rotate`): the two hard-leg lists are
  cyclic rotations of each other — a pure label statement about 234 `lowerWord` (no case split
  between wrapping and non-wrapping intervals), transported through the 229 endpoint dictionary to
  031's list `((Iq p a b q).sum :: Rq p a b q).map atZero`;
* AD2 (`contractedLow` and its dictionaries): the 031-style configuration with `N - q.2 + 1` hard
  labels whose hard legs are `lowerLegs` (same parent `atZero (shiftSeries p a b none)`);
* AD3 (`lowerCyclicInvariance_of_lower`): **if** Theorem 1 holds (as an equation of the actual
  `diskAt`) at the two lower configurations `contracted p a b q` and `contractedLow p a b q`, then
  `LowerCyclicInvariance` holds — via 026 `SourceCutCyclic.treeSum_rotate`.  `LowerCyclicInvariance`
  is thereby *derived from a lower-order instance of the induction conclusion*, not proved as an
  identity;
* AD4 (`RowInputsLow`, `rowInputs_of_low`): 239's `RowInputs` without the
  `LowerCyclicInvariance` conjunct; `hinv_of_lower` supplies that conjunct from the lower-order
  induction hypothesis and the closure of the class under both contractions (the cut premises of
  the closure clauses come from the node-I fields of `RowInputsLow`, `cutPremises_of_hardMass`);
* AD5 (`theorem1_of_row_inputs_low_exists`): 239 `theorem1_of_row_inputs_exists` with
  `RowInputsLow` in place of `RowInputs` and one added closure clause (the class is also closed under
  `contractedLow`), proved by applying 239 to the class `confLower Conf G` (the class `Conf`
  intersected with the lower-order conclusion) and `Nat.strong_induction_on`.

Nothing about the disk source at the current multiplicity is assumed.  No paper statement is proved
here, and Theorem 1 of the paper remains open.
-/

set_option autoImplicit false

namespace YMEYM.InductionThreadedAssembly244

noncomputable section

open scoped Polynomial

/-! ### A. AD1 — label combinatorics: the lower word of a cyclic segment, rotated -/

section

/-- Rotating a `filterMap` image by the length of the image of a prefix is the image of the
rotation. -/
theorem rotate_filterMap {α β : Type*} (f : α → Option β) (l : List α) (k : ℕ)
    (hk : k ≤ l.length) :
    (l.filterMap f).rotate ((l.take k).filterMap f).length = (l.rotate k).filterMap f := by
  have e : l.filterMap f = (l.take k).filterMap f ++ (l.drop k).filterMap f := by
    rw [← List.filterMap_append, List.take_append_drop]
  rw [e, List.rotate_append_length_eq, List.rotate_eq_drop_append_take hk, List.filterMap_append]

/-- A duplicate-free list of naturals all of whose letters are `0` and which contains `0` is
`[0]`. -/
theorem eq_singleton_zero_of_nodup {L : List ℕ} (hnd : L.Nodup) (hall : ∀ x ∈ L, x = 0)
    (h0 : 0 ∈ L) : L = [0] := by
  rcases L with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at h0
  · rw [hall x List.mem_cons_self]
  · exfalso
    have hx := hall x List.mem_cons_self
    have hy := hall y (List.mem_cons_of_mem _ List.mem_cons_self)
    apply (List.nodup_cons.mp hnd).1
    rw [hx, ← hy]
    exact List.mem_cons_self

/-- On the letters of `T`, the 234 letter map `lowerFun T` produces only the marker `0`, and it
produces it at least once (at the minimum of `T`); if the output is duplicate-free it is `[0]`. -/
theorem filterMap_lowerFun_self {T : List ℕ} (hT : T ≠ [])
    (hnd : (T.filterMap (HardCutRowReduction234.lowerFun T)).Nodup) :
    T.filterMap (HardCutRowReduction234.lowerFun T) = [0] := by
  refine eq_singleton_zero_of_nodup hnd (fun x hx => ?_) ?_
  · obtain ⟨u, hu, hfu⟩ := List.mem_filterMap.mp hx
    rcases HardCutRowReduction234.lowerFun_eq_some.mp hfu with ⟨-, -, rfl⟩ | ⟨huT, -⟩
    · rfl
    · exact absurd hu huT
  · obtain ⟨m, hm, hmin⟩ := HardCutRowReduction234.exists_min_mem hT
    exact List.mem_filterMap.mpr
      ⟨m, hm, HardCutRowReduction234.lowerFun_eq_some.mpr (Or.inl ⟨hm, hmin, rfl⟩)⟩

/-- On letters outside `T`, the 234 letter map `lowerFun T` is the identity. -/
theorem filterMap_lowerFun_of_not_mem {T R : List ℕ} (h : ∀ u ∈ R, u ∉ T) :
    R.filterMap (HardCutRowReduction234.lowerFun T) = R := by
  induction R with
  | nil => rfl
  | cons a R ih =>
    have hfa : HardCutRowReduction234.lowerFun T a = some a :=
      HardCutRowReduction234.lowerFun_eq_some.mpr (Or.inr ⟨h a List.mem_cons_self, rfl⟩)
    rw [List.filterMap_cons_some hfa, ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

/-- **AD1, label form.**  For a cyclic segment `T₀ = cseg (stdWord n) c` of the standard hard word,
the 234 lower word (letters of `T₀` deleted, marker `0` at the position of `min T₀`) rotated by the
number of lower letters before position `c.1` is `0 :: R₀`, with `R₀` the complement of `T₀` in the
rotated word `(stdWord n).rotate c.1`.  No case split between wrapping and non-wrapping segments;
for `c.1 = 0` the rotation amount is `0` (234 `lowerWord_start_zero`). -/
theorem lowerWord_rotate (n : ℕ) (c : ℕ × ℕ) (hc0 : c.1 ≤ n - 2) (hc1 : 1 ≤ c.2)
    (hc2 : c.2 ≤ n - 2) :
    (HardCutRowReduction234.lowerWord n
        (SourceDenominator.cseg (DiskSource.stdWord n) c)).rotate
        (((DiskSource.stdWord n).take c.1).filterMap
          (HardCutRowReduction234.lowerFun
            (SourceDenominator.cseg (DiskSource.stdWord n) c))).length =
      0 :: ((DiskSource.stdWord n).rotate c.1).drop c.2 := by
  obtain ⟨hTne, -, -, -⟩ := HardCutRowReduction234.cseg_facts n c hc1 hc2
  have hWlen := HardCutRowReduction234.length_stdWord n
  have hrot := rotate_filterMap (HardCutRowReduction234.lowerFun
    (SourceDenominator.cseg (DiskSource.stdWord n) c)) (DiskSource.stdWord n) c.1
    (by rw [hWlen]; exact hc0)
  have hsplit : (DiskSource.stdWord n).rotate c.1 =
      SourceDenominator.cseg (DiskSource.stdWord n) c ++
        ((DiskSource.stdWord n).rotate c.1).drop c.2 :=
    (List.take_append_drop c.2 _).symm
  have hrnd : ((DiskSource.stdWord n).rotate c.1).Nodup :=
    List.nodup_rotate.mpr (HardCutRowReduction234.stdWord_nodup n)
  have hnd : (((DiskSource.stdWord n).rotate c.1).filterMap (HardCutRowReduction234.lowerFun
      (SourceDenominator.cseg (DiskSource.stdWord n) c))).Nodup := by
    rw [← hrot, ← HardCutRowReduction234.lowerWord_eq_filterMap]
    exact List.nodup_rotate.mpr (HardCutRowReduction234.lowerWord_nodup n _)
  have hdis : ∀ u ∈ ((DiskSource.stdWord n).rotate c.1).drop c.2,
      u ∉ SourceDenominator.cseg (DiskSource.stdWord n) c := fun u hu huT =>
    List.disjoint_take_drop hrnd (le_refl c.2) huT hu
  rw [hsplit, List.filterMap_append] at hnd
  rw [HardCutRowReduction234.lowerWord_eq_filterMap, hrot]
  conv_lhs => rw [hsplit]
  rw [List.filterMap_append, filterMap_lowerFun_self hTne (List.nodup_append.mp hnd).1,
    filterMap_lowerFun_of_not_mem hdis, List.singleton_append]

end

/-! ### B. AD1 — the leg lists -/

section

variable {K : Type*} [Field K] {ι : Type*}

/-- **AD1, 229 form.**  229's contracted list `(Σ T₀ k₀) :: R₀.map k₀` is a rotation (by an
explicit amount) of 234's lower legs `lowerLegs q Q n T₀`. -/
theorem lowerLegs_rotate (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (c : ℕ × ℕ) (hc0 : c.1 ≤ n - 2) (hc1 : 1 ≤ c.2) (hc2 : c.2 ≤ n - 2) :
    (HardCutRowReduction234.lowerLegs q Q n
        (SourceDenominator.cseg (DiskSource.stdWord n) c)).rotate
        (((DiskSource.stdWord n).take c.1).filterMap
          (HardCutRowReduction234.lowerFun
            (SourceDenominator.cseg (DiskSource.stdWord n) c))).length =
      ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
          (HardCutResidueFormula229.k0 q Q n)).sum ::
        (((DiskSource.stdWord n).rotate c.1).drop c.2).map (HardCutResidueFormula229.k0 q Q n) := by
  rw [HardCutRowReduction234.lowerLegs, ← List.map_rotate, lowerWord_rotate n c hc0 hc1 hc2]
  simp only [List.map_cons, ↓reduceIte, List.cons.injEq, true_and]
  refine List.map_congr_left fun u hu => ?_
  have := (HardCutRowReduction234.mem_stdWord_iff.mp
    (List.mem_rotate.mp (List.mem_of_mem_drop hu))).1
  have hu0 : u ≠ 0 := by omega
  simp only [hu0, ↓reduceIte]

/-- **AD1, 229 form, existential.** -/
theorem exists_lowerLegs_rotate (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (c : ℕ × ℕ) (hc0 : c.1 ≤ n - 2) (hc1 : 1 ≤ c.2) (hc2 : c.2 ≤ n - 2) :
    ∃ j : ℕ, ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
          (HardCutResidueFormula229.k0 q Q n)).sum ::
        (((DiskSource.stdWord n).rotate c.1).drop c.2).map (HardCutResidueFormula229.k0 q Q n) =
      (HardCutRowReduction234.lowerLegs q Q n
        (SourceDenominator.cseg (DiskSource.stdWord n) c)).rotate j :=
  ⟨_, (lowerLegs_rotate q Q n c hc0 hc1 hc2).symm⟩

variable {N : ℕ}

/-- **The 229 endpoint dictionary for 031's contracted list** (restated: in 229 it is the pair of
`have`s `hI`, `hR` inside `laurent_residue_hres_shape_of_identity`, not exported; the proof text is
the same, from the exported 229 lemmas `map_k0_hard`, `cseg_map`, `stdWord_map_kOf`,
`mem_stdWord`). -/
theorem contractedList_eq_k0 (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (q : ℕ × ℕ) :
    ((DiskShiftFamily.Iq p a b q).sum :: DiskShiftFamily.Rq p a b q).map
        ChiralSoftRegular.atZero =
      ((SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).map
          (HardCutResidueFormula229.k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) (N + 2))).sum ::
        (((DiskSource.stdWord (N + 2)).rotate q.1).drop q.2).map
          (HardCutResidueFormula229.k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) (N + 2)) := by
  have hI : (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).map
      (HardCutResidueFormula229.k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) (N + 2)) =
      (DiskShiftFamily.Iq p a b q).map ChiralSoftRegular.atZero := by
    rw [HardCutResidueFormula229.map_k0_hard _ _ _
        (fun i hi => HardCutResidueFormula229.mem_stdWord (SourceDenominator.mem_of_mem_cseg hi)),
      HardCutResidueFormula229.cseg_map, HardCutResidueFormula229.stdWord_map_kOf]
    rfl
  have hR : (((DiskSource.stdWord (N + 2)).rotate q.1).drop q.2).map
      (HardCutResidueFormula229.k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) (N + 2)) =
      (DiskShiftFamily.Rq p a b q).map ChiralSoftRegular.atZero := by
    rw [HardCutResidueFormula229.map_k0_hard _ _ _
      (fun i hi => HardCutResidueFormula229.mem_stdWord
        (List.mem_rotate.mp (List.mem_of_mem_drop hi))),
      List.map_drop, List.map_rotate, HardCutResidueFormula229.stdWord_map_kOf]
    rfl
  rw [List.map_cons, ← ChiralSoftRegular.zero_sum, hI, hR]

/-- **AD1, 031 form.**  031's contracted hard-leg list `((Iq).sum :: Rq).map atZero` is a rotation
of 234's lower legs at the 031 shift (`q_b = kOf (shiftSeries p a b)`, `Q_b = shiftSeries p a b none`,
`n = N + 2`). -/
theorem contractedList_rotate (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (q : ℕ × ℕ) (hq : q ∈ SourceDenominator.civs N) :
    ∃ j : ℕ, ((DiskShiftFamily.Iq p a b q).sum :: DiskShiftFamily.Rq p a b q).map
        ChiralSoftRegular.atZero =
      (HardCutRowReduction234.lowerLegs (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) (N + 2)
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)).rotate j := by
  obtain ⟨hq1, -, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
  obtain ⟨j, hj⟩ := exists_lowerLegs_rotate (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
    (SourceShiftSoft.shiftSeries p a b none) (N + 2) q (by omega) (by omega) (by omega)
  exact ⟨j, (contractedList_eq_k0 p a b q).trans hj⟩

end

/-! ### C. AD2 — the rotated contracted configuration -/

section

variable {K : Type*} [Field K] {ι : Type*}

/-- **The rotated contracted configuration** (AD2): 031 `DiskFirstDifference.contracted` with its
hard-leg list `((Iq).sum :: Rq).map atZero` replaced by 234's lower legs
`lowerLegs q_b Q_b (N + 2) T₀` (a rotation of it, `contractedList_rotate`); same parent entry
`atZero (shiftSeries p a b none)`. -/
def contractedLow {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (q : ℕ × ℕ) : Option (Fin (N - q.2 + 1)) → ι → K :=
  fun o => o.elim (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none))
    (fun i => (HardCutRowReduction234.lowerLegs
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2)
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)).getD i 0)

theorem contractedLow_none {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (b : K) (q : ℕ × ℕ) :
    contractedLow p a b q none =
      ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none) := rfl

/-- The number of lower legs of a cyclic segment of length `q.2`. -/
theorem lowerLegs_length (qv : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {N : ℕ}
    (q : ℕ × ℕ) (hq1 : 1 ≤ q.2) (hq2 : q.2 ≤ N) :
    (HardCutRowReduction234.lowerLegs qv Q (N + 2)
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)).length = N - q.2 + 1 := by
  obtain ⟨hne, hnd, hb, hlen⟩ := HardCutRowReduction234.cseg_facts (N + 2) q hq1 (by omega)
  rw [HardCutRowReduction234.lowerLegs, List.length_map,
    HardCutRowReduction234.lowerWord_length hne hnd hb, HardCutRowReduction234.lowerN, hlen]
  omega

/-- `lowerN (N + 2) T₀ = N - q.2 + 3` for a cyclic segment of length `q.2 ≤ N`. -/
theorem lowerN_cseg {N : ℕ} (q : ℕ × ℕ) (hq1 : 1 ≤ q.2) (hq2 : q.2 ≤ N) :
    HardCutRowReduction234.lowerN (N + 2)
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) = N - q.2 + 3 := by
  obtain ⟨-, -, -, hlen⟩ := HardCutRowReduction234.cseg_facts (N + 2) q hq1 (by omega)
  rw [HardCutRowReduction234.lowerN, hlen]
  omega

/-- **First dictionary of `contractedLow`**: its hard word is 234's lower-leg list. -/
theorem map_hardWord_contractedLow {N : ℕ} (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (q : ℕ × ℕ) (hq : q ∈ SourceDenominator.civs N) :
    (DiskShiftFamily.hardWord (N - q.2 + 1)).map (contractedLow p a b q) =
      HardCutRowReduction234.lowerLegs (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) (N + 2)
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) := by
  obtain ⟨-, -, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
  rw [DiskShiftFamily.hardWord, List.map_map]
  exact DiskFirstDifference.finRange_map_getD _ 0 _
    (lowerLegs_length _ _ q (by omega) (by omega))

/-- **Second dictionary of `contractedLow`**: its `029` momentum assignment is `kOfList` of the
lower legs. -/
theorem kOf_contractedLow {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (b : K) (q : ℕ × ℕ) (hq : q ∈ SourceDenominator.civs N) :
    DiskShiftFamily.kOf (contractedLow p a b q) =
      DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) (N + 2)
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)) := by
  rw [← map_hardWord_contractedLow p a b q hq, DiskShiftFamily.kOfList_map]

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `diskAt` is, by definition, `diskSourceOf` at `n = N' + 2` (the closing `rfl` of 031
`theorem1StatementOf_shape`). -/
theorem diskAt_eq_diskSourceOf (F : DiskShiftFamily.PeriodFamily) (G : Matrix ι ι K) {N' : ℕ}
    (p' : Option (Fin N') → ι → K) :
    DiskShiftFamily.diskAt F G p' =
      DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G) (DiskShiftFamily.P2of F K)
        (DiskShiftFamily.kOf p') (p' none) (N' + 2) := rfl

/-- The undeformed disk source of the rotated contracted configuration, in the shape of the left
side of 234 `LowerCyclicInvariance` (mirror of 031 `diskAt_contracted`). -/
theorem diskAt_contractedLow (F : DiskShiftFamily.PeriodFamily) (G : Matrix ι ι K) {N : ℕ}
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) (q : ℕ × ℕ)
    (hq : q ∈ SourceDenominator.civs N) :
    DiskShiftFamily.diskAt F G (contractedLow p a b q) =
      DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G) (DiskShiftFamily.P2of F K)
        (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2)
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)))
        (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none)) (N - q.2 + 3) := by
  rw [DiskShiftFamily.diskAt, kOf_contractedLow p a b q hq, contractedLow_none]

/-! ### D. AD3 — `LowerCyclicInvariance` from the lower-order conclusion -/

/-- **AD3.**  *Conditional on two lower-order instances of the Theorem 1 conclusion* — at the
contracted configuration `contracted p a b q` and at its rotation `contractedLow p a b q`, both with
`N - q.2 + 1` hard labels — the 234 `LowerCyclicInvariance` holds at the 031 shift
(`q_b = kOf (shiftSeries p a b)`, `Q_b = shiftSeries p a b none`, `n = N + 2`).  Route: both sides of
`LowerCyclicInvariance` are `diskAt` of the two configurations (AD2, 031 `diskAt_contracted`,
`contractedList_eq_k0`); `h1`, `h2` turn them into `ChiralAction.treeSum` of two hard-leg lists that
are rotations of each other (`contractedList_rotate`); 026 `SourceCutCyclic.treeSum_rotate`.
`LowerCyclicInvariance` is derived here, not proved as an identity; nothing about the disk source
at multiplicity `N` is used.  Theorem 1 of the paper remains open. -/
theorem lowerCyclicInvariance_of_lower (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (q : ℕ × ℕ) (hq : q ∈ SourceDenominator.civs N)
    (h1 : DiskShiftFamily.diskAt DiskActualPeriodFamily.family G
        (DiskFirstDifference.contracted p a b q) =
      ChiralAction.treeSum (Matrix.toBilin' G) (DiskFirstDifference.contracted p a b q none)
        ((DiskShiftFamily.hardWord (N - q.2 + 1)).map (DiskFirstDifference.contracted p a b q)))
    (h2 : DiskShiftFamily.diskAt DiskActualPeriodFamily.family G (contractedLow p a b q) =
      ChiralAction.treeSum (Matrix.toBilin' G) (contractedLow p a b q none)
        ((DiskShiftFamily.hardWord (N - q.2 + 1)).map (contractedLow p a b q))) :
    HardCutRowReduction234.LowerCyclicInvariance G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2) q := by
  obtain ⟨-, -, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
  obtain ⟨j, hj⟩ := contractedList_rotate p a b q hq
  unfold HardCutRowReduction234.LowerCyclicInvariance
  rw [lowerN_cseg (N := N) q (by omega) (by omega),
    ← diskAt_contractedLow DiskActualPeriodFamily.family G p a b q hq,
    ← contractedList_eq_k0 p a b q, show N + 2 - q.2 + 1 = N - q.2 + 3 by omega,
    ← DiskFirstDifference.diskAt_contracted DiskActualPeriodFamily.family G p a b q, h1, h2,
    map_hardWord_contractedLow p a b q hq, DiskFirstDifference.map_hardWord_contracted, hj,
    SourceCutCyclic.treeSum_rotate, contractedLow_none, DiskFirstDifference.contracted_none]

end

/-! ### E. Cut premises from an on-shell cyclic channel (for the weaker closure clause) -/

section

/-- Membership in a cyclic segment of the standard hard word `[1, …, N]`, as linear arithmetic
(from 232 `cseg_std_linear`, `cseg_std_wrap`). -/
theorem mem_cseg_std {N : ℕ} (c : ℕ × ℕ) (hc0 : c.1 < N) (hc2 : c.2 ≤ N) (i : ℕ) :
    i ∈ SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c ↔
      (1 + c.1 ≤ i ∧ i < 1 + c.1 + c.2 ∧ i ≤ N) ∨ (1 ≤ i ∧ i + N < 1 + c.1 + c.2) := by
  obtain ⟨j, m⟩ := c
  dsimp only at hc0 hc2 ⊢
  by_cases hjm : j + m ≤ N
  · rw [HardRowIdentities232.cseg_std_linear (N + 2) j m (by omega), List.mem_range'_1]
    omega
  · rw [HardRowIdentities232.cseg_std_wrap (N + 2) j m (by omega) (by omega) (by omega),
      List.mem_append, List.mem_range'_1, List.mem_range'_1]
    omega

/-- **Distinct cyclic intervals of `civs N` have distinct label sets** (a local proof for the
standard word; 028 `SourceContactDictionary.chanSet_injOn` states the general version but is not
part of the 4.35 build). -/
theorem cseg_std_toFinset_inj {N : ℕ} {q q' : ℕ × ℕ} (hq : q ∈ SourceDenominator.civs N)
    (hq' : q' ∈ SourceDenominator.civs N)
    (h : (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q').toFinset =
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset) : q' = q := by
  obtain ⟨h1, -, h3, h4⟩ := SourceDenominator.mem_civs.mp hq
  obtain ⟨h1', -, h3', h4'⟩ := SourceDenominator.mem_civs.mp hq'
  have hlen : q'.2 = q.2 := by
    have hc := congrArg Finset.card h
    rwa [List.toFinset_card_of_nodup (ShiftRootClassification230.cseg_std_nodup N q'),
      List.toFinset_card_of_nodup (ShiftRootClassification230.cseg_std_nodup N q),
      ShiftRootClassification230.cseg_std_length N q' (by omega),
      ShiftRootClassification230.cseg_std_length N q (by omega)] at hc
  have hmem : ∀ i : ℕ,
      ((1 + q'.1 ≤ i ∧ i < 1 + q'.1 + q'.2 ∧ i ≤ N) ∨ (1 ≤ i ∧ i + N < 1 + q'.1 + q'.2)) ↔
        ((1 + q.1 ≤ i ∧ i < 1 + q.1 + q.2 ∧ i ≤ N) ∨ (1 ≤ i ∧ i + N < 1 + q.1 + q.2)) :=
    fun i => by
      have hi := Finset.ext_iff.mp h i
      simp only [List.mem_toFinset] at hi
      rwa [mem_cseg_std q' h1' (by omega), mem_cseg_std q h1 (by omega)] at hi
  have e1 := hmem (q.1 + 1)
  have e2 := hmem (q'.1 + 1)
  have e3 := hmem q.1
  have e4 := hmem q'.1
  exact Prod.ext (by omega) hlen

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **From an on-shell cyclic channel to 239's cut premises.**  At a physical channel root
`b ∈ s.chan` of a 031 witness, the node-I inputs `hsep`, `hsimp` (fields of 239 `RowInputs` and of
`RowInputsLow`, with `Dp`, `hDp`, `hD0`) turn `hardMass … = 0` of a cyclic channel `q` into the
premises of 239's contraction-closure clause: a simple cut `seriesMetric … = X * U`, `U(0) ≠ 0`
(230 `SimpleChannelRoots`), and `Good` of every other cyclic channel (230 `RootSeparated`: at most
one on-shell hard channel; `cseg_std_toFinset_inj`).  No `Prop` about the disk source is used. -/
theorem cutPremises_of_hardMass (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (Dp : K[X])
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0)
    (hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
        ShiftRootClassification230.hardMass G p s.a b T ≠ 0) →
      ShiftRootClassification230.RootSeparated G p s.a b)
    (hsimp : ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
      ShiftRootClassification230.SimpleChannelRoots G p s.a b)
    (b : K) (hb : b ∈ s.chan) (q : ℕ × ℕ) (hq : q ∈ SourceDenominator.civs N)
    (hm : ShiftRootClassification230.hardMass G p s.a b
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0) :
    ∃ U : PowerSeries K, PowerSeries.constantCoeff U ≠ 0 ∧
      ChiralSoftRegular.seriesMetric G
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U ∧
      ∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q') := by
  have hsepb : ShiftRootClassification230.RootSeparated G p s.a b :=
    ConditionalAssembly231.rootSeparated_of_chan G p s.a Dp s.cpoly s.c s.chan hN hNe hG hnull
      s.hshift hDp hD0 s.hcp s.hc0 s.hsplit hsep b hb
      (ConditionalAssembly231.notsoft_of_witness G p s b hb)
  have hbr : b ∈ Dp.roots := ConditionalAssembly231.mem_roots_of_mem_chan G p s.a Dp s.cpoly
    s.c s.chan (by omega) hDp hD0 s.hcp s.hc0 s.hsplit b hb
  have hcyc : ShiftRootClassification230.CyclicClass N
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset := ⟨q, hq, rfl⟩
  obtain ⟨U, hU, hcut⟩ := (hsimp b hbr hsepb).1 _
    (ShiftRootClassification230.cyclicClass_props hcyc).1 hm
  refine ⟨U, hU, ?_, ?_⟩
  · rw [ConditionalAssembly231.cseg_wS_eq_map,
      ← List.sum_toFinset _ (ShiftRootClassification230.cseg_std_nodup N q)]
    exact hcut
  · intro q' hq' hne
    have hcyc' : ShiftRootClassification230.CyclicClass N
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q').toFinset := ⟨q', hq', rfl⟩
    unfold CayleyPoleFactorization.Good
    rw [ConditionalAssembly231.cseg_wS_eq_map, ChiralSoftRegular.zero_sum,
      ShiftRootClassification230.hard_block_mass G p s.a b
        (ShiftRootClassification230.cseg_std_nodup N q')]
    intro hm'
    exact hne (cseg_std_toFinset_inj hq hq' (hsepb.1 _ _
      (ShiftRootClassification230.hardRange_of_class
        (ShiftRootClassification230.cyclicClass_props hcyc).1)
      (ShiftRootClassification230.hardRange_of_class
        (ShiftRootClassification230.cyclicClass_props hcyc').1) hm hm'))

end

/-! ### F. AD4 — the row-level open inputs without `LowerCyclicInvariance` -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AD4: the row-level open inputs at one 031 witness, without `LowerCyclicInvariance`.**
239 `RowLevelAssembly239.RowInputs` verbatim (fields, binders and field docstrings), except that the
node-H field `hcyc` drops its last conjunct `(q.1 ≠ 0 → LowerCyclicInvariance …)`.  Every field is an
unproved open obligation (or the carrier `Dp`, `hDp`).  Nothing here inhabits this structure. -/
structure RowInputsLow (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) where
  /-- The polynomial representative of the 143 presentation denominator (231 verbatim). -/
  Dp : K[X]
  /-- `Dp` represents the 143 presentation denominator of the shift `s.a` (231 verbatim). -/
  hDp : algebraMap K[X] (RatFunc K) Dp =
    DiskPresentationDenominator143.shiftPresentationDen G p s.a
  /-- Node I (open): `Dp ≠ 0` (231 verbatim). -/
  hD0 : Dp ≠ 0
  /-- Node I (open): `Dp` splits (231 verbatim). -/
  hDs : Dp.Splits
  /-- Node I (open): off-soft root separation (230 `hsep`; 231 verbatim). -/
  hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
      ShiftRootClassification230.hardMass G p s.a b T ≠ 0) →
    ShiftRootClassification230.RootSeparated G p s.a b
  /-- Node I (open): simple channel roots at separated roots (230 `hsimp`; 231 verbatim). -/
  hsimp : ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
    ShiftRootClassification230.SimpleChannelRoots G p s.a b
  /-- Node E (open): leading regularity of the shifted disk words (034; 231 verbatim). -/
  hlead : DiskShiftDegree.DiskLeadingRegular G p s.a
  /-- Node F (open): endpoint channel genericity at the first pion point (227 `hother`; 231
  verbatim). -/
  hother : ∀ r ∈ DiskKernelRows.columns (N + 2), ∀ T : List ℕ,
    T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
    T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
    DiskPeriodBG.sA (PhysicalMassDictionary160.pairTable (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (DiskShiftFamily.legS
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹))
        (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0
  /-- Node F (open): Adler zeros at the other pion labels (227 `hrest`; 231 verbatim). -/
  hrest : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → ∃ A : PowerSeries K,
    SourceShiftSoft.εr (s.a (some i))⁻¹
        (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
      ChiralSoftRegular.inclusion (PowerSeries.X * A)
  /-- Node G/I (open): even mixed genericity at the singlet point (235 `SingletMixedGeneric`;
  replaces 231 `hsing` through 235 `hsing_of_witness`). -/
  hsingGen : SingletCubicZero235.SingletMixedGeneric G p s.a
  /-- Node D2 (open): the four 234 row-level identities at every on-shell spurious hard channel
  of a separated root (quantified as 231 `hD2`; replaces it through 234
  `nonCyclicCutVanishing_of_rows`, 229 `source_regular_of_cut_vanishing`, 209). -/
  hrows : ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
    ∀ T : Finset ℕ, ShiftRootClassification230.SpuriousClass N T →
    ShiftRootClassification230.hardMass G p s.a b T = 0 →
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = T ∧ ∃ bT : K,
      ∀ c ∈ HardCutRowReduction234.cwords (N + 2) L,
        HardCutRowReduction234.OffDomainRowZero G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L c ∧
          HardCutRowReduction234.TDomainFactorisation G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L bT c ∧
          HardCutRowReduction234.HardLeadingRowZero G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L c ∧
          HardCutRowReduction234.HardCutRowZero G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L bT c
  /-- Node H (open): the 234 cyclic row-level identities and the lower ordinary zero at every
  on-shell cyclic channel (239 `hcyc` verbatim **without** its last conjunct
  `q.1 ≠ 0 → LowerCyclicInvariance …`, which 244 derives from the induction hypothesis). -/
  hcyc : ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
    ShiftRootClassification230.hardMass G p s.a b
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
    ∃ bT : K,
      (∀ c ∈ HardCutRowReduction234.cwords (N + 2)
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q),
        HardCutRowReduction234.OffDomainRowZero G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) c ∧
          HardCutRowReduction234.TDomainFactorisation G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bT c ∧
          HardCutRowReduction234.CyclicLeadingRow G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) c ∧
          HardCutRowReduction234.CyclicCutRow G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bT c) ∧
      HardCutRowReduction234.LowerOrdinaryZero G
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)

/-- **AD4.**  *Conditional*: `RowInputsLow` together with the lower cyclic invariance at every
on-shell cyclic channel with `q.1 ≠ 0` gives 239's `RowInputs` (field copy; `hinv` restores the
removed conjunct of `hcyc`).  Theorem 1 of the paper remains open. -/
def rowInputs_of_low (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (r : RowInputsLow G p s hN)
    (hinv : ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p s.a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
      q.1 ≠ 0 → HardCutRowReduction234.LowerCyclicInvariance G
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) q) :
    RowLevelAssembly239.RowInputs G p s hN where
  Dp := r.Dp
  hDp := r.hDp
  hD0 := r.hD0
  hDs := r.hDs
  hsep := r.hsep
  hsimp := r.hsimp
  hlead := r.hlead
  hother := r.hother
  hrest := r.hrest
  hsingGen := r.hsingGen
  hrows := r.hrows
  hcyc := fun b hb q hq hm => by
    obtain ⟨bT, h, hord⟩ := r.hcyc b hb q hq hm
    exact ⟨bT, h, hord, hinv b hb q hq hm⟩

/-- 239's `RowInputs` gives `RowInputsLow` (drop the conjunct): `RowInputsLow` is never stronger
than `RowInputs`. -/
def rowInputsLow_of_rowInputs (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N)
    (R : RowLevelAssembly239.RowInputs G p s hN) : RowInputsLow G p s hN where
  Dp := R.Dp
  hDp := R.hDp
  hD0 := R.hD0
  hDs := R.hDs
  hsep := R.hsep
  hsimp := R.hsimp
  hlead := R.hlead
  hother := R.hother
  hrest := R.hrest
  hsingGen := R.hsingGen
  hrows := R.hrows
  hcyc := fun b hb q hq hm => by
    obtain ⟨bT, h, hord, -⟩ := R.hcyc b hb q hq hm
    exact ⟨bT, h, hord⟩

/-- **The removed conjunct from the lower-order induction hypothesis (AD3 + AD5 core).**  At a
031 witness `s` carrying `RowInputsLow` (only its node-I fields `Dp hDp hD0 hsep hsimp` are used,
through `cutPremises_of_hardMass`), if `Conf` is closed under both contractions at the channel
roots of `s` — 239's clause for `contracted` (`hcl`) and the added clause for `contractedLow`
(`hclLow`), both under 239's cut premises — and the Theorem 1 conclusion holds on `Conf` at every
even multiplicity `4 ≤ N' < N` (`hih`), then the `hinv` of `rowInputs_of_low` holds.
`LowerCyclicInvariance` is derived here from the induction hypothesis, not proved as an identity;
nothing about the disk source at multiplicity `N` is used.  Theorem 1 of the paper remains open. -/
theorem hinv_of_lower (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop) (G : Matrix ι ι K)
    {N : ℕ} (p : Option (Fin N) → ι → K) (s : DiskFirstDifference.ShiftWitness G p)
    (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (r : RowInputsLow G p s hN)
    (hih : ∀ (N' : ℕ) (p' : Option (Fin N') → ι → K), N' < N → 4 ≤ N' → N' % 2 = 0 →
      Conf N' p' →
        DiskShiftFamily.diskAt DiskActualPeriodFamily.family G p' =
          ChiralAction.treeSum (Matrix.toBilin' G) (p' none)
            ((DiskShiftFamily.hardWord N').map p'))
    (hcl : ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
      PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
      Conf (N - q.2 + 1) (DiskFirstDifference.contracted p s.a b q))
    (hclLow : ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, q.1 ≠ 0 → ∀ U : PowerSeries K,
      PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
      Conf (N - q.2 + 1) (contractedLow p s.a b q)) :
    ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p s.a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
      q.1 ≠ 0 → HardCutRowReduction234.LowerCyclicInvariance G
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) q := by
  intro b hb q hq hm h0
  have hN2 : N % 2 = 0 := Nat.even_iff.mp hNe
  obtain ⟨-, hq2, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
  obtain ⟨U, hU, hcut, hgd⟩ := cutPremises_of_hardMass G p s hN hNe hG hnull r.Dp r.hDp r.hD0
    r.hsep r.hsimp b hb q hq hm
  exact lowerCyclicInvariance_of_lower G p s.a b q hq
    (hih _ _ (by omega) (by omega) (by omega) (hcl b hb q hq U hU hcut hgd))
    (hih _ _ (by omega) (by omega) (by omega) (hclLow b hb q hq h0 U hU hcut hgd))

/-! ### G. AD5 — the class trick and the induction-threaded conditional Theorem 1 -/

/-- **The class trick (packet `Conf'`).**  The class `Conf` intersected with the lower-order
Theorem 1 conclusion: `confLower Conf G N p` holds iff `Conf N p` and the actual disk source equals
the local chiral source at every configuration of `Conf` of every smaller even multiplicity
`4 ≤ N' < N`.  Used only to thread the strong induction hypothesis through 239
`theorem1_of_row_inputs_exists` without re-plumbing 031/226/231. -/
def confLower (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop) (G : Matrix ι ι K) :
    (N : ℕ) → (Option (Fin N) → ι → K) → Prop :=
  fun N p => Conf N p ∧ ∀ (N' : ℕ) (p' : Option (Fin N') → ι → K), N' < N → 4 ≤ N' →
    N' % 2 = 0 → Conf N' p' →
      DiskShiftFamily.diskAt DiskActualPeriodFamily.family G p' =
        ChiralAction.treeSum (Matrix.toBilin' G) (p' none)
          ((DiskShiftFamily.hardWord N').map p')

variable [DecidableEq K]

/-- **AD5 (recommended form).**  239 `theorem1_of_row_inputs_exists` with `RowInputs` replaced by
`RowInputsLow` in `hgood` (the `LowerCyclicInvariance` conjunct of node H removed) and one added
closure clause: at the channel roots of the chosen witness, under 239's cut premises and for
`q.1 ≠ 0`, the class is also closed under the rotated contraction `contractedLow`.  239's own
closure clause is kept verbatim; `Conf`, `G`, `hG`, `hconf` are exactly 239's.
Proof: strong induction on `N`; 239 is applied to the class `confLower Conf G`; the removed
`LowerCyclicInvariance` is supplied by AD3 from the induction hypothesis at `N - q.2 + 1 < N`
(through the two closures, whose cut premises come from `cutPremises_of_hardMass`).
*Conditional*; **this does not close Theorem 1 of the paper, which remains open.** -/
theorem theorem1_of_row_inputs_low_exists (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputsLow G p s (by omega)) ∧
      (∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
        PowerSeries.constantCoeff U ≠ 0 →
        ChiralSoftRegular.seriesMetric G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
        (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
          CayleyPoleFactorization.Good G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
        Conf (N - q.2 + 1) (DiskFirstDifference.contracted p s.a b q)) ∧
      (∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, q.1 ≠ 0 → ∀ U : PowerSeries K,
        PowerSeries.constantCoeff U ≠ 0 →
        ChiralSoftRegular.seriesMetric G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
        (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
          CayleyPoleFactorization.Good G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
        Conf (N - q.2 + 1) (contractedLow p s.a b q))) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskShiftFamily.diskAt DiskActualPeriodFamily.family G p =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((DiskShiftFamily.hardWord N).map p) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p hN hNe hc
    refine RowLevelAssembly239.theorem1_of_row_inputs_exists (confLower Conf G) G hG
      (fun M pM h => hconf M pM h.1) ?_ N p hN hNe
      ⟨hc, fun N' p' hlt h4 he hc' => ih N' hlt p' h4 he hc'⟩
    intro M pM h6 hMe hcM
    obtain ⟨hcM, hih⟩ := hcM
    obtain ⟨s, ⟨r⟩, hcl, hclLow⟩ := hgood M pM h6 hMe hcM
    refine ⟨s, ⟨rowInputs_of_low G pM s _ r
      (hinv_of_lower Conf G pM s _ hMe hG (hconf M pM hcM).1 r hih hcl hclLow)⟩, ?_⟩
    intro b hb q hq U hU hcut hgd
    obtain ⟨-, -, hq3, -⟩ := SourceDenominator.mem_civs.mp hq
    exact ⟨hcl b hb q hq U hU hcut hgd,
      fun N' p' hlt h4 he hc' => hih N' p' (by omega) h4 he hc'⟩

/-- **AD6: AD5 in the `029` shape of `DiskSource.Theorem1StatementOf`** (as 239
`theorem1StatementOf_row_inputs_exists`; rewritten as in 031 `theorem1StatementOf_shape`).
*Conditional*; Theorem 1 of the paper remains open. -/
theorem theorem1StatementOf_row_inputs_low_exists
    (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop) (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputsLow G p s (by omega)) ∧
      (∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
        PowerSeries.constantCoeff U ≠ 0 →
        ChiralSoftRegular.seriesMetric G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
        (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
          CayleyPoleFactorization.Good G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
        Conf (N - q.2 + 1) (DiskFirstDifference.contracted p s.a b q)) ∧
      (∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, q.1 ≠ 0 → ∀ U : PowerSeries K,
        PowerSeries.constantCoeff U ≠ 0 →
        ChiralSoftRegular.seriesMetric G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
        (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
          CayleyPoleFactorization.Good G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
        Conf (N - q.2 + 1) (contractedLow p s.a b q))) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskSource.diskSource (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2)
          (DiskShiftFamily.P2of DiskActualPeriodFamily.family K (N + 2)
            (DiskSource.mandelstam (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none)
              (N + 2))) =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((List.range N).map fun i => DiskShiftFamily.kOf p (i + 1)) := by
  intro N p hN hNe hc
  have h := theorem1_of_row_inputs_low_exists Conf G hG hconf hgood N p hN hNe hc
  rw [DiskShiftFamily.range_map_kOf, ← h]
  rfl

end

end

end YMEYM.InductionThreadedAssembly244
