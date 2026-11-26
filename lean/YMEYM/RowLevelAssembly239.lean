import YMEYM.ConditionalAssembly231
import YMEYM.HardCutRowReduction234
import YMEYM.SingletCubicZero235

/-!
# 239 — row-level conditional assembly of Theorem 1 (successor of 231 with 234 and 235 wired in)

**This is a conditional assembly. It does not close Theorem 1 of the paper, which remains open.**

231 `ConditionalAssembly231.OpenInputs` packages the open inputs of the conditional Theorem 1
assembly at one 031 shift witness.  Three of its fields have since been reduced further:

* node G, `hsing`: 235 `SingletCubicZero235.hsing_of_witness` derives it from the kinematic
  condition `SingletMixedGeneric G p s.a` (plus `Dp ≠ 0` and the witness);
* node D2, `hD2` (the 230 regularity statement at spurious hard roots): 234
  `nonCyclicCutVanishing_of_rows` reduces 229 `NonCyclicCutVanishing` to four named row-level
  `Prop`s, and 229 `source_regular_of_cut_vanishing` + 209 `actual_shift_source_dictionary`
  turn `NonCyclicCutVanishing` into the regularity statement; the extra hypotheses of 229 at the
  root (hard/mixed endpoint genericity, the simple cut) are derived from the 231 fields `hsimp`
  and the `RootSeparated` premise of `hD2` (230 `hardGenericExcept_of_separated`,
  `SimpleChannelRoots`), so no kinematic hypothesis is added;
* node H, `hid` (229 `CyclicCutResidueIdentity`): 234 `cyclicCutResidueIdentity_of_rows`
  (and `..._start_zero` when the cyclic interval starts at `0`) reduces it to four row-level
  `Prop`s, `LowerOrdinaryZero` and (only for `q.1 ≠ 0`) `LowerCyclicInvariance`.

`RowInputs` is the successor record: the 231 fields `Dp hDp hD0 hDs hsep hsimp hlead hother hrest`
verbatim, `hsingGen : SingletMixedGeneric G p s.a` in place of `hsing`, and the row-level fields
`hrows` (D2) and `hcyc` (H), quantified exactly as 231's `hD2` and `hid`.  `openInputs_of_rowInputs`
proves `RowInputs → OpenInputs`, and the Theorem 1 forms of 231 are restated with `RowInputs`.

No new `Prop` is introduced; every field of `RowInputs` is an unproved open obligation (or the
polynomial carrier `Dp`, `hDp`).  Nothing here inhabits `RowInputs`.  No paper statement is
proved here, and Theorem 1 of the paper remains open.
-/

set_option autoImplicit false

namespace YMEYM.RowLevelAssembly239

noncomputable section

open scoped Polynomial

/-! ### A. The D2 and H bridges at one root (conditional on the named row-level `Prop`s) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **D2 bridge at one spurious root.**  *Conditional* on the four 234 row-level `Prop`s for one
list form `L` of the spurious channel `T` (`L.Nodup`, `L.toFinset = T`: the Finset/List
dictionary of 230 `cyclic_root_simple`) and one diagonal constant `bT`: at a separated root `b`
with simple channel roots, where the spurious hard channel `T` is on shell, the expanded actual
shifted disk source is regular.  Route: 234 `nonCyclicCutVanishing_of_rows` → 229
`source_regular_of_cut_vanishing` (endpoint genericity from 230 `hardGenericExcept_of_separated`,
the simple cut from `SimpleChannelRoots`) → 209 `actual_shift_source_dictionary`.
Not a proof of node D2.  Theorem 1 of the paper remains open. -/
theorem hD2_at_of_rows (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hNe : Even N)
    (hsepb : ShiftRootClassification230.RootSeparated G p a b)
    (hsimpb : ShiftRootClassification230.SimpleChannelRoots G p a b)
    (T : Finset ℕ) (hT : ShiftRootClassification230.SpuriousClass N T)
    (hm : ShiftRootClassification230.hardMass G p a b T = 0)
    (L : List ℕ) (hLnd : L.Nodup) (hLT : L.toFinset = T) (bT : K)
    (hrows : ∀ c ∈ HardCutRowReduction234.cwords (N + 2) L,
      HardCutRowReduction234.OffDomainRowZero G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L c ∧
        HardCutRowReduction234.TDomainFactorisation G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L bT c ∧
        HardCutRowReduction234.HardLeadingRowZero G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L c ∧
        HardCutRowReduction234.HardCutRowZero G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L bT c) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        ChiralSoftRegular.inclusion A := by
  obtain ⟨hsub, hodd, h3, hle⟩ := hT.1
  have hLlen : L.length = T.card := by
    rw [← hLT, List.toFinset_card_of_nodup hLnd]
  have hLne : L ≠ [] := by
    intro h
    rw [h, List.length_nil] at hLlen
    omega
  have hvan := HardCutRowReduction234.nonCyclicCutVanishing_of_rows G
    (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
    (SourceShiftSoft.shiftSeries p a b none) (N + 2) L bT (by omega) hLne hrows
  obtain ⟨U, hU, hcut⟩ := hsimpb.1 T hT.1 hm
  obtain ⟨hhard, hmixed⟩ := ShiftRootClassification230.hardGenericExcept_of_separated G p a b
    hsepb T (ShiftRootClassification230.hardRange_of_class hT.1) hm
  obtain ⟨A, hA⟩ := HardCutResidueFormula229.source_regular_of_cut_vanishing G
    (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
    (SourceShiftSoft.shiftSeries p a b none) (N + 2) (hNe.add even_two) (by omega) L hLnd
    (fun i hi => by
      have hiT : i ∈ T := by
        rw [← hLT]
        exact List.mem_toFinset.mpr hi
      exact Finset.mem_Icc.mp (hsub hiT))
    (by rw [hLlen]; exact hodd) (by omega) (by rw [hLT]; exact hhard) hmixed U hU
    (by rw [← List.sum_toFinset _ hLnd, hLT]; exact hcut) hvan
  exact ⟨A, by rw [ActualShiftHalfParent209.actual_shift_source_dictionary]; exact hA⟩

/-- **H bridge at one cyclic interval.**  *Conditional* on the four 234 cyclic row-level `Prop`s
on `T₀ = cseg (stdWord (N + 2)) q` with one diagonal constant `bT`, on `LowerOrdinaryZero`, and
on `LowerCyclicInvariance` **only when `q.1 ≠ 0`** (for `q.1 = 0` it is 234
`lowerCyclicInvariance_of_start_zero`): the 229 sewing identity `CyclicCutResidueIdentity` holds
on the 031 shift path at `b`.  Not a proof of node H.  Theorem 1 of the paper remains open. -/
theorem hid_at_of_rows (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (q : ℕ × ℕ) (hq : q ∈ SourceDenominator.civs N) (bT : K)
    (hrows : ∀ c ∈ HardCutRowReduction234.cwords (N + 2)
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q),
      HardCutRowReduction234.OffDomainRowZero G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2)
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) c ∧
        HardCutRowReduction234.TDomainFactorisation G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2)
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bT c ∧
        HardCutRowReduction234.CyclicLeadingRow G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2)
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) c ∧
        HardCutRowReduction234.CyclicCutRow G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2)
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bT c)
    (hord : HardCutRowReduction234.LowerOrdinaryZero G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2)
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q))
    (hinv : q.1 ≠ 0 → HardCutRowReduction234.LowerCyclicInvariance G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2) q) :
    HardCutResidueFormula229.CyclicCutResidueIdentity G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2) q := by
  obtain ⟨-, -, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
  by_cases h0 : q.1 = 0
  · exact HardCutRowReduction234.cyclicCutResidueIdentity_of_rows_start_zero G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2) q bT
      (by omega) h0 (by omega) (by omega) (fun c hc => (hrows c hc).1)
      (fun c hc => (hrows c hc).2.1) (fun c hc => (hrows c hc).2.2.1)
      (fun c hc => (hrows c hc).2.2.2) hord
  · exact HardCutRowReduction234.cyclicCutResidueIdentity_of_rows G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2) q bT
      (by omega) (by omega) (by omega) (fun c hc => (hrows c hc).1)
      (fun c hc => (hrows c hc).2.1) (fun c hc => (hrows c hc).2.2.1)
      (fun c hc => (hrows c hc).2.2.2) hord (hinv h0)

omit [Field K] [CharZero K] in
/-- **The `T.toList` wording is an instance of the `hrows` field body.**  If the four 234 row
`Prop`s hold for the list `T.toList` (230's canonical list form of a Finset channel), then the
existential body of `RowInputs.hrows` holds; so that field is never stronger than the packet's
`T.toList` wording. -/
theorem rowsD2_of_toList (P : List ℕ → K → Prop) (T : Finset ℕ) (bT : K)
    (h : P T.toList bT) :
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = T ∧ ∃ bU : K, P L bU :=
  ⟨T.toList, Finset.nodup_toList T, Finset.toList_toFinset T, bT, h⟩

end

/-! ### B. Y1 — the row-level open inputs at one 031 witness -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The row-level open inputs at one 031 witness (Y1).**  Successor of 231 `OpenInputs`.  The
fields `Dp hDp hD0 hDs hsep hsimp hlead hother hrest` are verbatim 231 fields; `hsingGen` (node
G/I, 235 `SingletMixedGeneric`) replaces 231 `hsing`; `hrows` (node D2) replaces 231 `hD2` and is
quantified exactly as `hD2`, with conclusion the four 234 row `Prop`s at the shift
`q_b = kOf (shiftSeries p s.a b)`, `Q_b = shiftSeries p s.a b none`, `n = N + 2` for some list
form `L` of `T` and some diagonal constant; `hcyc` (node H) replaces 231 `hid` and is quantified
exactly as `hid`, with conclusion the 234 cyclic row `Prop`s on `T₀ = cseg (stdWord (N + 2)) q`,
`LowerOrdinaryZero`, and `LowerCyclicInvariance` only for `q.1 ≠ 0`.  Every field is an unproved
open obligation (or the carrier `Dp`, `hDp`).  Nothing here inhabits this structure. -/
structure RowInputs (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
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
  /-- Node H (open): the 234 cyclic row-level identities, the lower ordinary zero and (only for
  `q.1 ≠ 0`) the lower cyclic invariance at every on-shell cyclic channel (quantified as 231
  `hid`; replaces it through 234 `cyclicCutResidueIdentity_of_rows`/`..._start_zero`). -/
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
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) ∧
      (q.1 ≠ 0 → HardCutRowReduction234.LowerCyclicInvariance G
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) q)

/-! ### C. Y2 — `RowInputs → OpenInputs` -/

/-- **Y2.**  *Conditional*: the row-level open inputs at `s` (with `N` even, symmetry and
nullness) give 231's `OpenInputs` at `s`.  `hD2` comes from `hrows` and `hsimp` (D2 bridge
`hD2_at_of_rows`), `hsing` from `hsingGen`, `hD0`, `hDp` and the witness (235
`hsing_of_witness`), `hid` from `hcyc` (H bridge `hid_at_of_rows`); the other fields are copied.
Theorem 1 of the paper remains open. -/
def openInputs_of_rowInputs (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (R : RowInputs G p s hN) :
    ConditionalAssembly231.OpenInputs G p s hN where
  Dp := R.Dp
  hDp := R.hDp
  hD0 := R.hD0
  hDs := R.hDs
  hsep := R.hsep
  hsimp := R.hsimp
  hD2 := fun b hb hsepb T hT hm => by
    obtain ⟨L, hLnd, hLT, bT, h⟩ := R.hrows b hb hsepb T hT hm
    exact hD2_at_of_rows G p s.a b hNe hsepb (R.hsimp b hb hsepb) T hT hm L hLnd hLT bT h
  hlead := R.hlead
  hother := R.hother
  hrest := R.hrest
  hsing := SingletCubicZero235.hsing_of_witness G p s R.Dp hN hNe hG hnull R.hDp R.hD0 R.hsingGen
  hid := fun b hb q hq hm => by
    obtain ⟨bT, h, hord, hinv⟩ := R.hcyc b hb q hq hm
    exact hid_at_of_rows G p s.a b q hq bT h hord hinv

variable [DecidableEq K]

/-- *Conditional*: the row-level open inputs at `s` give the literal 031 record at `s` (Y2
composed with 231 `diskShiftInputs_of_openInputs`).  Theorem 1 of the paper remains open. -/
theorem diskShiftInputs_of_rowInputs (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (R : RowInputs G p s hN) :
    Nonempty (DiskShiftFamily.DiskShiftInputs DiskActualPeriodFamily.family G p s.a s.c s.chan) :=
  ConditionalAssembly231.diskShiftInputs_of_openInputs G p s hN hNe hG hnull
    (openInputs_of_rowInputs G p s hN hNe hG hnull R)

/-! ### D. Y3 — the assembled conditional Theorem 1 with row-level inputs -/

/-- **Y3 (recommended form).**  231 `theorem1_of_open_inputs_exists` with `OpenInputs` replaced by
`RowInputs` in `hgood`; the other hypotheses (`Conf`, `G`, `hG`, `hconf`) are exactly 231's.
*Conditional*; **this does not close Theorem 1 of the paper, which remains open.** -/
theorem theorem1_of_row_inputs_exists (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputs G p s (by omega)) ∧
      ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
        PowerSeries.constantCoeff U ≠ 0 →
        ChiralSoftRegular.seriesMetric G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
        (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
          CayleyPoleFactorization.Good G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
        Conf (N - q.2 + 1) (DiskFirstDifference.contracted p s.a b q)) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskShiftFamily.diskAt DiskActualPeriodFamily.family G p =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((DiskShiftFamily.hardWord N).map p) := by
  refine ConditionalAssembly231.theorem1_of_open_inputs_exists Conf G hG hconf ?_
  intro N p h6 hNe hc
  obtain ⟨s, ⟨R⟩, hcl⟩ := hgood N p h6 hNe hc
  exact ⟨s, ⟨openInputs_of_rowInputs G p s _ hNe (fun v w => hG v w) (hconf N p hc).1 R⟩, hcl⟩

/-- **Y3 in the `029` shape of `DiskSource.Theorem1StatementOf`, existential-witness form**
(`theorem1_of_row_inputs_exists` rewritten as in 031 `theorem1StatementOf_shape`).
*Conditional*; Theorem 1 of the paper remains open. -/
theorem theorem1StatementOf_row_inputs_exists
    (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop) (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputs G p s (by omega)) ∧
      ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
        PowerSeries.constantCoeff U ≠ 0 →
        ChiralSoftRegular.seriesMetric G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
        (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
          CayleyPoleFactorization.Good G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
        Conf (N - q.2 + 1) (DiskFirstDifference.contracted p s.a b q)) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskSource.diskSource (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2)
          (DiskShiftFamily.P2of DiskActualPeriodFamily.family K (N + 2)
            (DiskSource.mandelstam (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none)
              (N + 2))) =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((List.range N).map fun i => DiskShiftFamily.kOf p (i + 1)) := by
  intro N p hN hNe hc
  have h := theorem1_of_row_inputs_exists Conf G hG hconf hgood N p hN hNe hc
  rw [DiskShiftFamily.range_map_kOf, ← h]
  rfl

/-- **Y3, packet form.**  231 `theorem1_of_open_inputs` with `OpenInputs` replaced by `RowInputs`
in `hinputs` (at every witness); `hG`, `hconf`, `hshift`, `hclosed` exactly 231's (031 verbatim).
*Conditional*; **this does not close Theorem 1 of the paper, which remains open.** -/
theorem theorem1_of_row_inputs (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hshift : ∀ N p, 6 ≤ N → Conf N p → Nonempty (DiskFirstDifference.ShiftWitness G p))
    (hclosed : ∀ N p, 6 ≤ N → Conf N p → ∀ s : DiskFirstDifference.ShiftWitness G p,
      ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
      PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
      Conf (N - q.2 + 1) (DiskFirstDifference.contracted p s.a b q))
    (hinputs : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∀ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputs G p s (by omega))) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskShiftFamily.diskAt DiskActualPeriodFamily.family G p =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((DiskShiftFamily.hardWord N).map p) := by
  refine ConditionalAssembly231.theorem1_of_open_inputs Conf G hG hconf hshift hclosed ?_
  intro N p h6 hNe hc s
  obtain ⟨R⟩ := hinputs N p h6 hNe hc s
  exact ⟨openInputs_of_rowInputs G p s _ hNe (fun v w => hG v w) (hconf N p hc).1 R⟩

/-- **Y3, packet form, `029` shape.**  231 `theorem1StatementOf_open_inputs` with `OpenInputs`
replaced by `RowInputs` in `hinputs`.  *Conditional*; Theorem 1 of the paper remains open. -/
theorem theorem1StatementOf_row_inputs (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hshift : ∀ N p, 6 ≤ N → Conf N p → Nonempty (DiskFirstDifference.ShiftWitness G p))
    (hclosed : ∀ N p, 6 ≤ N → Conf N p → ∀ s : DiskFirstDifference.ShiftWitness G p,
      ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
      PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
      Conf (N - q.2 + 1) (DiskFirstDifference.contracted p s.a b q))
    (hinputs : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∀ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputs G p s (by omega))) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskSource.diskSource (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2)
          (DiskShiftFamily.P2of DiskActualPeriodFamily.family K (N + 2)
            (DiskSource.mandelstam (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none)
              (N + 2))) =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((List.range N).map fun i => DiskShiftFamily.kOf p (i + 1)) := by
  refine ConditionalAssembly231.theorem1StatementOf_open_inputs Conf G hG hconf hshift hclosed ?_
  intro N p h6 hNe hc s
  obtain ⟨R⟩ := hinputs N p h6 hNe hc s
  exact ⟨openInputs_of_rowInputs G p s _ hNe (fun v w => hG v w) (hconf N p hc).1 R⟩

end

end

end YMEYM.RowLevelAssembly239
