import YMEYM.TDomainFactorisation240
import YMEYM.HardRowDictionary242
import YMEYM.InductionThreadedAssembly244

/-!
# 245 — node D2 closed at `|T| = 3` (242 ∘ 240); `hrows` discharged for three-letter spurious classes

**This does not close Theorem 1 of the paper, which remains OPEN. No paper statement is proved.**

* AE1 (`nonCyclicCutVanishing_three`, `_spurious`): 229's `NonCyclicCutVanishing` (node D2) for a
  non-cyclic three-letter block at the 229 endpoint, from the endpoint kinematics (`4 ≤ n`, a
  duplicate-free block of hard labels, a symmetric metric, null hard legs, the endpoint cut) and
  223's `HardGenericExcept` alone: 242 `nonCyclicCutVanishing_three_of_N2b` with its N2(b) premise
  `hfac` discharged by 240 `tDomainFactorisation_three` (240's conclusion is literally `hfac`).
* AE2 (`rows_three`, `_spurious`): the four 234 row `Prop`s at `|T| = 3` (242
  `rows_three_of_N2b` ∘ 240).
* AE3 (`hrows_three_at_shift`, `hrows_three_at_root`): the body of 244 `RowInputsLow.hrows` for a
  three-letter spurious class at a separated root of the 031 shift, with every 229/233 edge
  hypothesis derived from frozen lemmas (228 `shift_hKnull`, 230 `hardGenericExcept_of_separated`,
  230 `hard_block_mass` + 229 `map_k0_hard`, 232 `not_cyclicBlock_of_spurious`, 242 `spurious_facts`);
  beyond the packet, the list-form D2 statement on the shift and the 239 D2 regularity statement at
  such a root (`nonCyclicCutVanishing_three_at_shift`, `hD2_three_at_shift`).
* AE4 (`RowInputsFive`, `rowInputsLow_of_five`, `rowInputsFive_of_low`,
  `theorem1_of_row_inputs_five_exists`): 244's `RowInputsLow` with `hrows` required only for
  spurious classes with `5 ≤ |T|`; the conditional Theorem 1 of 244 restated with it.
* AE5 (`theorem1StatementOf_row_inputs_five_exists`): the `029` shape.

The only new structure is `RowInputsFive`; no new `Prop`. Author-side development, not accepted.
-/

set_option autoImplicit false

namespace YMEYM.ThreeLetterClosure245

noncomputable section

open scoped Polynomial

/-! ### A. AE1/AE2 — D2 and the four row `Prop`s at `|T| = 3` at the 229 endpoint -/

section

open HardCutResidueFormula229 HardCutRowReduction234
open ChiralSoftRegular (atZero)
open HardChannelSimplePole223 (HardGenericExcept)
open HardRowIdentities232 (CyclicBlock)
open ShiftRootClassification230 (SpuriousClass)

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AE1 (node D2 at `|T| = 3`).** For a non-cyclic three-letter block at the 229 endpoint,
229's `NonCyclicCutVanishing` holds under the endpoint kinematics and 223's `HardGenericExcept`
alone: 242 `nonCyclicCutVanishing_three_of_N2b` with its N2(b) premise supplied by 240
`tDomainFactorisation_three` (no genericity used by 240). -/
theorem nonCyclicCutVanishing_three (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (a₁ a₂ a₃ : ℕ) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      [a₁, a₂, a₃].toFinset)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q n)).sum
      ([a₁, a₂, a₃].map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n [a₁, a₂, a₃]) :
    NonCyclicCutVanishing G q Q n [a₁, a₂, a₃] :=
  HardRowDictionary242.nonCyclicCutVanishing_three_of_N2b G q Q n hn4 a₁ a₂ a₃ hTnd hTb hsymm
    hKnull hhard hTcut hnc
    (TDomainFactorisation240.tDomainFactorisation_three G q Q n a₁ a₂ a₃ hn4 hTnd hTb hsymm
      hKnull hTcut)

/-- **AE1, spurious-class form.** At `n = N + 2` (`N` even), for a three-letter list form of a 230
spurious hard class: `4 ≤ N + 2` and the label range from 242 `spurious_facts`, non-cyclicity from
232 `not_cyclicBlock_of_spurious`. -/
theorem nonCyclicCutVanishing_three_spurious (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (N : ℕ) (hN : Even N) (a₁ a₂ a₃ : ℕ)
    (hTnd : [a₁, a₂, a₃].Nodup) (hsp : SpuriousClass N [a₁, a₂, a₃].toFinset)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ N + 2 - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) (N + 2)
      [a₁, a₂, a₃].toFinset)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q (N + 2))).sum
      ([a₁, a₂, a₃].map (k0 q Q (N + 2))).sum = 0) :
    NonCyclicCutVanishing G q Q (N + 2) [a₁, a₂, a₃] := by
  obtain ⟨hn4, hTb, -, -⟩ := HardRowDictionary242.spurious_facts hTnd hsp
  exact nonCyclicCutVanishing_three G q Q (N + 2) hn4 a₁ a₂ a₃ hTnd hTb hsymm hKnull hhard hTcut
    (HardRowIdentities232.not_cyclicBlock_of_spurious hN hTnd hsp)

/-- **AE2 (the four 234 row `Prop`s at `|T| = 3`).** N2(a) (241 via 242), N2(b) (240), N3 and N4
(242) on every contracted word, with the diagonal constant `e3 s₀ a₁ a₂ a₃`. -/
theorem rows_three (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (a₁ a₂ a₃ : ℕ) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      [a₁, a₂, a₃].toFinset)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q n)).sum
      ([a₁, a₂, a₃].map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n [a₁, a₂, a₃]) :
    ∀ c ∈ cwords n [a₁, a₂, a₃], OffDomainRowZero G q Q n [a₁, a₂, a₃] c ∧
      TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c ∧
      HardLeadingRowZero G q Q n [a₁, a₂, a₃] c ∧
      HardCutRowZero G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c :=
  HardRowDictionary242.rows_three_of_N2b G q Q n hn4 a₁ a₂ a₃ hTnd hTb hsymm hKnull hhard hTcut
    hnc
    (TDomainFactorisation240.tDomainFactorisation_three G q Q n a₁ a₂ a₃ hn4 hTnd hTb hsymm
      hKnull hTcut)

/-- **AE2, spurious-class form** (`n = N + 2`, `N` even). -/
theorem rows_three_spurious (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (N : ℕ) (hN : Even N) (a₁ a₂ a₃ : ℕ)
    (hTnd : [a₁, a₂, a₃].Nodup) (hsp : SpuriousClass N [a₁, a₂, a₃].toFinset)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ N + 2 - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) (N + 2)
      [a₁, a₂, a₃].toFinset)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q (N + 2))).sum
      ([a₁, a₂, a₃].map (k0 q Q (N + 2))).sum = 0) :
    ∀ c ∈ cwords (N + 2) [a₁, a₂, a₃], OffDomainRowZero G q Q (N + 2) [a₁, a₂, a₃] c ∧
      TDomainFactorisation G q Q (N + 2) [a₁, a₂, a₃] (e3 (s0 G q Q (N + 2)) a₁ a₂ a₃) c ∧
      HardLeadingRowZero G q Q (N + 2) [a₁, a₂, a₃] c ∧
      HardCutRowZero G q Q (N + 2) [a₁, a₂, a₃] (e3 (s0 G q Q (N + 2)) a₁ a₂ a₃) c := by
  obtain ⟨hn4, hTb, -, -⟩ := HardRowDictionary242.spurious_facts hTnd hsp
  exact rows_three G q Q (N + 2) hn4 a₁ a₂ a₃ hTnd hTb hsymm hKnull hhard hTcut
    (HardRowIdentities232.not_cyclicBlock_of_spurious hN hTnd hsp)

end

/-! ### B. AE3 — the edge hypotheses on the 031 shift and `hrows` at three-letter classes -/

section

open HardCutResidueFormula229 HardCutRowReduction234
open ChiralSoftRegular (atZero)
open HardChannelSimplePole223 (HardGenericExcept)
open HardRowIdentities232 (CyclicBlock)
open ShiftRootClassification230 (SpuriousClass)

/-- A three-element `Finset` of labels has a repetition-free three-letter list form
(Mathlib `Finset.card_eq_three`). -/
theorem exists_list_of_card_three {T : Finset ℕ} (h3 : T.card = 3) :
    ∃ a₁ a₂ a₃ : ℕ, [a₁, a₂, a₃].Nodup ∧ [a₁, a₂, a₃].toFinset = T := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  refine ⟨x, y, z, ?_, ?_⟩
  · simp [hxy, hxz, hyz]
  · ext i
    simp

/-- The size of a 230 spurious hard class is `3` or at least `5` (odd and at least `3`, 230
`HardOddClass`). -/
theorem three_or_five_le {N : ℕ} {T : Finset ℕ} (hsp : SpuriousClass N T) :
    T.card = 3 ∨ 5 ≤ T.card := by
  obtain ⟨⟨-, hodd, h3, -⟩, -, -⟩ := hsp
  rw [Nat.odd_iff] at hodd
  omega

/-- A 230 spurious class with at least five labels needs `8 ≤ N` (`N` even): the class has odd
size at most `N - 1` and is not soft (size `≠ N - 1`), so its size is at most `N - 3`.  In
particular, at `N = 6` (`n = 8`) every spurious class has exactly three labels. -/
theorem eight_le_of_five_le_card {N : ℕ} {T : Finset ℕ} (hNe : Even N) (hsp : SpuriousClass N T)
    (h5 : 5 ≤ T.card) : 8 ≤ N := by
  obtain ⟨⟨hsub, hodd, -, hle⟩, -, hns⟩ := hsp
  have hne : T.card ≠ N + 2 - 3 := fun h => hns ⟨hsub, h⟩
  rw [Nat.odd_iff] at hodd
  obtain ⟨k, hk⟩ := hNe
  omega

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [CharZero K] in
/-- **`hTcut` on the 031 shift from `hardMass`.** For a duplicate-free list of hard labels, the
229 endpoint cut `B₀ (Σ_L k₀) (Σ_L k₀) = 0` at `q_b = kOf (shiftSeries p a b)`,
`Q_b = shiftSeries p a b none`, `n = N + 2` is 230's `hardMass G p a b L.toFinset = 0`
(229 `map_k0_hard`, `ChiralSoftRegular.zero_sum`, 230 `hard_block_mass`). -/
theorem hTcut_of_hardMass (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) {L : List ℕ} (hLnd : L.Nodup)
    (hLb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ N + 2 - 2)
    (hm : ShiftRootClassification230.hardMass G p a b L.toFinset = 0) :
    Matrix.toBilin' G
        (L.map (k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2))).sum
        (L.map (k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2))).sum = 0 := by
  rw [HardCutResidueFormula229.map_k0_hard _ _ (N + 2) hLb, ChiralSoftRegular.zero_sum,
    ShiftRootClassification230.hard_block_mass G p a b hLnd, hm]

/-- **AE3 on the 031 shift (any shift coefficients `a`).** At a separated root `b`
(230 `RootSeparated`) where a three-letter spurious hard class `T` is on shell
(`hardMass G p a b T = 0`), the four 234 row `Prop`s hold at `q_b`, `Q_b`, `n = N + 2` for the list
form `L = [a₁, a₂, a₃]` of `T` and `bT = e3 (s0 G q_b Q_b (N + 2)) a₁ a₂ a₃`. Every edge hypothesis
is derived: `hKnull` from the nullness of `p` (228 `shift_hKnull`), `hhard` from `RootSeparated`
(230 `hardGenericExcept_of_separated`), `hTcut` from `hm` (`hTcut_of_hardMass`), `hn4`/`hTb`/`hnc`
from `SpuriousClass` (242 `spurious_facts`, 232 `not_cyclicBlock_of_spurious`). -/
theorem hrows_three_at_shift (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K)
    (hsep : ShiftRootClassification230.RootSeparated G p a b)
    (T : Finset ℕ) (hsp : SpuriousClass N T) (h3 : T.card = 3)
    (hm : ShiftRootClassification230.hardMass G p a b T = 0) :
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = T ∧ ∃ bT : K,
      ∀ c ∈ HardCutRowReduction234.cwords (N + 2) L,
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
            (SourceShiftSoft.shiftSeries p a b none) (N + 2) L bT c := by
  obtain ⟨a₁, a₂, a₃, hLnd, hLT⟩ := exists_list_of_card_three h3
  subst hLT
  obtain ⟨-, hLb, -, -⟩ := HardRowDictionary242.spurious_facts hLnd hsp
  exact ⟨[a₁, a₂, a₃], hLnd, rfl, _,
    rows_three_spurious G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) N hNe a₁ a₂ a₃ hLnd hsp hG
      (ShiftRootRegularity228.shift_hKnull G p a hnull b)
      (ShiftRootClassification230.hardGenericExcept_of_separated G p a b hsep _
        (ShiftRootClassification230.hardRange_of_class hsp.1) hm).1
      (hTcut_of_hardMass G p a b hLnd hLb hm)⟩

/-- **AE3 (`hrows` at three-letter spurious classes).** Exactly the body of 244
`RowInputsLow.hrows` (after its premises) for a spurious class with `T.card = 3`, at a separated
root of the shift `s.a` of a 031 witness `s`; `hrows_three_at_shift` at `a = s.a`. (`hN` is part of
the packet's binder list; it is not needed by the proof.) -/
theorem hrows_three_at_root (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K)
    (hsep : ShiftRootClassification230.RootSeparated G p s.a b)
    (T : Finset ℕ) (hsp : SpuriousClass N T) (h3 : T.card = 3)
    (hm : ShiftRootClassification230.hardMass G p s.a b T = 0) :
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
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L bT c :=
  hrows_three_at_shift G p s.a hNe hG hnull b hsep T hsp h3 hm

/-- **(Beyond the packet) D2 at `|T| = 3` on the 031 shift, list form.** At a separated root
where a three-letter spurious class is on shell, 229's `NonCyclicCutVanishing` holds at
`q_b`, `Q_b`, `n = N + 2` for a list form of the class (AE1 with the derived edge hypotheses). -/
theorem nonCyclicCutVanishing_three_at_shift (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K)
    (hsep : ShiftRootClassification230.RootSeparated G p a b)
    (T : Finset ℕ) (hsp : SpuriousClass N T) (h3 : T.card = 3)
    (hm : ShiftRootClassification230.hardMass G p a b T = 0) :
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = T ∧
      NonCyclicCutVanishing G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) (N + 2) L := by
  obtain ⟨a₁, a₂, a₃, hLnd, hLT⟩ := exists_list_of_card_three h3
  subst hLT
  obtain ⟨-, hLb, -, -⟩ := HardRowDictionary242.spurious_facts hLnd hsp
  exact ⟨[a₁, a₂, a₃], hLnd, rfl,
    nonCyclicCutVanishing_three_spurious G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) N hNe a₁ a₂ a₃ hLnd hsp hG
      (ShiftRootRegularity228.shift_hKnull G p a hnull b)
      (ShiftRootClassification230.hardGenericExcept_of_separated G p a b hsep _
        (ShiftRootClassification230.hardRange_of_class hsp.1) hm).1
      (hTcut_of_hardMass G p a b hLnd hLb hm)⟩

/-- **(Beyond the packet) the D2 regularity statement at a three-letter spurious root.** At a
separated root `b` with simple channel roots (230 `SimpleChannelRoots`, a node-I input) where a
three-letter spurious class is on shell, the expanded actual shifted disk source is regular
(239 `hD2_at_of_rows` fed with `hrows_three_at_shift`; the quantified form is 231's `hD2`
restricted to `T.card = 3`). -/
theorem hD2_three_at_shift (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K)
    (hsep : ShiftRootClassification230.RootSeparated G p a b)
    (hsimp : ShiftRootClassification230.SimpleChannelRoots G p a b)
    (T : Finset ℕ) (hsp : SpuriousClass N T) (h3 : T.card = 3)
    (hm : ShiftRootClassification230.hardMass G p a b T = 0) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        ChiralSoftRegular.inclusion A := by
  obtain ⟨L, hLnd, hLT, bT, hrows⟩ := hrows_three_at_shift G p a hNe hG hnull b hsep T hsp h3 hm
  exact RowLevelAssembly239.hD2_at_of_rows G p a b hNe hsep hsimp T hsp hm L hLnd hLT bT hrows

/-! ### B'. The residual D2 obligation for a spurious class of any size (beyond the packet) -/

/-- **(Beyond the packet) the residual form of `hrows` for a spurious class of any size.** At a
separated root of the 031 shift where a spurious class `T` (any odd size `≥ 3`) is on shell, for a
list form `L` of `T` and a constant `bT`, the four 234 row `Prop`s follow from N2(b)
(`TDomainFactorisation … bT`) and N4 (`HardCutRowZero … bT`) alone: N2(a) is 241
`offDomainRowZero_of_233` and N3 is 242 `hardLeadingRowZero_of_232`, with every edge hypothesis
derived as in `hrows_three_at_shift`.  So for `|T| ≥ 5` the only open content of `RowInputsFive.hrows`
is the pair N2(b) + N4 with one common class constant `bT`. -/
theorem hrows_at_shift_of_N2b_N4 (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K)
    (hsep : ShiftRootClassification230.RootSeparated G p a b)
    (T : Finset ℕ) (hsp : SpuriousClass N T)
    (hm : ShiftRootClassification230.hardMass G p a b T = 0)
    (L : List ℕ) (hLnd : L.Nodup) (hLT : L.toFinset = T) (bT : K)
    (hfac : ∀ c ∈ cwords (N + 2) L,
      TDomainFactorisation G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) (N + 2) L bT c)
    (hcut : ∀ c ∈ cwords (N + 2) L,
      HardCutRowZero G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) (N + 2) L bT c) :
    ∀ c ∈ cwords (N + 2) L,
      OffDomainRowZero G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L c ∧
        TDomainFactorisation G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L bT c ∧
        HardLeadingRowZero G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L c ∧
        HardCutRowZero G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L bT c := by
  subst hLT
  obtain ⟨hn4, hTb, hTodd, hT3⟩ := HardRowDictionary242.spurious_facts hLnd hsp
  have hhard := (ShiftRootClassification230.hardGenericExcept_of_separated G p a b hsep _
    (ShiftRootClassification230.hardRange_of_class hsp.1) hm).1
  have hTcut := hTcut_of_hardMass G p a b hLnd hTb hm
  have hKnull := ShiftRootRegularity228.shift_hKnull G p a hnull b
  have hnc := HardRowIdentities232.not_cyclicBlock_of_spurious hNe hLnd hsp
  intro c hc
  exact ⟨KLTRowDictionary241.offDomainRowZero_of_233 G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2) hn4 L hLnd hTb hTodd hT3 hG hKnull hhard
      hTcut c hc,
    hfac c hc,
    HardRowDictionary242.hardLeadingRowZero_of_232 G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2) hn4 L hLnd hTb hG hKnull hhard hTcut hnc
      c hc,
    hcut c hc⟩

/-- **(Beyond the packet) the residual with 232's block constant.** As
`hrows_at_shift_of_N2b_N4` with `bT = blockConstant (N + 2) s₀ B₀ k₀ L` (232), where N4 is supplied
by 242 `hardCutRowZero_of_232_block` from 232's first-moment identity `hM1` (232's open obligation
O1, proved there only for singleton-side splits).  For `|T| ≥ 5` the open content is then N2(b)
with this constant and O1. -/
theorem hrows_at_shift_of_N2b_firstMoment (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K)
    (hsep : ShiftRootClassification230.RootSeparated G p a b)
    (T : Finset ℕ) (hsp : SpuriousClass N T)
    (hm : ShiftRootClassification230.hardMass G p a b T = 0)
    (L : List ℕ) (hLnd : L.Nodup) (hLT : L.toFinset = T)
    (hM1 : ∀ l ∈ DiskKernelRows.hardLabels (N + 2), HardRowIdentities232.lowerPart L l ≠ [] →
      HardRowIdentities232.upperPart (N + 2) L l ≠ [] →
      (HardRowIdentities232.lowerPart L l ++ HardRowIdentities232.upperPart (N + 2) L l).Perm L →
        HardRowIdentities232.firstMoment (N + 2)
          (s0 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) (N + 2)) (Matrix.toBilin' G)
          (k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) (N + 2)) L l = 0)
    (hfac : ∀ c ∈ cwords (N + 2) L,
      TDomainFactorisation G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) (N + 2) L
        (HardRowIdentities232.blockConstant (N + 2)
          (s0 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) (N + 2)) (Matrix.toBilin' G)
          (k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) (N + 2)) L) c) :
    ∀ c ∈ cwords (N + 2) L,
      OffDomainRowZero G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L c ∧
        TDomainFactorisation G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L
          (HardRowIdentities232.blockConstant (N + 2)
            (s0 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)) (Matrix.toBilin' G)
            (k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)) L) c ∧
        HardLeadingRowZero G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L c ∧
        HardCutRowZero G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L
          (HardRowIdentities232.blockConstant (N + 2)
            (s0 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)) (Matrix.toBilin' G)
            (k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)) L) c := by
  have hsp' : SpuriousClass N L.toFinset := by rw [hLT]; exact hsp
  have hm' : ShiftRootClassification230.hardMass G p a b L.toFinset = 0 := by rw [hLT]; exact hm
  obtain ⟨hn4, hTb, -, -⟩ := HardRowDictionary242.spurious_facts hLnd hsp'
  refine hrows_at_shift_of_N2b_N4 G p a hNe hG hnull b hsep T hsp hm L hLnd hLT _ hfac ?_
  exact HardRowDictionary242.hardCutRowZero_of_232_block G
    (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
    (SourceShiftSoft.shiftSeries p a b none) (N + 2) hn4 L hLnd hTb hG
    (ShiftRootRegularity228.shift_hKnull G p a hnull b)
    (ShiftRootClassification230.hardGenericExcept_of_separated G p a b hsep _
      (ShiftRootClassification230.hardRange_of_class hsp'.1) hm').1
    (hTcut_of_hardMass G p a b hLnd hTb hm')
    (HardRowIdentities232.not_cyclicBlock_of_spurious hNe hLnd hsp') hM1

end

/-! ### C. AE4 — `RowInputsFive` and the conditional Theorem 1 with it -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AE4: the row-level open inputs at one 031 witness, with node D2 required only for `|T| ≥ 5`.**
244 `InductionThreadedAssembly244.RowInputsLow` verbatim (binders, fields and field docstrings),
except that the node-D2 field `hrows` carries the extra premise `5 ≤ T.card →` (inserted right after
`SpuriousClass N T →`): the three-letter spurious classes are discharged by AE3
(`hrows_three_at_root`, via `rowInputsLow_of_five`), and a 230 spurious class has odd size `≥ 3`
(`three_or_five_le`).  Every field is an unproved open obligation (or the carrier `Dp`, `hDp`).
Nothing here inhabits this structure.  The only new structure of component 245. -/
structure RowInputsFive (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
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
    5 ≤ T.card →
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

/-- **AE4: `RowInputsFive → RowInputsLow`.** Field copy; the node-D2 field `hrows` of 244 is
recovered by the case split `T.card = 3 ∨ 5 ≤ T.card` (`three_or_five_le`): three-letter spurious
classes by AE3 (`hrows_three_at_root`, from `hNe`, `hG`, `hnull` and the `RootSeparated` premise),
the others by `r.hrows`.  No field of either structure is proved here beyond that case. -/
def rowInputsLow_of_five (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (r : RowInputsFive G p s hN) :
    InductionThreadedAssembly244.RowInputsLow G p s hN where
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
  hrows := fun b hb hsepb T hsp hm => by
    rcases three_or_five_le hsp with h3 | h5
    · exact hrows_three_at_root G p s hN hNe hG hnull b hsepb T hsp h3 hm
    · exact r.hrows b hb hsepb T hsp h5 hm
  hcyc := r.hcyc

/-- 244's `RowInputsLow` gives `RowInputsFive` (weaken `hrows`): `RowInputsFive` is never
stronger than `RowInputsLow`. -/
def rowInputsFive_of_low (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N)
    (R : InductionThreadedAssembly244.RowInputsLow G p s hN) : RowInputsFive G p s hN where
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
  hrows := fun b hb hsepb T hsp _ hm => R.hrows b hb hsepb T hsp hm
  hcyc := R.hcyc

variable [DecidableEq K]

/-- **AE4 (`theorem1_of_row_inputs_five_exists`, conditional).**  244
`theorem1_of_row_inputs_low_exists` with `RowInputsLow` replaced by `RowInputsFive` in `hgood`
(node D2 required only for spurious classes with `5 ≤ |T|`); `Conf`, `G`, `hG`, `hconf` and both
closure clauses are exactly 244's.  Proof: 244 applied to the converted `hgood`
(`rowInputsLow_of_five`, with `hnull` from `hconf`, `4 ≤ N` from `6 ≤ N`, `Even N` from the binder).
*Conditional*; **this does not close Theorem 1 of the paper, which remains open.** -/
theorem theorem1_of_row_inputs_five_exists (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputsFive G p s (by omega)) ∧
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
        Conf (N - q.2 + 1) (InductionThreadedAssembly244.contractedLow p s.a b q))) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskShiftFamily.diskAt DiskActualPeriodFamily.family G p =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((DiskShiftFamily.hardWord N).map p) := by
  refine InductionThreadedAssembly244.theorem1_of_row_inputs_low_exists Conf G hG hconf ?_
  intro M pM h6 hMe hcM
  obtain ⟨s, ⟨r⟩, hcl, hclLow⟩ := hgood M pM h6 hMe hcM
  exact ⟨s, ⟨rowInputsLow_of_five G pM s (by omega) hMe hG (hconf M pM hcM).1 r⟩, hcl, hclLow⟩

/-- **AE5: AE4 in the `029` shape of `DiskSource.Theorem1StatementOf`** (as 244
`theorem1StatementOf_row_inputs_low_exists`).  *Conditional*; Theorem 1 of the paper remains
open. -/
theorem theorem1StatementOf_row_inputs_five_exists
    (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop) (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputsFive G p s (by omega)) ∧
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
        Conf (N - q.2 + 1) (InductionThreadedAssembly244.contractedLow p s.a b q))) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskSource.diskSource (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2)
          (DiskShiftFamily.P2of DiskActualPeriodFamily.family K (N + 2)
            (DiskSource.mandelstam (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none)
              (N + 2))) =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((List.range N).map fun i => DiskShiftFamily.kOf p (i + 1)) := by
  intro N p hN hNe hc
  have h := theorem1_of_row_inputs_five_exists Conf G hG hconf hgood N p hN hNe hc
  rw [DiskShiftFamily.range_map_kOf, ← h]
  rfl

end

end

end YMEYM.ThreeLetterClosure245
