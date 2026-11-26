import YMEYM.InteriorGluingDictionary258
import YMEYM.AnchoredTailGluing259
import YMEYM.InteriorCyclicRows260
import YMEYM.RootFunctionalOrdinaryClosure
import YMEYM.RootActualBlockMoments
import YMEYM.HardRowDictionary242
import YMEYM.TerminalDiagonal257

/-!
# 261 (task BB) — the row fields `hrows` / `hcyc` of `RowInputsFunOrd`, reduced to one named P4

Gluing of accepted components (no new mathematics), with the frozen 246
`FunctionalRowDefs246.blockBf` as the only diagonal function:

* BB1 `InteriorP4` (the named open statement P4 of task AU at an endpoint: 258
  `AnchorColumnIndependence` of the actual Cayley numerator on every odd interior hard block on its
  cut) and `rowContractionFun_blockBf_all_of_P4` (the contracted row for every odd block of length
  `≥ 3`: anchored blocks through 259, interior blocks through 258 and `InteriorP4`).
* BB2 `hrows_of_P4`: the literal `hrows` field of `RootFunctionalOrdinaryClosure.RowInputsFunOrd`
  (N3 242, contracted row BB1, functional N4 `RootActualBlockMoments`).
* BB3 `hcyc_of_P4`: the literal `hcyc` field (260 cyclic rows, contracted row BB1, one `bbar`
  bound before `∀ c`).
* BB4 `NodeInputs` (= `RowInputsFunOrd` minus `hrows`, `hcyc`), the constructor
  `rowInputsFunOrd_of_nodeInputs`, and the two assembly theorems with one explicit `hP4`.
* BB6 endpoint unions: 229 `NonCyclicCutVanishing` for every odd non-cyclic block, 229
  `CyclicCutResidueIdentity` for every odd cyclic segment (with the frozen
  `LowerCyclicInvariance` as explicit premise off start zero).

P4 appears only as the explicit hypothesis `hP4` of reduction theorems, never inside a structure
field. Theorem 1 of the paper remains OPEN (this is a reduction to P4 and to the remaining node
fields, not a closure). Author-side development, not accepted. No paper statement is proved.
-/

set_option autoImplicit false

namespace YMEYM.RowFieldsClosure261

noncomputable section

open scoped Polynomial
open HardCutResidueFormula229 (k0 s0)
open FunctionalRowDefs246 (blockBf RowContractionFun)
open HardCutRowReduction234 (cwords)

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### A. BB1 — the named hypothesis and the contracted row of every odd block -/

omit [CharZero K] in
/-- **P4 at the endpoint `(q, Q, n)` (open; task AU's target, named here).** For every odd
interior hard block `T` (`1 ∉ T`, duplicate-free labels in `[1, n − 2]`, `3 ≤ |T|`) on its cut
(`hhard` = 223 `HardGenericExcept` at `T`, `hTcut` = `B₀(K_T, K_T) = 0`), the weighted block
correction of the actual Cayley numerator does not depend on the anchor column (258
`AnchorColumnIndependence`). The premises are exactly the `T`-dependent hypotheses under which
258 consumes `hP4`; the `T`-independent ones (`hsymm`, `hKnull`) are binders of every consumer. -/
def InteriorP4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) :
    Prop :=
  ∀ T : List ℕ, T.Nodup → (∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) → 3 ≤ T.length → T.length % 2 = 1 →
    1 ∉ T →
    HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset →
    Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0 →
    InteriorDiagonalAlgebra258.AnchorColumnIndependence (DiskPeriodBG.sp (s0 G q Q n)) T
      (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))

/-- **BB1 (reduction to `InteriorP4`).** For every odd hard block `T` of length `≥ 3` on its cut,
under the raw kinematic block, the 246 contracted row `RowContractionFun` holds with the frozen
diagonal `blockBf G q Q n T` on every contracted word: anchored blocks (`1 ∈ T`) by 259
`rowContractionFun_anchored` (no further hypothesis), interior blocks (`1 ∉ T`) by 258
`rowContractionFun_blockBf_of_P4` with `hP4 T …`. -/
theorem rowContractionFun_blockBf_all_of_P4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hP4 : InteriorP4 G q Q n) :
    ∀ c ∈ cwords n T, RowContractionFun G q Q n T (blockBf G q Q n T) c := by
  by_cases h1 : 1 ∈ T
  · exact AnchoredTailGluing259.rowContractionFun_anchored G q Q n T hTnd hTb hT3 hTodd h1 hsymm
      hKnull hhard hTcut
  · have hTle := ActualLocalLStraddle.hard_length_le n hTnd hTb
    exact InteriorGluingDictionary258.rowContractionFun_blockBf_of_P4 G q Q n (by omega) T hTnd
      hTb hT3 hTodd h1 hsymm hKnull hhard hTcut (hP4 T hTnd hTb hT3 hTodd h1 hhard hTcut)

omit [CharZero K] in
/-- **Which statement of task AU discharges `InteriorP4` (plumbing, a reduction to P4 itself).**
The hypothesis `hAU` is, for a fixed `G`, the endpoint statement in the binder order of AU2
(`actual_anchorColumnIndependence G q Q n T hTnd hTb hT3 hTodd hsymm hKnull hhard hTcut h1`);
given `hsymm` and `hKnull` at the endpoint it yields `InteriorP4 G q Q n` by one application. -/
theorem interiorP4_of_endpoint (G : Matrix ι ι K)
    (hAU : ∀ (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ),
      T.Nodup → (∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) → 3 ≤ T.length → T.length % 2 = 1 →
      (∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v) →
      (∀ i, 1 ≤ i → i ≤ n - 2 →
        Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0) →
      HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
        (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset →
      Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0 → 1 ∉ T →
      InteriorDiagonalAlgebra258.AnchorColumnIndependence (DiskPeriodBG.sp (s0 G q Q n)) T
        (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))))
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0) :
    InteriorP4 G q Q n :=
  fun T hTnd hTb hT3 hTodd h1 hhard hTcut =>
    hAU q Q n T hTnd hTb hT3 hTodd hsymm hKnull hhard hTcut h1

omit [CharZero K] in
/-- **The assembly form of `hP4` from the endpoint form (plumbing).** If `InteriorP4 G q Q n`
holds at every endpoint with symmetric `G` and null hard legs, then it holds at every point `b` of
every 031 shift of a null configuration (228 `shift_hKnull`). This is the shape of `hP4` in the
assembly theorems of section D. -/
theorem hP4_shift_of_endpoint (G : Matrix ι ι K)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hend : ∀ (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ),
      (∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v) →
      (∀ i, 1 ≤ i → i ≤ n - 2 →
        Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0) →
      InteriorP4 G q Q n) :
    ∀ (N : ℕ) (p : Option (Fin N) → ι → K) (s : DiskFirstDifference.ShiftWitness G p) (b : K),
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) →
      InteriorP4 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) :=
  fun _ p s b hnull => hend _ _ _ hG (ShiftRootRegularity228.shift_hKnull G p s.a hnull b)

/-! ### B. BB2 — the `hrows` field -/

/-- **BB2, list form with the explicit diagonal.** At a separated root `b` of the all-line shift
(arbitrary shift coefficients `a`), for a duplicate-free list `L` whose finset is a spurious class
on shell at `b`, on every contracted word: 242 N3, the contracted row (BB1) and the functional N4
(`RootActualBlockMoments.hardCutRowZeroFun_blockBf`), both with the frozen `blockBf … L`. The
endpoint premises are derived as in 258 `nonCyclicCutVanishing_interior_at_shift`. -/
theorem spurious_rows_of_P4 {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K)
    (hsep : ShiftRootClassification230.RootSeparated G p a b)
    (L : List ℕ) (hLnd : L.Nodup)
    (hsp : ShiftRootClassification230.SpuriousClass N L.toFinset)
    (hm : ShiftRootClassification230.hardMass G p a b L.toFinset = 0)
    (hP4 : InteriorP4 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2)) :
    ∀ c ∈ cwords (N + 2) L,
      HardCutRowReduction234.HardLeadingRowZero G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L c ∧
        RowContractionFun G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) (N + 2) L
            (blockBf G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2) L) c ∧
          FunctionalRowDefs246.HardCutRowZeroFun G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) (N + 2) L
            (blockBf G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2) L) c := by
  obtain ⟨hn4, hTb, hTodd, hT3⟩ := HardRowDictionary242.spurious_facts hLnd hsp
  have hKnull := ShiftRootRegularity228.shift_hKnull G p a hnull b
  have hhard := (ShiftRootClassification230.hardGenericExcept_of_separated G p a b hsep _
    (ShiftRootClassification230.hardRange_of_class hsp.1) hm).1
  have hTcut := ThreeLetterClosure245.hTcut_of_hardMass G p a b hLnd hTb hm
  have hnc := HardRowIdentities232.not_cyclicBlock_of_spurious hNe hLnd hsp
  intro c hc
  exact ⟨HardRowDictionary242.hardLeadingRowZero_of_232 G _ _ (N + 2) hn4 L hLnd hTb hG hKnull
      hhard hTcut hnc c hc,
    rowContractionFun_blockBf_all_of_P4 G _ _ (N + 2) L hLnd hTb hT3 (Nat.odd_iff.mp hTodd) hG
      hKnull hhard hTcut hP4 c hc,
    RootActualBlockMoments.hardCutRowZeroFun_blockBf G _ _ (N + 2) hn4 L hLnd hTb hTodd hT3 hG
      hKnull hhard hTcut hnc c hc⟩

/-- **BB2 (the literal `hrows` field of `RowInputsFunOrd`, reduction to `InteriorP4`).** The
statement is the type of the field `hrows` with the carrier polynomial `Dp`. The witness list is
`L = T.sort (· ≤ ·)` and the diagonal is `bf = blockBf … L`. Used premises: `RootSeparated`,
`SpuriousClass`, `hardMass = 0`; the premises `b ∈ Dp.roots` and `5 ≤ T.card` are not used. -/
theorem hrows_of_P4 (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (Dp : K[X])
    (hP4 : ∀ b : K, InteriorP4 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
      (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)) :
    ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
    ∀ T : Finset ℕ, ShiftRootClassification230.SpuriousClass N T →
    5 ≤ T.card →
    ShiftRootClassification230.hardMass G p s.a b T = 0 →
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = T ∧
      ∀ c ∈ HardCutRowReduction234.cwords (N + 2) L,
        HardCutRowReduction234.HardLeadingRowZero G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L c ∧
          ∃ bf : List ℕ → K,
            FunctionalRowDefs246.RowContractionFun G
                (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
                (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L bf c ∧
              FunctionalRowDefs246.HardCutRowZeroFun G
                (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
                (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L bf c := by
  intro b _hb hsep T hsp _h5 hm
  have hnd : (T.sort (· ≤ ·)).Nodup := T.sort_nodup (· ≤ ·)
  have hfs : (T.sort (· ≤ ·)).toFinset = T := T.sort_toFinset (· ≤ ·)
  refine ⟨T.sort (· ≤ ·), hnd, hfs, fun c hc => ?_⟩
  have h := spurious_rows_of_P4 G p s.a hNe hG hnull b hsep (T.sort (· ≤ ·)) hnd
    (by rw [hfs]; exact hsp) (by rw [hfs]; exact hm) (hP4 b) c hc
  exact ⟨h.1, _, h.2.1, h.2.2⟩

/-! ### C. BB3 — the `hcyc` field -/

/-- **BB3, the contracted row on the cyclic channels (reduction to `InteriorP4`).** At every
physical channel root `b ∈ s.chan` of a 031 witness and every on-shell cyclic channel
`q ∈ civs N`, the contracted row with the frozen `blockBf` of the segment
`cseg (stdWord (N + 2)) q` holds on every contracted word (BB1; `RootSeparated` at `b` through 231
`rootSeparated_of_chan` from the node-I carrier fields, exactly as 260 `cyclic_rows_at_root`). -/
theorem cyclic_rowContraction_at_root_of_P4 (G : Matrix ι ι K) {N : ℕ}
    (p : Option (Fin N) → ι → K) (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N)
    (hNe : Even N) (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (Dp : K[X])
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0)
    (hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
        ShiftRootClassification230.hardMass G p s.a b T ≠ 0) →
      ShiftRootClassification230.RootSeparated G p s.a b)
    (hP4 : ∀ b : K, InteriorP4 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
      (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)) :
    ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p s.a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
      ∀ c ∈ HardCutRowReduction234.cwords (N + 2)
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q),
        RowContractionFun G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
          (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)
          (blockBf G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)) c := by
  intro b hb q hq hm
  have hsepb : ShiftRootClassification230.RootSeparated G p s.a b :=
    ConditionalAssembly231.rootSeparated_of_chan G p s.a Dp s.cpoly s.c s.chan hN hNe hG hnull
      s.hshift hDp hD0 s.hcp s.hc0 s.hsplit hsep b hb
      (ConditionalAssembly231.notsoft_of_witness G p s b hb)
  obtain ⟨-, hq2, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
  have hcyc : ShiftRootClassification230.CyclicClass N
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset := ⟨q, hq, rfl⟩
  have hhard := (ShiftRootClassification230.hardGenericExcept_of_separated G p s.a b hsepb _
    (ShiftRootClassification230.hardRange_of_class
      (ShiftRootClassification230.cyclicClass_props hcyc).1) hm).1
  have hlen := ShiftRootClassification230.cseg_std_length N q (by omega)
  have hnd := ShiftRootClassification230.cseg_std_nodup N q
  have hTb : ∀ i ∈ SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q,
      1 ≤ i ∧ i ≤ N + 2 - 2 := fun i hi => by
    have := ShiftRootClassification230.mem_stdWord.mp (SourceDenominator.mem_of_mem_cseg hi)
    omega
  exact rowContractionFun_blockBf_all_of_P4 G _ _ (N + 2) _ hnd hTb (by rw [hlen]; exact hq3)
    (by rw [hlen]; exact hq2) hG (ShiftRootRegularity228.shift_hKnull G p s.a hnull b) hhard
    (ThreeLetterClosure245.hTcut_of_hardMass G p s.a b hnd hTb hm) (hP4 b)

/-- **BB3 with the explicit diagonal.** One scalar `bbar` (260; bound before `∀ c`) and, on every
contracted word, the cyclic leading row, the contracted row and the functional cyclic cut row, all
with the frozen `blockBf` of the segment. -/
theorem cyclic_rows_blockBf_at_root_of_P4 (G : Matrix ι ι K) {N : ℕ}
    (p : Option (Fin N) → ι → K) (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N)
    (hNe : Even N) (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (Dp : K[X])
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0)
    (hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
        ShiftRootClassification230.hardMass G p s.a b T ≠ 0) →
      ShiftRootClassification230.RootSeparated G p s.a b)
    (hP4 : ∀ b : K, InteriorP4 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
      (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)) :
    ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p s.a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
      ∃ bbar : K,
        ∀ c ∈ HardCutRowReduction234.cwords (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q),
          HardCutRowReduction234.CyclicLeadingRow G
              (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
              (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
              (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) c ∧
            RowContractionFun G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
              (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
              (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)
              (blockBf G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
                (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
                (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)) c ∧
              FunctionalRowDefs246.CyclicCutRowFun G
                (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
                (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
                (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)
                (blockBf G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
                  (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
                  (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)) bbar c := by
  intro b hb q hq hm
  obtain ⟨bbar, hrows⟩ := InteriorCyclicRows260.cyclic_rows_at_root G p s hN hNe hG hnull Dp hDp
    hD0 hsep b hb q hq hm
  exact ⟨bbar, fun c hc => ⟨(hrows c hc).1,
    cyclic_rowContraction_at_root_of_P4 G p s hN hNe hG hnull Dp hDp hD0 hsep hP4 b hb q hq hm c hc,
    (hrows c hc).2⟩⟩

/-- **BB3 (the literal `hcyc` field of `RowInputsFunOrd`, reduction to `InteriorP4`).** The
statement is the type of the field `hcyc`; `bbar` is bound before `∀ c`, and the diagonal is
`bf = blockBf` of the segment. Hypotheses: the root binders and the node-I carrier fields `Dp`,
`hDp`, `hD0`, `hsep` exactly as in 260 `cyclic_rows_at_root`, and `hP4`. -/
theorem hcyc_of_P4 (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (Dp : K[X])
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0)
    (hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
        ShiftRootClassification230.hardMass G p s.a b T ≠ 0) →
      ShiftRootClassification230.RootSeparated G p s.a b)
    (hP4 : ∀ b : K, InteriorP4 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
      (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)) :
    ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p s.a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
      ∃ bbar : K,
        (∀ c ∈ HardCutRowReduction234.cwords (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q),
          HardCutRowReduction234.CyclicLeadingRow G
              (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
              (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
              (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) c ∧
            ∃ bf : List ℕ → K,
              FunctionalRowDefs246.RowContractionFun G
                  (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
                  (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
                  (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bf c ∧
                FunctionalRowDefs246.CyclicCutRowFun G
                  (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
                  (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
                  (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bf bbar c) := by
  intro b hb q hq hm
  obtain ⟨bbar, hrows⟩ := cyclic_rows_blockBf_at_root_of_P4 G p s hN hNe hG hnull Dp hDp hD0 hsep
    hP4 b hb q hq hm
  exact ⟨bbar, fun c hc => ⟨(hrows c hc).1, _, (hrows c hc).2.1, (hrows c hc).2.2⟩⟩

/-! ### D. BB4 — the reduced interface `NodeInputs` and the assembly with one explicit `hP4` -/

/-- **The node inputs of `RowInputsFunOrd` (BB4).** Every field of
`RootFunctionalOrdinaryClosure.RowInputsFunOrd` except `hrows` and `hcyc`, verbatim (same names,
same types; doc-comments shortened). The two removed fields are supplied by `hrows_of_P4` and
`hcyc_of_P4` from these fields, the root binders and `hP4`. -/
structure NodeInputs (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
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
  /-- Node F (open): endpoint channel genericity at the first pion point (227 `hother`). -/
  hother : ∀ r ∈ DiskKernelRows.columns (N + 2), ∀ T : List ℕ,
    T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
    T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
    DiskPeriodBG.sA (PhysicalMassDictionary160.pairTable (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (DiskShiftFamily.legS
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹))
        (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0
  /-- Node F (open): Adler zeros at the other pion labels (227 `hrest`). -/
  hrest : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → ∃ A : PowerSeries K,
    SourceShiftSoft.εr (s.a (some i))⁻¹
        (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
      ChiralSoftRegular.inclusion (PowerSeries.X * A)
  /-- Node G/I (open): even mixed genericity at the singlet point (235 `SingletMixedGeneric`). -/
  hsingGen : SingletCubicZero235.SingletMixedGeneric G p s.a

/-- **BB4, the constructor (reduction to `hP4`).** The root interface from the node inputs: the
ten node fields are copied, `hrows` is `hrows_of_P4`, `hcyc` is `hcyc_of_P4` (with the node-I
carrier fields `Dp`, `hDp`, `hD0`, `hsep` of `r`). -/
def rowInputsFunOrd_of_nodeInputs (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hP4 : ∀ b : K, InteriorP4 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
      (SourceShiftSoft.shiftSeries p s.a b none) (N + 2))
    (r : NodeInputs G p s hN) : RootFunctionalOrdinaryClosure.RowInputsFunOrd G p s hN where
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
  hrows := hrows_of_P4 G p s hNe hG hnull r.Dp hP4
  hcyc := hcyc_of_P4 G p s hN hNe hG hnull r.Dp r.hDp r.hD0 r.hsep hP4

/-- The forgetful map: every root interface record gives node inputs (the two row fields are
dropped, all other fields are copied). -/
def nodeInputs_of_rowInputsFunOrd (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N)
    (r : RootFunctionalOrdinaryClosure.RowInputsFunOrd G p s hN) : NodeInputs G p s hN where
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

/-- **BB5 check (not vacuous by construction).** Under `hP4` (and the root binders) the node
inputs are inhabited exactly when the root interface is: `NodeInputs` is the projection of
`RowInputsFunOrd` forgetting the two row fields, and nothing was strengthened. -/
theorem nonempty_nodeInputs_iff_of_P4 (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hP4 : ∀ b : K, InteriorP4 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
      (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)) :
    Nonempty (NodeInputs G p s hN) ↔
      Nonempty (RootFunctionalOrdinaryClosure.RowInputsFunOrd G p s hN) :=
  ⟨fun ⟨r⟩ => ⟨rowInputsFunOrd_of_nodeInputs G p s hN hNe hG hnull hP4 r⟩,
    fun ⟨r⟩ => ⟨nodeInputs_of_rowInputsFunOrd G p s hN r⟩⟩

section

variable [DecidableEq K]

/-- **BB4, assembly (reduction to the node inputs and `hP4`).** The hypotheses of
`RootFunctionalOrdinaryClosure.theorem1_of_row_inputs_fun_ord_exists` with
`Nonempty (RowInputsFunOrd …)` replaced by `Nonempty (NodeInputs …)`, plus the single explicit
`hP4` (P4 at every point of every 031 shift of a null configuration; `hP4_shift_of_endpoint`
derives it from the endpoint form). Conclusion verbatim. Theorem 1 is NOT closed: `hgood`
(node inputs, closure clauses), `Conf`, `hconf` and `hP4` remain open inputs. -/
theorem theorem1_of_node_inputs_exists_of_P4
    (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (NodeInputs G p s (by omega)) ∧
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
        Conf (N - q.2 + 1) (InductionThreadedAssembly244.contractedLow p s.a b q)))
    (hP4 : ∀ (N : ℕ) (p : Option (Fin N) → ι → K) (s : DiskFirstDifference.ShiftWitness G p)
      (b : K), (∀ o, Matrix.toBilin' G (p o) (p o) = 0) →
      InteriorP4 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskShiftFamily.diskAt DiskActualPeriodFamily.family G p =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((DiskShiftFamily.hardWord N).map p) := by
  apply RootFunctionalOrdinaryClosure.theorem1_of_row_inputs_fun_ord_exists Conf G hG hconf
  intro N p h6 hNe hc
  obtain ⟨s, ⟨r⟩, hcl, hclLow⟩ := hgood N p h6 hNe hc
  exact ⟨s, ⟨rowInputsFunOrd_of_nodeInputs G p s _ hNe hG (hconf N p hc).1
    (fun b => hP4 N p s b (hconf N p hc).1) r⟩, hcl, hclLow⟩

/-- **BB4, assembly in the actual 029 source notation** (same hypotheses as
`theorem1_of_node_inputs_exists_of_P4`; conclusion verbatim from
`RootFunctionalOrdinaryClosure.theorem1StatementOf_row_inputs_fun_ord_exists`). Theorem 1 is NOT
closed. -/
theorem theorem1StatementOf_node_inputs_exists_of_P4
    (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop) (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (NodeInputs G p s (by omega)) ∧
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
        Conf (N - q.2 + 1) (InductionThreadedAssembly244.contractedLow p s.a b q)))
    (hP4 : ∀ (N : ℕ) (p : Option (Fin N) → ι → K) (s : DiskFirstDifference.ShiftWitness G p)
      (b : K), (∀ o, Matrix.toBilin' G (p o) (p o) = 0) →
      InteriorP4 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskSource.diskSource (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2)
          (DiskShiftFamily.P2of DiskActualPeriodFamily.family K (N + 2)
            (DiskSource.mandelstam (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none)
              (N + 2))) =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((List.range N).map fun i => DiskShiftFamily.kOf p (i + 1)) := by
  apply RootFunctionalOrdinaryClosure.theorem1StatementOf_row_inputs_fun_ord_exists Conf G hG hconf
  intro N p h6 hNe hc
  obtain ⟨s, ⟨r⟩, hcl, hclLow⟩ := hgood N p h6 hNe hc
  exact ⟨s, ⟨rowInputsFunOrd_of_nodeInputs G p s _ hNe hG (hconf N p hc).1
    (fun b => hP4 N p s b (hconf N p hc).1) r⟩, hcl, hclLow⟩

end

/-! ### E. BB6 — endpoint-level unions at the 229 endpoint `(q, Q, n)` -/

/-- **BB6 (a), node D2 for every odd non-cyclic block (reduction to `InteriorP4`).** 229
`NonCyclicCutVanishing` for every duplicate-free odd block `T ⊆ [1, n − 2]` with `3 ≤ |T|` that is
not a cyclic segment (`¬ CyclicBlock n T`), under the raw kinematic block: anchored blocks by 259
`nonCyclicCutVanishing_anchored`, interior blocks by 258 `nonCyclicCutVanishing_interior_of_P4`
(`4 ≤ n` from `ActualLocalLStraddle.hard_length_le`). No size is excluded (`|T| ≤ n − 2` is forced
by the labels). -/
theorem nonCyclicCutVanishing_all_of_P4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ HardRowIdentities232.CyclicBlock n T)
    (hP4 : InteriorP4 G q Q n) :
    HardCutResidueFormula229.NonCyclicCutVanishing G q Q n T := by
  by_cases h1 : 1 ∈ T
  · exact AnchoredTailGluing259.nonCyclicCutVanishing_anchored G q Q n T hTnd hTb hT3 hTodd h1
      hsymm hKnull hhard hTcut hnc
  · have hTle := ActualLocalLStraddle.hard_length_le n hTnd hTb
    exact InteriorGluingDictionary258.nonCyclicCutVanishing_interior_of_P4 G q Q n (by omega) T
      hTnd hTb hT3 hTodd h1 hsymm hKnull hhard hTcut hnc
      (hP4 T hTnd hTb hT3 hTodd h1 hhard hTcut)

/-- **BB6 (b), node H for every odd cyclic segment (reduction to `InteriorP4` and, off start
zero, to the frozen `LowerCyclicInvariance`).** For even `n ≥ 4` and every cyclic segment
`T₀ = cseg (stdWord n) c₀` of odd length `≥ 3` on its cut, under the raw kinematic block, null
parent `hP` and momentum conservation `hcons` (literal `CyclicAnchoredDefect` form): 229
`CyclicCutResidueIdentity G q Q n c₀`. Route: 246 `cyclicCutResidueIdentity_of_rows_fun` (its
`_start_zero` variant at `c₀.1 = 0`), rows from 260 `cyclic_rows_all` (one `bbar`) and BB1 (the
contracted row with `blockBf`), lower ordinary zero from 250 `lowerOrdinaryZero_of_cut`. The
premise `hinv` is used only when `c₀.1 ≠ 0`. -/
theorem cyclicCutResidueIdentity_all_of_P4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hTodd : Odd (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hT3 : 3 ≤ (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum = 0)
    (hcons : ChiralSoftRegular.atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0)
    (hP4 : InteriorP4 G q Q n)
    (hinv : c₀.1 ≠ 0 → HardCutRowReduction234.LowerCyclicInvariance G q Q n c₀) :
    HardCutResidueFormula229.CyclicCutResidueIdentity G q Q n c₀ := by
  have hlen : (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length = min c₀.2 (n - 2) := by
    rw [SourceDenominator.cseg, List.length_take, List.length_rotate,
      HardCutRowReduction234.length_stdWord]
  have hm : c₀.2 < n - 2 := by
    by_contra h
    have ho := hTodd
    rw [hlen, min_eq_right (by omega)] at ho
    obtain ⟨k, hk⟩ := ho
    obtain ⟨r, hr⟩ := hn
    omega
  have hc1 : 1 ≤ c₀.2 := by
    have h3 := hT3
    rw [hlen, min_eq_left (by omega)] at h3
    omega
  have hc2 : c₀.2 ≤ n - 2 := by omega
  obtain ⟨-, hTnd, hTb, -⟩ := HardCutRowReduction234.cseg_facts n c₀ hc1 hc2
  obtain ⟨bbar, -, hrows⟩ := InteriorCyclicRows260.cyclic_rows_all G q Q n c₀ hn hn4 hTodd hT3
    hsymm hKnull hhard hTcut hcons
  have hrc := rowContractionFun_blockBf_all_of_P4 G q Q n _ hTnd hTb hT3
    (Nat.odd_iff.mp hTodd) hsymm hKnull hhard hTcut hP4
  have hall : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      HardCutRowReduction234.CyclicLeadingRow G q Q n
          (SourceDenominator.cseg (DiskSource.stdWord n) c₀) c ∧
        ∃ bf : List ℕ → K,
          RowContractionFun G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) bf c ∧
            FunctionalRowDefs246.CyclicCutRowFun G q Q n
              (SourceDenominator.cseg (DiskSource.stdWord n) c₀) bf bbar c :=
    fun c hc => ⟨(hrows c hc).1, _, hrc c hc, (hrows c hc).2⟩
  have hstd : (DiskSource.stdWord n).toFinset = Finset.Icc 1 (n - 2) := by
    ext i
    rw [List.mem_toFinset, HardCutRowReduction234.mem_stdWord_iff, Finset.mem_Icc]
  have hord := LowerOrdinaryZero250.lowerOrdinaryZero_of_cut G q Q n _ hn4 hn hTnd hTb hTodd
    hsymm hKnull hP
    (by
      rw [← hstd, ← LowerOrdinaryZero250.sum_map_k0 q Q (HardCutRowReduction234.stdWord_nodup n)
        fun i hi => HardCutRowReduction234.mem_stdWord_iff.mp hi, add_comm]
      exact hcons)
    (by
      rw [← LowerOrdinaryZero250.sum_map_k0 q Q hTnd hTb]
      exact hTcut)
    hhard
  by_cases h0 : c₀.1 = 0
  · exact FunctionalRowInterface246.cyclicCutResidueIdentity_of_rows_fun_start_zero G q Q n c₀
      bbar hn4 h0 hc1 hc2 hall hord
  · exact FunctionalRowInterface246.cyclicCutResidueIdentity_of_rows_fun G q Q n c₀ bbar hn4 hc1
      hc2 hall hord (hinv h0)

/-! ### F. BB7 — P4 discharged by the merged component 257; unconditional versions

Every theorem of sections A–E that took `hP4` has an unconditional successor here, obtained by
applying it to `interiorP4_actual` (endpoint) or `hP4_shift_actual` (assembly form). The source of
P4 is `TerminalDiagonal257.actual_anchorColumnIndependence` (component 257), stated with 257's own
verbatim copies of `colTable` / `AnchorColumnIndependence`; their identification with 258's is the
definitional lemma `anchorColumnIndependence_257_iff_258`. -/

section

variable {K : Type*} [Field K]

/-- 257's verbatim copy of the anchor-column block table is 258's (definitional). -/
theorem colTable_257_eq_258 (t : ℕ → ℕ → K) (T : List ℕ) (c : ℕ → K) :
    TerminalDiagonal257.colTable t T c = InteriorDiagonalAlgebra258.colTable t T c :=
  rfl

/-- 257's verbatim copy of P4 is 258's `AnchorColumnIndependence` (definitional). -/
theorem anchorColumnIndependence_257_iff_258 (t : ℕ → ℕ → K) (T : List ℕ) (f : List ℕ → K) :
    TerminalDiagonal257.AnchorColumnIndependence t T f ↔
      InteriorDiagonalAlgebra258.AnchorColumnIndependence t T f :=
  Iff.rfl

end

/-- **BB7, P4 at every endpoint (unconditional).** `InteriorP4 G q Q n` for symmetric `G` and null
hard legs: `interiorP4_of_endpoint` applied to 257 `actual_anchorColumnIndependence` through
`anchorColumnIndependence_257_iff_258`. -/
theorem interiorP4_actual (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0) :
    InteriorP4 G q Q n :=
  interiorP4_of_endpoint G
    (fun q Q n T hTnd hTb hT3 hTodd hsymm hKnull hhard hTcut h1 =>
      (anchorColumnIndependence_257_iff_258 _ _ _).mp
        (TerminalDiagonal257.actual_anchorColumnIndependence G q Q n T hTnd hTb hT3 hTodd hsymm
          hKnull hhard hTcut h1))
    q Q n hsymm hKnull

/-- **BB7, the assembly form of `hP4` (unconditional).** P4 at every point `b` of every 031 shift of
a null configuration (`hP4_shift_of_endpoint` applied to `interiorP4_actual`). -/
theorem hP4_shift_actual (G : Matrix ι ι K)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v) :
    ∀ (N : ℕ) (p : Option (Fin N) → ι → K) (s : DiskFirstDifference.ShiftWitness G p) (b : K),
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) →
      InteriorP4 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) :=
  hP4_shift_of_endpoint G hG fun q Q n hsymm hKnull => interiorP4_actual G q Q n hsymm hKnull

/-- **BB7 / BB1 (unconditional).** The 246 contracted row with the frozen `blockBf` on every
contracted word of every odd hard block of length `≥ 3` on its cut, from the raw kinematic block. -/
theorem rowContractionFun_blockBf_all (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0) :
    ∀ c ∈ cwords n T, RowContractionFun G q Q n T (blockBf G q Q n T) c :=
  rowContractionFun_blockBf_all_of_P4 G q Q n T hTnd hTb hT3 hTodd hsymm hKnull hhard hTcut
    (interiorP4_actual G q Q n hsymm hKnull)

/-- **BB7 / BB2 (unconditional): the literal `hrows` field of `RowInputsFunOrd`** with the carrier
polynomial `Dp`, from `Even N`, symmetry and null momenta only (`L = T.sort (· ≤ ·)`,
`bf = blockBf … L`). -/
theorem hrows_actual (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (Dp : K[X]) :
    ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
    ∀ T : Finset ℕ, ShiftRootClassification230.SpuriousClass N T →
    5 ≤ T.card →
    ShiftRootClassification230.hardMass G p s.a b T = 0 →
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = T ∧
      ∀ c ∈ HardCutRowReduction234.cwords (N + 2) L,
        HardCutRowReduction234.HardLeadingRowZero G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L c ∧
          ∃ bf : List ℕ → K,
            FunctionalRowDefs246.RowContractionFun G
                (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
                (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L bf c ∧
              FunctionalRowDefs246.HardCutRowZeroFun G
                (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
                (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L bf c :=
  hrows_of_P4 G p s hNe hG hnull Dp fun b => hP4_shift_actual G hG N p s b hnull

/-- **BB7 / BB3 (unconditional): the literal `hcyc` field of `RowInputsFunOrd`.** Hypotheses: the
root binders and the node-I carrier fields `Dp`, `hDp`, `hD0`, `hsep` (exactly as 260
`cyclic_rows_at_root`); `bbar` is bound before `∀ c`, `bf = blockBf` of the segment. -/
theorem hcyc_actual (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (Dp : K[X])
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0)
    (hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
        ShiftRootClassification230.hardMass G p s.a b T ≠ 0) →
      ShiftRootClassification230.RootSeparated G p s.a b) :
    ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p s.a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
      ∃ bbar : K,
        (∀ c ∈ HardCutRowReduction234.cwords (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q),
          HardCutRowReduction234.CyclicLeadingRow G
              (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
              (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
              (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) c ∧
            ∃ bf : List ℕ → K,
              FunctionalRowDefs246.RowContractionFun G
                  (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
                  (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
                  (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bf c ∧
                FunctionalRowDefs246.CyclicCutRowFun G
                  (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
                  (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
                  (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bf bbar c) :=
  hcyc_of_P4 G p s hN hNe hG hnull Dp hDp hD0 hsep fun b => hP4_shift_actual G hG N p s b hnull

/-- **BB7 / BB4, the constructor (unconditional).** The root interface `RowInputsFunOrd` from the node
inputs and the root binders alone: the ten node fields are copied, `hrows := hrows_actual …`,
`hcyc := hcyc_actual …`. (The name `rowInputsFunOrd_of_nodeInputs` is kept by the `hP4` version.) -/
def rowInputsFunOrd_of_nodeInputs_actual (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (r : NodeInputs G p s hN) : RootFunctionalOrdinaryClosure.RowInputsFunOrd G p s hN where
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
  hrows := hrows_actual G p s hNe hG hnull r.Dp
  hcyc := hcyc_actual G p s hN hNe hG hnull r.Dp r.hDp r.hD0 r.hsep

/-- **BB7 / BB5 (unconditional).** Under the root binders, the node inputs are inhabited exactly when
the root interface `RowInputsFunOrd` is. -/
theorem nonempty_nodeInputs_iff (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) :
    Nonempty (NodeInputs G p s hN) ↔
      Nonempty (RootFunctionalOrdinaryClosure.RowInputsFunOrd G p s hN) :=
  ⟨fun ⟨r⟩ => ⟨rowInputsFunOrd_of_nodeInputs_actual G p s hN hNe hG hnull r⟩,
    fun ⟨r⟩ => ⟨nodeInputs_of_rowInputsFunOrd G p s hN r⟩⟩

/-- **BB7 / BB6 (a) (unconditional).** 229 `NonCyclicCutVanishing` for every duplicate-free odd block
`T ⊆ [1, n − 2]`, `3 ≤ |T|`, that is not a cyclic segment, from the raw kinematic block. -/
theorem nonCyclicCutVanishing_all (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ HardRowIdentities232.CyclicBlock n T) :
    HardCutResidueFormula229.NonCyclicCutVanishing G q Q n T :=
  nonCyclicCutVanishing_all_of_P4 G q Q n T hTnd hTb hT3 hTodd hsymm hKnull hhard hTcut hnc
    (interiorP4_actual G q Q n hsymm hKnull)

/-- **BB7 / BB6 (b) (reduction only to the frozen `LowerCyclicInvariance` off start zero).** 229
`CyclicCutResidueIdentity` for every cyclic segment of odd length `≥ 3` (even `n ≥ 4`) on its cut,
from the raw kinematic block, null parent, conservation, and `hinv` used only when `c₀.1 ≠ 0`. -/
theorem cyclicCutResidueIdentity_all (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hTodd : Odd (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hT3 : 3 ≤ (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum = 0)
    (hcons : ChiralSoftRegular.atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0)
    (hinv : c₀.1 ≠ 0 → HardCutRowReduction234.LowerCyclicInvariance G q Q n c₀) :
    HardCutResidueFormula229.CyclicCutResidueIdentity G q Q n c₀ :=
  cyclicCutResidueIdentity_all_of_P4 G q Q n c₀ hn hn4 hTodd hT3 hsymm hKnull hP hhard hTcut hcons
    (interiorP4_actual G q Q n hsymm hKnull) hinv

section

variable [DecidableEq K]

/-- **BB7 / BB4, assembly (reduction to the node inputs only).** The hypotheses of
`RootFunctionalOrdinaryClosure.theorem1_of_row_inputs_fun_ord_exists` with
`Nonempty (RowInputsFunOrd …)` replaced by `Nonempty (NodeInputs …)`, and nothing else; conclusion
verbatim. Theorem 1 is NOT closed: `Conf`, `hconf` and `hgood` (witness, node I/E/F/G fields, the two
closure clauses) remain open inputs. -/
theorem theorem1_of_node_inputs_exists
    (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (NodeInputs G p s (by omega)) ∧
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
          ((DiskShiftFamily.hardWord N).map p) :=
  theorem1_of_node_inputs_exists_of_P4 Conf G hG hconf hgood (hP4_shift_actual G hG)

/-- **BB7 / BB4, assembly in the actual 029 source notation** (same hypotheses as
`theorem1_of_node_inputs_exists`; conclusion verbatim from
`RootFunctionalOrdinaryClosure.theorem1StatementOf_row_inputs_fun_ord_exists`). Theorem 1 is NOT
closed. -/
theorem theorem1StatementOf_node_inputs_exists
    (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop) (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (NodeInputs G p s (by omega)) ∧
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
          ((List.range N).map fun i => DiskShiftFamily.kOf p (i + 1)) :=
  theorem1StatementOf_node_inputs_exists_of_P4 Conf G hG hconf hgood (hP4_shift_actual G hG)

end

end

end YMEYM.RowFieldsClosure261
