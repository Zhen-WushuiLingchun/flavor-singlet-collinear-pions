import YMEYM.FunctionalRowInterface246
import YMEYM.LowerOrdinaryZero250

/-!
# Private functional ordinary-source closure at the actual shift roots

Only one input is removed: the LowerOrdinaryZero conjunct of 246 RowInputsFun.hcyc.
250 lowerOrdinaryZero_at_root supplies it from existing node-I fields, Even N,
symmetry, and original physical nullness. All functional quantifiers, all other
open fields, the physical hconf domain, and both lower-configuration closure
clauses are unchanged. This does not inhabit the remaining interface and does
not close Theorem 1. No wrapping source is developed here.

Frozen input: 85a2aacc71b7b6e1f048392ac617ae46127c4e66.
Author: GPT-6.1 Sol, max, 2026-09-30. Private source, not a project acceptance.
-/
set_option autoImplicit false
namespace YMEYM.RootFunctionalOrdinaryClosure
noncomputable section
open scoped Polynomial
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

structure RowInputsFunOrd (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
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
  /-- Node D2 (open): the functional 246 row-level identities at every on-shell spurious hard
  channel with at least five labels of a separated root (quantified as 231 `hD2`; replaces it
  through 246 `nonCyclicCutVanishing_of_rows_fun`, 229 `source_regular_of_cut_vanishing`, 209):
  on every contracted word, N3 and, for some diagonal function `bf`, the contracted row
  `RowContractionFun` and the functional N4 `HardCutRowZeroFun`. -/
  hrows : ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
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
                (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L bf c
  /-- Functional cyclic rows; the already-derived ordinary-zero conjunct is absent. -/
  hcyc : ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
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
                (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bf bbar c)

/-- Fill precisely the deleted conjunct using the actual 250 root theorem. -/
def rowInputsFun_of_ord (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (r : RowInputsFunOrd G p s hN) :
    FunctionalRowInterface246.RowInputsFun G p s hN where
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
    obtain ⟨bbar, h⟩ := r.hcyc b hb q hq hm
    exact ⟨bbar, h, LowerOrdinaryZero250.lowerOrdinaryZero_at_root G p s hN hNe hG hnull
      r.Dp r.hDp r.hD0 r.hsep b hb q hq hm⟩

/-- Dropping the redundant conjunct preserves all other fields and quantifiers. -/
def rowInputsFunOrd_of_fun (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N)
    (r : FunctionalRowInterface246.RowInputsFun G p s hN) : RowInputsFunOrd G p s hN where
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
    obtain ⟨bbar, h, _⟩ := r.hcyc b hb q hq hm
    exact ⟨bbar, h⟩

/-- At the original physical domain, the deletion changes no obtainable witness. -/
theorem nonempty_rowInputsFunOrd_iff (G : Matrix ι ι K) {N : ℕ}
    (p : Option (Fin N) → ι → K) (s : DiskFirstDifference.ShiftWitness G p)
    (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) :
    Nonempty (RowInputsFunOrd G p s hN) ↔
      Nonempty (FunctionalRowInterface246.RowInputsFun G p s hN) := by
  constructor
  · rintro ⟨r⟩
    exact ⟨rowInputsFun_of_ord G p s hN hNe hG hnull r⟩
  · rintro ⟨r⟩
    exact ⟨rowInputsFunOrd_of_fun G p s hN r⟩

variable [DecidableEq K]

/-- 246's real functional assembly with precisely the redundant input removed.
All remaining scientific/frontier assumptions are still explicit and open. -/
theorem theorem1_of_row_inputs_fun_ord_exists (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputsFunOrd G p s (by omega)) ∧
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
  apply FunctionalRowInterface246.theorem1_of_row_inputs_fun_exists Conf G hG hconf
  intro N p h6 hNe hc
  obtain ⟨s, ⟨r⟩, hcl, hclLow⟩ := hgood N p h6 hNe hc
  exact ⟨s, ⟨rowInputsFun_of_ord G p s _ hNe hG (hconf N p hc).1 r⟩, hcl, hclLow⟩

/-- The same reduced frontier in the actual 029 source notation. -/
theorem theorem1StatementOf_row_inputs_fun_ord_exists
    (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop) (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputsFunOrd G p s (by omega)) ∧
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
  apply FunctionalRowInterface246.theorem1StatementOf_row_inputs_fun_exists Conf G hG hconf
  intro N p h6 hNe hc
  obtain ⟨s, ⟨r⟩, hcl, hclLow⟩ := hgood N p h6 hNe hc
  exact ⟨s, ⟨rowInputsFun_of_ord G p s _ hNe hG (hconf N p hc).1 r⟩, hcl, hclLow⟩

end
end YMEYM.RootFunctionalOrdinaryClosure
