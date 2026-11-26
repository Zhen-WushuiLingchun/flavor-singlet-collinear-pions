import YMEYM.ShiftRootClassification230
import YMEYM.HardCutResidueFormula229
import YMEYM.ShiftPionLabelOne227

/-!
# 231 — conditional end-to-end assembly of Theorem 1 on the actual objects from named open inputs

**This is a conditional assembly. It does not close Theorem 1 of the paper, which remains open.**
The final theorems `theorem1_of_open_inputs` (packet form, section E) and
`theorem1_of_open_inputs_exists` (one good witness per configuration, section F) conclude the 031
Theorem 1 statement for the actual polynomial-period family `DiskActualPeriodFamily.family`, but
every named hypothesis of them is an unproved open obligation of
`formal/audits/2026-09-29-cc-wave/OBLIGATIONS.md`:

* D2 — `hD2` (regularity of the actual shifted disk source at spurious hard roots; = 229
  `NonCyclicCutVanishing`);
* H — `hid` (229 `CyclicCutResidueIdentity`, the sewing identity `eq:gd-sewing` at cyclic roots);
* F — `hother`, `hrest` (label-1 endpoint genericity and the Adler zeros at the other pion labels);
* G — `hsing` (third-order singlet zero of the expansion);
* I — `hsep`, `hsimp`, `hDs`, `hD0` (and `Dp`, `hDp`); the existence of 031 shift witnesses
  (031 `hshift`) and the contraction closure (031 `hclosed`), or in section F one good witness
  with closure at it; a nonempty class `Conf`;
* E — `hlead` (leading regularity of the shifted disk words; gives `hdeg` through 083).

Nothing here proves any of these inputs. What is proved is only the plumbing: the inputs imply
the literal 031 record `DiskShiftInputs` (sections B–D) and hence, through the 031 induction, the
Theorem 1 shape (sections E, F).

Three packet inputs are **derived** here instead of assumed: the label-1 pairing condition `hne`
of 227 (from `Dp ≠ 0` and symmetry, via 230 `pairing_ne_zero_of_D0` and 227 `hne_of_pairing`);
230's soft-point regularity `hsoft` (a soft channel is on shell only at a pion point, at the
singlet point, or where a pairing `B₀(p ∅, p x)` vanishes, which `Dp ≠ 0` excludes; at the first
two the Adler zeros `hpion` (227 + `hrest`) and the singlet zero `hsing` give regularity:
`hsoft_of_expansions`); and the six-input pin `Extends6 family` (081 `family_extends6`). No
hypothesis mentions `numDisk`, `diskAt`, `treeSum`, the `hrep` equation or the Theorem 1
conclusion.
-/

set_option autoImplicit false

namespace YMEYM.ConditionalAssembly231

noncomputable section

open scoped Polynomial

/-! ### A. Cut bookkeeping on the 031 shift (unconditional) -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- The cyclic segment `c` of the 031 shifted hard word `wS p a b` is the image of the cyclic
segment `c` of the standard word `stdWord (N + 2) = [1, …, N]` under the 029 dictionary
`kOf (shiftSeries p a b)`. -/
theorem cseg_wS_eq_map (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (c : ℕ × ℕ) :
    SourceDenominator.cseg (DiskShiftFamily.wS p a b) c =
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c).map
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b)) := by
  rw [HardCutResidueFormula229.cseg_map, ← ShiftRootClassification230.hardWord_map_eq]
  rfl

/-- A cut `seriesMetric (Σ cseg) (Σ cseg) = X * U` of the cyclic channel `c` on the 031 shift at `b`
puts that channel on shell at `b`: its endpoint mass `hardMass` vanishes. -/
theorem hardMass_cseg_eq_zero_of_cut (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (c : ℕ × ℕ) (U : PowerSeries K)
    (hcut : ChiralSoftRegular.seriesMetric G
        (SourceDenominator.cseg (DiskShiftFamily.wS p a b) c).sum
        (SourceDenominator.cseg (DiskShiftFamily.wS p a b) c).sum = PowerSeries.X * U) :
    ShiftRootClassification230.hardMass G p a b
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c).toFinset = 0 := by
  rw [← ShiftRootClassification230.hard_block_mass G p a b
      (ShiftRootClassification230.cseg_std_nodup N c),
    ← ChiralSoftRegular.metric_zero, ← cseg_wS_eq_map, hcut]
  simp

end

/-! ### B. M1 — the Laurent form of `hres` from separation and the sewing identity -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **M1.** *Conditional* (on the open 229 identity `hid`, node H): at a separated point `b`
where the cyclic channel `c` is cut simply (`hcut`, `U(0) ≠ 0`), the `X⁻¹` coefficient of the
expanded actual shifted disk source is the 031 `hres` value.  Not a proof of `hres`: `hid` is
the open sewing identity `eq:gd-sewing`.  Theorem 1 of the paper remains open. -/
theorem hres_laurent_of_cyclic_identity (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hNe : Even N)
    (hsepb : ShiftRootClassification230.RootSeparated G p a b) (c : ℕ × ℕ)
    (hc : c ∈ SourceDenominator.civs N) (U : PowerSeries K)
    (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : ChiralSoftRegular.seriesMetric G
        (SourceDenominator.cseg (DiskShiftFamily.wS p a b) c).sum
        (SourceDenominator.cseg (DiskShiftFamily.wS p a b) c).sum = PowerSeries.X * U)
    (hid : HardCutResidueFormula229.CyclicCutResidueIdentity G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2) c) :
    (SourceShiftSoft.εr b
        (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a)).coeff (-1) =
      (-(CayleyTrees.numer (Matrix.toBilin' G)
          ((DiskShiftFamily.Iq p a b c).map ChiralSoftRegular.atZero)) *
        DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
          (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
          (DiskShiftFamily.kOfList (((DiskShiftFamily.Iq p a b c).sum ::
            DiskShiftFamily.Rq p a b c).map ChiralSoftRegular.atZero))
          (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none)) (N - c.2 + 3)) /
        PowerSeries.constantCoeff U := by
  obtain ⟨-, hc2, hc3, hc4⟩ := SourceDenominator.mem_civs.mp hc
  have hTnd := ShiftRootClassification230.cseg_std_nodup N c
  have hTlen := ShiftRootClassification230.cseg_std_length N c (by omega)
  have hm := hardMass_cseg_eq_zero_of_cut G p a b c U hcut
  have hcyc : ShiftRootClassification230.CyclicClass N
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c).toFinset := ⟨c, hc, rfl⟩
  obtain ⟨hhard, hmixed⟩ := ShiftRootClassification230.hardGenericExcept_of_separated G p a b
    hsepb _ (ShiftRootClassification230.hardRange_of_class
      (ShiftRootClassification230.cyclicClass_props hcyc).1) hm
  refine HardCutResidueFormula229.laurent_residue_hres_shape_of_identity G p a b
    (hNe.add even_two) (by omega) (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c) hTnd
    (fun i hi => HardCutResidueFormula229.mem_stdWord (SourceDenominator.mem_of_mem_cseg hi))
    (by rw [hTlen]; exact Nat.odd_iff.mpr hc2) (by omega) hhard hmixed U hU ?_ c hc rfl hid
  rw [← cseg_wS_eq_map]
  exact hcut

/-- **M1 (226 form).** *Conditional* (on the open identity `hid`, node H, and on separation at
the channel roots): the Laurent `hres` hypothesis of 226 `diskShiftInputs_of_expansions`,
verbatim.  The `Good` hypothesis on the other cyclic channels is not used in this direction; it
is kept in the binder list because 226's form has it.  Not a proof of `hres`. -/
theorem hres_of_inputs (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (chan : Finset K) (hNe : Even N)
    (hsepc : ∀ b ∈ chan, ShiftRootClassification230.RootSeparated G p a b)
    (hid : ∀ b ∈ chan, ∀ c ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c).toFinset = 0 →
        HardCutResidueFormula229.CyclicCutResidueIdentity G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) c) :
    ∀ b ∈ chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
      PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q).sum
          (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q')) →
      (SourceShiftSoft.εr b
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a)).coeff (-1) =
        (-(CayleyTrees.numer (Matrix.toBilin' G)
            ((DiskShiftFamily.Iq p a b q).map ChiralSoftRegular.atZero)) *
          DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
            (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
            (DiskShiftFamily.kOfList (((DiskShiftFamily.Iq p a b q).sum ::
              DiskShiftFamily.Rq p a b q).map ChiralSoftRegular.atZero))
            (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none)) (N - q.2 + 3)) /
        PowerSeries.constantCoeff U := by
  intro b hb q hq U hU hcut _
  exact hres_laurent_of_cyclic_identity G p a b hNe (hsepc b hb) q hq U hU hcut
    (hid b hb q hq (hardMass_cseg_eq_zero_of_cut G p a b q U hcut))

/-! ### C. M2 — root separation on the physical channel set `chan` -/

/-- Every physical channel root is a root of the 143 presentation polynomial `Dp ≠ 0`
(230 `mem_chan_iff`: a cyclic channel is on shell; cyclic channels are odd hard factors of `Dp`). -/
theorem mem_roots_of_mem_chan (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp cpoly : K[X]) (c : K) (chan : Finset K) (hN : 2 ≤ N)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0)
    (hcp : algebraMap K[X] (RatFunc K) cpoly = SourceDenominator.cden (CayleyDegree.metric G)
      ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0) (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (b : K) (hb : b ∈ chan) : b ∈ Dp.roots := by
  obtain ⟨T, hcyc, hm⟩ :=
    (ShiftRootClassification230.mem_chan_iff G p a cpoly c chan hcp hc0 hsplit b).mp hb
  exact (Polynomial.mem_roots hD0).mpr (ShiftRootClassification230.eval_eq_zero_of_hard G p a b Dp
    hN hDp T (ShiftRootClassification230.cyclicClass_props hcyc).1 hm)

/-- Away from the pion and singlet points (`b * a o ≠ 1` for every label `o`) no soft channel is
on shell at `b` (230 `soft_eq_sdiff`, `soft_onShell_iff`; the degenerate pairing branch is
excluded by `Dp ≠ 0` through 230 `pairing_ne_zero_of_D0`). -/
theorem soft_offShell_of_notsoft (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (b : K) (hnotsoft : ∀ o, b * a o ≠ 1) :
    ∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
      ShiftRootClassification230.hardMass G p a b T ≠ 0 := by
  intro T hT hm
  obtain ⟨x, rfl⟩ := ShiftRootClassification230.soft_eq_sdiff (by omega) hT
  rcases (ShiftRootClassification230.soft_onShell_iff G p a b hG hnull hshift x).mp hm with
    h | h | h
  · exact hnotsoft _ h
  · exact hnotsoft _ h
  · exact ShiftRootClassification230.pairing_ne_zero_of_D0 G p a Dp hN hNe hG hnull hshift hDp
      hD0 x h

/-- **M2.** *Conditional* (on the open off-soft separation input `hsep` of 230, node I): at a
physical channel root `b ∈ chan` that is not a pion or singlet point, the shift is root-separated. -/
theorem rootSeparated_of_chan (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp cpoly : K[X]) (c : K) (chan : Finset K) (hN : 4 ≤ N)
    (hNe : Even N) (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0)
    (hcp : algebraMap K[X] (RatFunc K) cpoly = SourceDenominator.cden (CayleyDegree.metric G)
      ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0) (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
        ShiftRootClassification230.hardMass G p a b T ≠ 0) →
      ShiftRootClassification230.RootSeparated G p a b)
    (b : K) (hb : b ∈ chan) (hnotsoft : ∀ o, b * a o ≠ 1) :
    ShiftRootClassification230.RootSeparated G p a b :=
  hsep b (mem_roots_of_mem_chan G p a Dp cpoly c chan (by omega) hDp hD0 hcp hc0 hsplit b hb)
    (soft_offShell_of_notsoft G p a Dp hN hNe hG hnull hshift hDp hD0 b hnotsoft)

/-- **230's `hsoft` is not an independent input.**  A soft channel is on shell at `b` only at a
pion point `b * a (some x) = 1`, at the singlet point `b * a none = 1`, or where the pairing
`B₀(p ∅, p x)` vanishes (230 `soft_root_is_pion`); the last is excluded by `Dp ≠ 0`
(`pairing_ne_zero_of_D0`).  At a pion point the Adler zero `hpion` (226 form, all labels), and at
the singlet point the third-order zero `hsing`, give regularity.  So `hsoft` follows from the open
F/G inputs; it is **not** proved outright. -/
theorem hsoft_of_expansions (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0)
    (hpion : ∀ i : Fin N, ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        ChiralSoftRegular.inclusion (PowerSeries.X * A))
    (hsing : ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a none)⁻¹ (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 3 * A)) :
    ∀ b ∈ Dp.roots, ∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
      ShiftRootClassification230.hardMass G p a b T = 0 → ∃ A : PowerSeries K,
        SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
          ChiralSoftRegular.inclusion A := by
  intro b _ T hT hm
  obtain ⟨x, -, h⟩ :=
    ShiftRootClassification230.soft_root_is_pion G p a b (by omega) hG hnull hshift T hT hm
  rcases h with h | h | h
  · obtain ⟨A, hA⟩ := hpion x
    rw [eq_inv_of_mul_eq_one_left h]
    exact ⟨PowerSeries.X * A, hA⟩
  · obtain ⟨A, hA⟩ := hsing
    rw [eq_inv_of_mul_eq_one_left h]
    exact ⟨PowerSeries.X ^ 3 * A, hA⟩
  · exact absurd h (ShiftRootClassification230.pairing_ne_zero_of_D0 G p a Dp hN hNe hG hnull
      hshift hDp hD0 x)

end

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The 031 witness fields `hsoft`, `hsoftφ` say exactly that no physical channel root is a pion
or singlet point: `b ∈ s.chan → b * s.a o ≠ 1`. -/
theorem notsoft_of_witness (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) : ∀ b ∈ s.chan, ∀ o, b * s.a o ≠ 1 := by
  intro b hb o h
  rw [eq_inv_of_mul_eq_one_left h] at hb
  cases o with
  | none => exact s.hsoftφ hb
  | some i =>
    exact s.hsoft (some i) (DiskShiftFamily.mem_hardWord.mpr (Option.some_ne_none i)) hb

end

/-! ### D. M3/M4 — the literal 031 record from the named open inputs

The hypotheses below are, besides the 031/143 kinematic and polynomial data, exactly the named
open inputs: 230 `hsep`, `hsimp`, `hD2`; 221 `hDs` (and `hD0`); 034 `hlead`; 227 `hother`,
`hrest`; 226 `hsing`; 229 `CyclicCutResidueIdentity` (`hid`).  None is proved here.  230's fourth
input `hsoft` is not a hypothesis: it is derived from `hrest`, `hother`, `hsing` and `hD0`
(`hsoft_of_expansions`). -/

section

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **M3 (raw form).** *Conditional*: the literal 031 record
`DiskShiftInputs DiskActualPeriodFamily.family G p a c chan` from the named open inputs.  The
227 pairing condition `hne` is derived (230 `pairing_ne_zero_of_D0` + `hG`, 227
`hne_of_pairing`), and so is 230's `hsoft` (`hsoft_of_expansions`); `hdeg` is produced inside
226 from `hlead` (083 `actual_disk_numerator_degree`).  This does not prove `hrep`, `hpion`, `hsinglet` or `hres`: each
is reduced to open inputs.  Theorem 1 of the paper remains open. -/
theorem diskShiftInputs_of_named_inputs (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp cpoly : K[X]) (c : K) (chan : Finset K)
    (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (ha0 : ∀ o, a o ≠ 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (hDs : Dp.Splits)
    (hcp : algebraMap K[X] (RatFunc K) cpoly = SourceDenominator.cden (CayleyDegree.metric G)
      ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0) (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hnotsoft : ∀ b ∈ chan, ∀ o, b * a o ≠ 1)
    (hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
        ShiftRootClassification230.hardMass G p a b T ≠ 0) →
      ShiftRootClassification230.RootSeparated G p a b)
    (hsimp : ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p a b →
      ShiftRootClassification230.SimpleChannelRoots G p a b)
    (hD2 : ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p a b →
      ∀ T : Finset ℕ, ShiftRootClassification230.SpuriousClass N T →
      ShiftRootClassification230.hardMass G p a b T = 0 → ∃ A : PowerSeries K,
        SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
          ChiralSoftRegular.inclusion A)
    (hlead : DiskShiftDegree.DiskLeadingRegular G p a)
    (hother : ∀ r ∈ DiskKernelRows.columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      DiskPeriodBG.sA (PhysicalMassDictionary160.pairTable (Matrix.toBilin' G)
        (fun i => ChiralSoftRegular.atZero (DiskShiftFamily.legS
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹))
          (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0)
    (hrest : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        ChiralSoftRegular.inclusion (PowerSeries.X * A))
    (hsing : ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a none)⁻¹ (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 3 * A))
    (hid : ∀ b ∈ chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
        HardCutResidueFormula229.CyclicCutResidueIdentity G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) q) :
    Nonempty (DiskShiftFamily.DiskShiftInputs DiskActualPeriodFamily.family G p a c chan) := by
  have hB : Matrix.toBilin' G (p (some ⟨0, by omega⟩)) (p none) ≠ 0 := by
    rw [hG]
    exact ShiftRootClassification230.pairing_ne_zero_of_D0 G p a Dp hN hNe hG hnull hshift hDp
      hD0 _
  have hne := ShiftPionLabelOne227.hne_of_pairing G p a (by omega) hB
  have hpion := ShiftPionLabelOne227.hpion_expansions_of_other_labels G p a hN hNe hG hnull
    hshift (ha0 _) hne hother hrest
  have hsoft := hsoft_of_expansions G p a Dp hN hNe hG hnull hshift hDp hD0 hpion hsing
  obtain ⟨numDisk, hrep⟩ := ShiftRootClassification230.hrep_of_separated_offSoft G p a Dp cpoly c
    chan hN hNe hG hnull hshift hDp hD0 hDs hcp hc0 hsplit hsep hsimp hD2 hsoft
  exact ShiftFieldInterfaces226.diskShiftInputs_of_expansions G p a c chan cpoly numDisk hc0
    hsplit hcp hrep hlead hpion hsing
    (hres_of_inputs G p a chan hNe
      (fun b hb => rootSeparated_of_chan G p a Dp cpoly c chan hN hNe hG hnull hshift hDp hD0
        hcp hc0 hsplit hsep b hb (hnotsoft b hb)) hid)

/-- **M4 (witness form).** *Conditional*: M3 with the 031 conserved-shift witness `s` supplying
`a, c, chan, cpoly` and the fields `hshift, ha0, hcp, hc0, hsplit`; `hnotsoft` comes from
`s.hsoft`, `s.hsoftφ` (`notsoft_of_witness`).  Theorem 1 of the paper remains open. -/
theorem diskShiftInputs_of_named_inputs_witness (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0) (hDs : Dp.Splits)
    (hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
        ShiftRootClassification230.hardMass G p s.a b T ≠ 0) →
      ShiftRootClassification230.RootSeparated G p s.a b)
    (hsimp : ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
      ShiftRootClassification230.SimpleChannelRoots G p s.a b)
    (hD2 : ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
      ∀ T : Finset ℕ, ShiftRootClassification230.SpuriousClass N T →
      ShiftRootClassification230.hardMass G p s.a b T = 0 → ∃ A : PowerSeries K,
        SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
          ChiralSoftRegular.inclusion A)
    (hlead : DiskShiftDegree.DiskLeadingRegular G p s.a)
    (hother : ∀ r ∈ DiskKernelRows.columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      DiskPeriodBG.sA (PhysicalMassDictionary160.pairTable (Matrix.toBilin' G)
        (fun i => ChiralSoftRegular.atZero (DiskShiftFamily.legS
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹))
          (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0)
    (hrest : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        ChiralSoftRegular.inclusion (PowerSeries.X * A))
    (hsing : ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a none)⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 3 * A))
    (hid : ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p s.a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
        HardCutResidueFormula229.CyclicCutResidueIdentity G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
          (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) q) :
    Nonempty (DiskShiftFamily.DiskShiftInputs DiskActualPeriodFamily.family G p s.a s.c s.chan) :=
  diskShiftInputs_of_named_inputs G p s.a Dp s.cpoly s.c s.chan hN hNe hG hnull s.hshift s.ha0
    hDp hD0 hDs s.hcp s.hc0 s.hsplit (notsoft_of_witness G p s) hsep hsimp hD2 hlead hother
    hrest hsing hid

/-- **M4, second variant (no chosen `Dp`).** *Conditional*: the polynomial representative `Dp`
of the 143 presentation denominator exists unconditionally (221 `shiftPresentationDen_mem_range`),
and `Dp ≠ 0` follows from the kinematic word regularity `hregw` (221 `presentationPoly_ne_zero`).
The remaining open inputs (`hDs` and the three 230 inputs `hsep`, `hsimp`, `hD2`) are stated for every polynomial
representative; the representative is unique (`algebraMap` is injective), so this is no
strengthening.  Theorem 1 of the paper remains open. -/
theorem diskShiftInputs_of_named_inputs_witness_regular (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N)
    (hNe : Even N) (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hregw : ∀ r ∈ DiskKernelRows.columns (N + 2),
      DiskSource.RegularWord (CayleyDegree.metric G)
        (DiskSource.diskWord (RatFunc K) (DiskShiftFamily.kOf (ChiralShift.shifted p s.a))
          (ChiralShift.shifted p s.a none) r).dropLast)
    (hDs : ∀ Dp : K[X], algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a → Dp.Splits)
    (hsep : ∀ Dp : K[X], algebraMap K[X] (RatFunc K) Dp =
        DiskPresentationDenominator143.shiftPresentationDen G p s.a →
      ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
        ShiftRootClassification230.hardMass G p s.a b T ≠ 0) →
      ShiftRootClassification230.RootSeparated G p s.a b)
    (hsimp : ∀ Dp : K[X], algebraMap K[X] (RatFunc K) Dp =
        DiskPresentationDenominator143.shiftPresentationDen G p s.a →
      ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
      ShiftRootClassification230.SimpleChannelRoots G p s.a b)
    (hD2 : ∀ Dp : K[X], algebraMap K[X] (RatFunc K) Dp =
        DiskPresentationDenominator143.shiftPresentationDen G p s.a →
      ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
      ∀ T : Finset ℕ, ShiftRootClassification230.SpuriousClass N T →
      ShiftRootClassification230.hardMass G p s.a b T = 0 → ∃ A : PowerSeries K,
        SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
          ChiralSoftRegular.inclusion A)
    (hlead : DiskShiftDegree.DiskLeadingRegular G p s.a)
    (hother : ∀ r ∈ DiskKernelRows.columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      DiskPeriodBG.sA (PhysicalMassDictionary160.pairTable (Matrix.toBilin' G)
        (fun i => ChiralSoftRegular.atZero (DiskShiftFamily.legS
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹))
          (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0)
    (hrest : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        ChiralSoftRegular.inclusion (PowerSeries.X * A))
    (hsing : ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a none)⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 3 * A))
    (hid : ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p s.a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
        HardCutResidueFormula229.CyclicCutResidueIdentity G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
          (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) q) :
    Nonempty (DiskShiftFamily.DiskShiftInputs DiskActualPeriodFamily.family G p s.a s.c s.chan) := by
  obtain ⟨Dp, hDp⟩ := RingHom.mem_range.mp
    (ReducedDenominatorBridge221.shiftPresentationDen_mem_range G p s.a)
  exact diskShiftInputs_of_named_inputs_witness G p s Dp hN hNe hG hnull hDp
    (ReducedDenominatorBridge221.presentationPoly_ne_zero G p s.a Dp hDp hregw) (hDs Dp hDp)
    (hsep Dp hDp) (hsimp Dp hDp) (hD2 Dp hDp) hlead hother hrest hsing hid

end

/-! ### E. M5 — the assembled conditional Theorem 1 -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The open inputs at one 031 witness, packaged (M5).**  Every field is an unproved open
obligation (or its polynomial carrier `Dp`, `hDp`): I (`hD0`, `hDs`, `hsep`, `hsimp`), D2 (`hD2`),
E (`hlead`), F (`hother`, `hrest`), G (`hsing`), H (`hid`).
The parameter `hN : 4 ≤ N` only makes the first hard label `⟨0, _⟩ : Fin N` available to
`hother`/`hrest`.  There is no `hne` field (derived from `hD0`), no `hsoft` field (derived,
`hsoft_of_expansions`) and no parity field (see `theorem1_of_open_inputs`).  Nothing here
inhabits this structure. -/
structure OpenInputs (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) where
  /-- The polynomial representative of the 143 presentation denominator. -/
  Dp : K[X]
  /-- `Dp` represents the 143 presentation denominator of the shift `s.a`. -/
  hDp : algebraMap K[X] (RatFunc K) Dp =
    DiskPresentationDenominator143.shiftPresentationDen G p s.a
  /-- Node I (open): `Dp ≠ 0`. -/
  hD0 : Dp ≠ 0
  /-- Node I (open): `Dp` splits. -/
  hDs : Dp.Splits
  /-- Node I (open): off-soft root separation (230 `hsep`). -/
  hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
      ShiftRootClassification230.hardMass G p s.a b T ≠ 0) →
    ShiftRootClassification230.RootSeparated G p s.a b
  /-- Node I (open): simple channel roots at separated roots (230 `hsimp`). -/
  hsimp : ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
    ShiftRootClassification230.SimpleChannelRoots G p s.a b
  /-- Node D2 (open): regularity at spurious hard roots (230 `hD2`). -/
  hD2 : ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
    ∀ T : Finset ℕ, ShiftRootClassification230.SpuriousClass N T →
    ShiftRootClassification230.hardMass G p s.a b T = 0 → ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        ChiralSoftRegular.inclusion A
  /-- Node E (open): leading regularity of the shifted disk words (034). -/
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
  /-- Node G (open): third-order singlet zero of the expansion (226 `hsing`). -/
  hsing : ∃ A : PowerSeries K,
    SourceShiftSoft.εr (s.a none)⁻¹
        (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
      ChiralSoftRegular.inclusion (PowerSeries.X ^ 3 * A)
  /-- Node H (open): the sewing identity at every on-shell cyclic channel (229). -/
  hid : ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
    ShiftRootClassification230.hardMass G p s.a b
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
      HardCutResidueFormula229.CyclicCutResidueIdentity G
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) q

variable [DecidableEq K]

/-- *Conditional*: the packaged open inputs at `s` (with `N` even, symmetry and nullness) give the
literal 031 record at `s`.  Theorem 1 of the paper remains open. -/
theorem diskShiftInputs_of_openInputs (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (I : OpenInputs G p s hN) :
    Nonempty (DiskShiftFamily.DiskShiftInputs DiskActualPeriodFamily.family G p s.a s.c s.chan) :=
  diskShiftInputs_of_named_inputs_witness G p s I.Dp hN hNe hG hnull I.hDp I.hD0 I.hDs I.hsep
    I.hsimp I.hD2 I.hlead I.hother I.hrest I.hsing I.hid

/-- **M5.  Theorem 1 on the class `Conf`, conditional on the named open inputs.**
**This does not close Theorem 1 of the paper, which remains open.**  `hG`, `hconf`, `hshift`,
`hclosed` are verbatim the 031 hypotheses of `theorem1_of_disk_inputs` (`hshift`, `hclosed` and a
nonempty `Conf` are node I, open); `hinputs` packages the remaining open inputs (nodes D2, H, F,
G, I, E) per witness, and is required only at even `N`: 031 is applied to the restricted class
`Conf N p ∧ Even N`, which inherits `hclosed` because `N - q.2 + 1` is even for `N` even and
`q ∈ civs N`.  `Extends6 family` is discharged by 081 `family_extends6`. -/
theorem theorem1_of_open_inputs (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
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
      ∀ s : DiskFirstDifference.ShiftWitness G p, Nonempty (OpenInputs G p s (by omega))) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskShiftFamily.diskAt DiskActualPeriodFamily.family G p =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((DiskShiftFamily.hardWord N).map p) := by
  intro N p hN hNe hc
  refine DiskFirstDifference.theorem1_of_disk_inputs DiskActualPeriodFamily.family G
    DiskActualPeriodFamily.family_extends6 (fun N p => Conf N p ∧ Even N) hG
    (fun N p h => hconf N p h.1) (fun N p h6 h => hshift N p h6 h.1) ?_ ?_ N p hN hNe
    ⟨hc, Nat.even_iff.mpr hNe⟩
  · intro N p h6 h s
    obtain ⟨I⟩ := hinputs N p h6 h.2 h.1 s
    exact diskShiftInputs_of_openInputs G p s _ h.2 hG (hconf N p h.1).1 I
  · intro N p h6 h s b hb q hq U hU hcut hgood
    refine ⟨hclosed N p h6 h.1 s b hb q hq U hU hcut hgood, ?_⟩
    obtain ⟨-, hq2, -, hq4⟩ := SourceDenominator.mem_civs.mp hq
    have hN2 := Nat.even_iff.mp h.2
    exact Nat.even_iff.mpr (by omega)

/-- **M5 in the `029` shape of `DiskSource.Theorem1StatementOf`** (via 031
`theorem1StatementOf_shape` on the restricted class `Conf N p ∧ Even N`).  *Conditional* on the
same open inputs; Theorem 1 of the paper remains open. -/
theorem theorem1StatementOf_open_inputs (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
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
      ∀ s : DiskFirstDifference.ShiftWitness G p, Nonempty (OpenInputs G p s (by omega))) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskSource.diskSource (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2)
          (DiskShiftFamily.P2of DiskActualPeriodFamily.family K (N + 2)
            (DiskSource.mandelstam (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none)
              (N + 2))) =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((List.range N).map fun i => DiskShiftFamily.kOf p (i + 1)) := by
  intro N p hN hNe hc
  refine DiskFirstDifference.theorem1StatementOf_shape DiskActualPeriodFamily.family G
    DiskActualPeriodFamily.family_extends6 (fun N p => Conf N p ∧ Even N) hG
    (fun N p h => hconf N p h.1) (fun N p h6 h => hshift N p h6 h.1) ?_ ?_ N p hN hNe
    ⟨hc, Nat.even_iff.mpr hNe⟩
  · intro N p h6 h s
    obtain ⟨I⟩ := hinputs N p h6 h.2 h.1 s
    exact diskShiftInputs_of_openInputs G p s _ h.2 hG (hconf N p h.1).1 I
  · intro N p h6 h s b hb q hq U hU hcut hgood
    refine ⟨hclosed N p h6 h.1 s b hb q hq U hU hcut hgood, ?_⟩
    obtain ⟨-, hq2, -, hq4⟩ := SourceDenominator.mem_civs.mp hq
    have hN2 := Nat.even_iff.mp h.2
    exact Nat.even_iff.mpr (by omega)

end

/-! ### F. Existential-witness form (beyond the packet)

031 `theorem1_of_disk_inputs` asks for the disk inputs at **every** `ShiftWitness` of every
configuration (`hdisk`), because its induction uses the witness chosen by `Classical.choice` from
`hshift`.  Hence `theorem1_of_open_inputs` asks for the open inputs at every witness, including
degenerate shifts where root separation may fail although every witness field holds.  The
induction itself only ever uses one witness per configuration, so the same proof (re-run here
with the 031 lemmas `differenceData`, `differenceData_atZero`, `differenceData_pionSoft`,
`differenceData_singletSoft`, `differenceData_zeroResidues_of_lower`, `seed_of_kinematics`)
needs the inputs and the contraction closure only at one chosen good witness.  This matches the
existential phrasing of node I in `OBLIGATIONS.md`. -/

section

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **031 B1d.4 with one good witness per configuration** (local variant of
`DiskFirstDifference.theorem1_of_disk_inputs`, same induction).  `hgood` supplies, for every
configuration of the class with `6 ≤ N`, *some* shift witness at which the 031 disk record exists
and at whose channel roots the class is closed under contraction.  Nothing about the value,
degree, residues or regularity of either source is assumed beyond the 031 record. -/
theorem theorem1_of_good_witness (F : DiskShiftFamily.PeriodFamily) (G : Matrix ι ι K)
    (hF : DiskShiftFamily.Extends6 F)
    (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p, 6 ≤ N → Conf N p → ∃ s : DiskFirstDifference.ShiftWitness G p,
      Nonempty (DiskShiftFamily.DiskShiftInputs F G p s.a s.c s.chan) ∧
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
      DiskShiftFamily.diskAt F G p =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((DiskShiftFamily.hardWord N).map p) := by
  suffices key : ∀ m, 2 ≤ m →
      ∀ c : {c : Σ n : ℕ, (Option (Fin n) → ι → K) // c.1 = 2 * m ∧ Conf c.1 c.2},
        DiskShiftFamily.diskAt F G c.1.2 =
          ChiralAction.treeSum (Matrix.toBilin' G) (c.1.2 none)
            ((DiskShiftFamily.hardWord c.1.1).map c.1.2) by
    intro N p hN hNe hc
    exact key (N / 2) (by omega) ⟨⟨N, p⟩, (by show N = 2 * (N / 2); omega), hc⟩
  refine YMEYM.all_multiplicity_uniqueness
    (Configuration := fun m =>
      {c : Σ n : ℕ, (Option (Fin n) → ι → K) // c.1 = 2 * m ∧ Conf c.1 c.2})
    (fun m c => ChiralAction.treeSum (Matrix.toBilin' G) (c.1.2 none)
      ((DiskShiftFamily.hardWord c.1.1).map c.1.2))
    (fun m c => DiskShiftFamily.diskAt F G c.1.2)
    (fun m c => if h : 3 ≤ m then
        (DiskFirstDifference.differenceData F G c.1.2
          (hgood c.1.1 c.1.2 (by rw [c.2.1]; omega) c.2.2).choose
          (hgood c.1.1 c.1.2 (by rw [c.2.1]; omega) c.2.2).choose_spec.1.some).reindex c.2.1
      else DiskFirstDifference.ShiftData.trivial K (2 * m))
    ?_ ?_ ?_ ?_ ?_
  · -- the six-input seed
    rintro ⟨⟨n, p⟩, hn, hc⟩
    obtain ⟨hnull, hcons, hreg⟩ := hconf n p hc
    exact DiskFirstDifference.seed_of_kinematics F G hF hG n p hn hnull hcons hreg
  · -- the represented first difference
    intro m hm c
    simp only [hm, ↓reduceDIte]
    rw [YMEYM.ShiftData.reindex_atZero]
    exact DiskFirstDifference.differenceData_atZero F G c.1.2 _ _ (hconf c.1.1 c.1.2 c.2.2).2.2
  · -- the pion Adler zeros
    intro m hm c
    simp only [hm, ↓reduceDIte]
    rw [YMEYM.ShiftData.reindex_pionSoft]
    exact DiskFirstDifference.differenceData_pionSoft F G c.1.2 _ _ (hconf c.1.1 c.1.2 c.2.2).1
  · -- the third-order singlet zero
    intro m hm c
    simp only [hm, ↓reduceDIte]
    rw [YMEYM.ShiftData.reindex_singletSoft]
    exact DiskFirstDifference.differenceData_singletSoft F G c.1.2 _ _
  · -- the residues, from the strong induction hypothesis
    intro m hm hlower c
    simp only [hm, ↓reduceDIte]
    rw [YMEYM.ShiftData.reindex_zeroResidues]
    refine DiskFirstDifference.differenceData_zeroResidues_of_lower F G c.1.2 _ _ ?_
    intro b hb q hq U hU hcut hgd
    obtain ⟨hq1, hq2, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
    have hN : c.1.1 = 2 * m := c.2.1
    have hcl := (hgood c.1.1 c.1.2 (by omega) c.2.2).choose_spec.2 b hb q hq U hU hcut hgd
    exact hlower ((c.1.1 - q.2 + 1) / 2) (by omega) (by omega)
      ⟨⟨c.1.1 - q.2 + 1, _⟩,
        (by show c.1.1 - q.2 + 1 = 2 * ((c.1.1 - q.2 + 1) / 2); omega), hcl⟩

/-- **M5, existential-witness form.**  *Conditional*; **this does not close Theorem 1 of the
paper, which remains open.**  Besides the standing kinematics `hG`, `hconf` (031 verbatim), the
single hypothesis `hgood` asks, for every configuration of the class with `6 ≤ N` even, for *one*
031 shift witness `s` carrying the packaged open inputs `OpenInputs G p s _` (nodes D2, H, F, G,
I, E) and the contraction closure of the class at the channel roots of `s` (node I).  It replaces
the three 031 hypotheses `hshift`, `hclosed`, `hdisk`-at-every-witness of
`theorem1_of_open_inputs`. -/
theorem theorem1_of_open_inputs_exists (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (OpenInputs G p s (by omega)) ∧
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
  intro N p hN hNe hc
  refine theorem1_of_good_witness DiskActualPeriodFamily.family G
    DiskActualPeriodFamily.family_extends6 (fun N p => Conf N p ∧ Even N) hG
    (fun N p h => hconf N p h.1) ?_ N p hN hNe ⟨hc, Nat.even_iff.mpr hNe⟩
  intro N p h6 h
  obtain ⟨s, ⟨I⟩, hcl⟩ := hgood N p h6 h.2 h.1
  refine ⟨s, diskShiftInputs_of_openInputs G p s _ h.2 hG (hconf N p h.1).1 I, ?_⟩
  intro b hb q hq U hU hcut hgd
  refine ⟨hcl b hb q hq U hU hcut hgd, ?_⟩
  obtain ⟨-, hq2, -, hq4⟩ := SourceDenominator.mem_civs.mp hq
  have hN2 := Nat.even_iff.mp h.2
  exact Nat.even_iff.mpr (by omega)

omit [DecidableEq K] in
/-- The existential hypothesis `hgood` of `theorem1_of_open_inputs_exists` is implied by the
packet-form hypotheses `hshift`, `hclosed`, `hinputs` of `theorem1_of_open_inputs`; so the
existential form is never stronger. -/
theorem exists_good_witness_of_forall (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (G : Matrix ι ι K)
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
      ∀ s : DiskFirstDifference.ShiftWitness G p, Nonempty (OpenInputs G p s (by omega))) :
    ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (OpenInputs G p s (by omega)) ∧
      ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
        PowerSeries.constantCoeff U ≠ 0 →
        ChiralSoftRegular.seriesMetric G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
        (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
          CayleyPoleFactorization.Good G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
        Conf (N - q.2 + 1) (DiskFirstDifference.contracted p s.a b q) := by
  intro N p h6 hNe hc
  obtain ⟨s⟩ := hshift N p h6 hc
  exact ⟨s, hinputs N p h6 hNe hc s, hclosed N p h6 hc s⟩

end

end

end YMEYM.ConditionalAssembly231
