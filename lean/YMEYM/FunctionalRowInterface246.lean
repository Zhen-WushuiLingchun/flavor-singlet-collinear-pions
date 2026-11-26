import YMEYM.FunctionalRowDefs246
import YMEYM.ThreeLetterClosure245

/-!
# 246 (part 3, task AF) — functional-diagonal bridges and the successor assembly `RowInputsFun`

**Interface repair.  This does not close Theorem 1 of the paper, which remains OPEN.  No paper
statement is proved.**

The 2026-09-30 audits showed that the diagonal remainder of 234 `TDomainFactorisation` depends on
the block filling for blocks with at least five letters, so the constant `b` of the 234 row `Prop`s
is replaced by a function `bf : List ℕ → K` (the frozen 246 definitions of
`YMEYM.FunctionalRowDefs246`).  This file is plumbing only:

* AF1 (`rowContractionFun_of_factorisation`): the contracted row `RowContractionFun` from N2(a)
  (`OffDomainRowZero`) and the functional N2(b) (`TDomainFactorisationFun`) — 234 `rowContraction_eq`
  with `bf σ` on the diagonal;
* AF2 (`groupW_zero_of_rows_fun`, `nonCyclicCutVanishing_of_rows_fun`): the D2 bridge with the
  functional rows (234 `groupW_zero_of_rows`, `nonCyclicCutVanishing_of_rows` with `b ↦ bf σ`);
* AF3 (`groupW_eq_lower_fun`, `cut_value_eq_lower_fun`, `cyclicCutResidueIdentity_of_rows_fun`,
  `..._start_zero`): the H bridge with `bf` upstairs and one scalar `bbar` downstairs (234
  `groupW_eq_lower`, `cut_value_eq_lower`, `cyclicCutResidueIdentity_of_rows`);
* AF4 (`tDomainFactorisationFun_const`, `hardCutRowZeroFun_const`, `cyclicCutRowFun_const`): the old
  constant-diagonal `Prop`s are the functional ones at `bf = fun _ => b` (definitional);
* AF5 (`RowInputsFun`, `rowInputsFun_of_five`, `openInputs_of_rowInputsFun`,
  `theorem1_of_row_inputs_fun_exists`, `theorem1StatementOf_row_inputs_fun_exists`): the successor of
  245 `RowInputsFive` with the functional D2/H row fields, and the conditional assembly re-threaded
  through 231 `OpenInputs` (239 and 244 take their constant-diagonal structures as a whole).

Interface successor; every field of `RowInputsFun` other than `Dp`, `hDp` is an open obligation;
nothing here inhabits it; Theorem 1 remains OPEN.  The only new structure is `RowInputsFun`; no new
`Prop`.  Author-side development, not accepted.
-/

set_option autoImplicit false

namespace YMEYM.FunctionalRowInterface246

noncomputable section

open scoped Polynomial

/-! ### A. AF1 — the contracted row from N2(a) and the functional N2(b) -/

section

open DiskKernelRows HardCutResidueFormula229 HardCutRowReduction234 FunctionalRowDefs246
open DiskActualPeriodSpecialization (actualPeriod)

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AF1.**  Under N2(a) (`OffDomainRowZero`) and the functional N2(b) (`TDomainFactorisationFun`
with diagonal function `bf`) at the contracted word `c`, the `K₁`-weighted period contraction of
the group `c` is `Σ_{c'} per_low(c', c) · A1_{c'} + Σ_σ bf(σ) · K₁(col c σ)`, i.e.
`RowContractionFun`.  Same proof as 234 `rowContraction_eq` with `bf σ` in place of `b`. -/
theorem rowContractionFun_of_factorisation (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (bf : List ℕ → K) (c : List ℕ × List ℕ)
    (hn4 : 4 ≤ n) (hT : T ≠ []) (hc : c ∈ cwords n T)
    (hoff : OffDomainRowZero G q Q n T c) (hfac : TDomainFactorisationFun G q Q n T bf c) :
    RowContractionFun G q Q n T bf c := by
  unfold RowContractionFun
  have hoffcol : ∀ t ∈ columns n, t ∉ blockCols n T →
      K1row n (s0 G q Q n) t *
        ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) t (col c τ) *
          CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) = 0 := by
    intro t ht hnot
    by_cases h0 : K1row n (s0 G q Q n) t = 0
    · rw [h0, zero_mul]
    · rw [hoff t ht h0 (not_block_of_not_mem ht hnot), mul_zero]
  have hterm : ∀ c' ∈ cwords n T, ∀ σ ∈ blockPerms n T c',
      K1row n (s0 G q Q n) (col c' σ) *
        ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) (col c' σ) (col c τ) *
          CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) =
      perLow G q Q n T c' c * (K1row n (s0 G q Q n) (col c' σ) *
          CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n))) +
        (if c' = c then bf σ else 0) * K1row n (s0 G q Q n) (col c' σ) := by
    intro c' hc' σ hσ
    by_cases h0 : K1row n (s0 G q Q n) (col c' σ) = 0
    · rw [h0]
      ring
    · rw [hfac c' hc' σ hσ h0]
      ring
  rw [sum_columns_eq_sum_blockCols n T _ hoffcol, sum_blockCols n T hn4 hT,
    Finset.sum_congr rfl fun c' hc' => Finset.sum_congr rfl (hterm c' hc')]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hdiag : ∀ c' ∈ cwords n T,
      ∑ σ ∈ blockPerms n T c', (if c' = c then bf σ else 0) * K1row n (s0 G q Q n) (col c' σ) =
        if c' = c then ∑ σ ∈ blockPerms n T c, bf σ * K1row n (s0 G q Q n) (col c σ) else 0 := by
    intro c' _
    by_cases h : c' = c
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' (cwords n T) c]
  simp only [hc, ↓reduceIte]

/-! ### B. AF2 — the D2 bridge with the functional rows -/

/-- **AF2, group vanishing.**  The contracted row (`RowContractionFun`), N3 on every contracted
word and the functional N4 (`HardCutRowZeroFun`, same `bf`) at `c` give `G_c = 0`
(234 `groupW_zero_of_rows` with `b ↦ bf σ`). -/
theorem groupW_zero_of_rows_fun (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (bf : List ℕ → K) (c : List ℕ × List ℕ)
    (hrow : RowContractionFun G q Q n T bf c)
    (hlead : ∀ c' ∈ cwords n T, HardLeadingRowZero G q Q n T c')
    (hcut : HardCutRowZeroFun G q Q n T bf c) :
    groupW n (s0 G q Q n) (actualPeriod K n (s0 G q Q n)) (Matrix.toBilin' G) (k0 q Q n) T c =
      0 := by
  unfold RowContractionFun at hrow
  rw [groupW_eq, hrow]
  have hA1 : ∑ c' ∈ cwords n T, perLow G q Q n T c' c *
      ∑ σ ∈ blockPerms n T c', K1row n (s0 G q Q n) (col c' σ) *
        CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) = 0 := by
    refine Finset.sum_eq_zero fun c' hc' => ?_
    have h := hlead c' hc'
    unfold HardLeadingRowZero at h
    rw [h, mul_zero]
  rw [hA1, zero_add]
  have hsplit : ∑ σ ∈ blockPerms n T c,
      (6 * K3row n (s0 G q Q n) (col c σ) *
          CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
        bf σ * K1row n (s0 G q Q n) (col c σ)) =
      6 * ∑ σ ∈ blockPerms n T c, K3row n (s0 G q Q n) (col c σ) *
          CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
        ∑ σ ∈ blockPerms n T c, bf σ * K1row n (s0 G q Q n) (col c σ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  unfold HardCutRowZeroFun at hcut
  rw [hsplit] at hcut
  linear_combination (1 / 3 : K) * hcut

/-- **AF2 (the D2 bridge, functional form).**  If on every contracted word `c` N3 holds and, for
some diagonal function `bf` (which may depend on `c`), the contracted row and the functional N4
hold, then 229's `NonCyclicCutVanishing` holds (234 `nonCyclicCutVanishing_of_rows` with the
functional rows). -/
theorem nonCyclicCutVanishing_of_rows_fun (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (hn4 : 4 ≤ n) (hT : T ≠ [])
    (h : ∀ c ∈ cwords n T, HardLeadingRowZero G q Q n T c ∧
      ∃ bf : List ℕ → K, RowContractionFun G q Q n T bf c ∧ HardCutRowZeroFun G q Q n T bf c) :
    NonCyclicCutVanishing G q Q n T := by
  unfold NonCyclicCutVanishing
  rw [cut_value_eq_neg_sum_groups G q Q n T hn4 hT, Finset.sum_eq_zero, neg_zero]
  intro c hc
  obtain ⟨-, bf, hrow, hcut⟩ := h c hc
  rw [groupW_zero_of_rows_fun G q Q n T bf c hrow (fun c' hc' => (h c' hc').1) hcut, mul_zero]

/-! ### C. AF3 — the H bridge with `bf` upstairs and one scalar `bbar` downstairs -/

/-- **AF3, cyclic group identity.**  The contracted row, the cyclic leading row on every contracted
word and the functional cyclic cut row at `c` give
`G_c = numer(T) · W_low(low c) + (bbar/3) · K₁_low(low c)` (234 `groupW_eq_lower` with `b ↦ bf σ`
upstairs and `b ↦ bbar` downstairs). -/
theorem groupW_eq_lower_fun (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (bf : List ℕ → K) (bbar : K)
    (c : List ℕ × List ℕ) (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hrow : RowContractionFun G q Q n T bf c)
    (hlead : ∀ c' ∈ cwords n T, CyclicLeadingRow G q Q n T c')
    (hcut : CyclicCutRowFun G q Q n T bf bbar c) :
    groupW n (s0 G q Q n) (actualPeriod K n (s0 G q Q n)) (Matrix.toBilin' G) (k0 q Q n) T c =
      CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
          colWeight (lowerN n T) (sLow G q Q n T)
            (actualPeriod K (lowerN n T) (sLow G q Q n T)) (low n T c) +
        bbar / 3 * K1row (lowerN n T) (sLow G q Q n T) (low n T c) := by
  unfold RowContractionFun at hrow
  rw [groupW_eq, hrow]
  have hre := sum_cwords_low hn4 hT hTnd hTb (fun r => K1row (lowerN n T) (sLow G q Q n T) r *
    actualPeriod K (lowerN n T) (sLow G q Q n T) r (low n T c))
  have hA1 : ∑ c' ∈ cwords n T, perLow G q Q n T c' c *
      ∑ σ ∈ blockPerms n T c', K1row n (s0 G q Q n) (col c' σ) *
        CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) =
      CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
        ((columns (lowerN n T)).map fun r => K1row (lowerN n T) (sLow G q Q n T) r *
          actualPeriod K (lowerN n T) (sLow G q Q n T) r (low n T c)).sum := by
    rw [← hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    have h := hlead c' hc'
    unfold CyclicLeadingRow at h
    rw [h, perLow]
    ring
  rw [hA1]
  have hsplit : ∑ σ ∈ blockPerms n T c,
      (2 * K3row n (s0 G q Q n) (col c σ) *
          CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
        bf σ / 3 * K1row n (s0 G q Q n) (col c σ)) =
      2 * ∑ σ ∈ blockPerms n T c, K3row n (s0 G q Q n) (col c σ) *
          CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
        (1 / 3 : K) * ∑ σ ∈ blockPerms n T c, bf σ * K1row n (s0 G q Q n) (col c σ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  unfold CyclicCutRowFun at hcut
  rw [hsplit] at hcut
  rw [colWeight]
  linear_combination hcut

/-- **AF3, cyclic cut value.**  If on every contracted word the cyclic leading row holds and, for
some diagonal function `bf` (depending on the word), the contracted row and the functional cyclic
cut row with the common lower scalar `bbar` hold, then the explicit cut value is
`− numer(T) · S_low − (bbar/3) · Ord_low` (234 `cut_value_eq_lower` with the functional rows). -/
theorem cut_value_eq_lower_fun (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (bbar : K) (hn4 : 4 ≤ n) (hT : T ≠ [])
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (h : ∀ c ∈ cwords n T, CyclicLeadingRow G q Q n T c ∧
      ∃ bf : List ℕ → K, RowContractionFun G q Q n T bf c ∧
        CyclicCutRowFun G q Q n T bf bbar c) :
    diskSourceCanonical n (s0 G q Q n) (actualPeriod K n (s0 G q Q n))
        (cutColumn (Matrix.toBilin' G) (k0 q Q n) n T) =
      -CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
          DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
            (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
            (DiskShiftFamily.kOfList (lowerLegs q Q n T)) (ChiralSoftRegular.atZero Q)
            (lowerN n T) -
        bbar / 3 * DiskOrdinary.diskOrdinarySource (Matrix.toBilin' G)
          (DiskShiftFamily.kOfList (lowerLegs q Q n T)) (ChiralSoftRegular.atZero Q)
          (lowerN n T) := by
  rw [cut_value_eq_neg_sum_groups G q Q n T hn4 hT]
  have h1 : ∀ c ∈ cwords n T, cnumer (Matrix.toBilin' G) (k0 q Q n) T c *
      groupW n (s0 G q Q n) (actualPeriod K n (s0 G q Q n)) (Matrix.toBilin' G) (k0 q Q n) T c =
      DiskSource.Cvec (Matrix.toBilin' G) (DiskShiftFamily.kOfList (lowerLegs q Q n T))
          (ChiralSoftRegular.atZero Q) (lowerN n T) (low n T c) *
        (CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
            colWeight (lowerN n T) (sLow G q Q n T)
              (actualPeriod K (lowerN n T) (sLow G q Q n T)) (low n T c) +
          bbar / 3 * K1row (lowerN n T) (sLow G q Q n T) (low n T c)) := by
    intro c hc
    obtain ⟨-, bf, hrow, hcut⟩ := h c hc
    rw [cnumer_eq_Cvec G q Q hn4 hT hTnd hTb hc,
      groupW_eq_lower_fun G q Q n T bf bbar c hn4 hT hTnd hTb hrow (fun c' hc' => (h c' hc').1)
        hcut]
  have hre := sum_cwords_low hn4 hT hTnd hTb (fun r =>
    DiskSource.Cvec (Matrix.toBilin' G) (DiskShiftFamily.kOfList (lowerLegs q Q n T))
          (ChiralSoftRegular.atZero Q) (lowerN n T) r *
        (CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
            colWeight (lowerN n T) (sLow G q Q n T)
              (actualPeriod K (lowerN n T) (sLow G q Q n T)) r +
          bbar / 3 * K1row (lowerN n T) (sLow G q Q n T) r))
  rw [Finset.sum_congr rfl h1, hre,
    list_sum_split (columns (lowerN n T))
      (DiskSource.Cvec (Matrix.toBilin' G) (DiskShiftFamily.kOfList (lowerLegs q Q n T))
        (ChiralSoftRegular.atZero Q) (lowerN n T))
      (colWeight (lowerN n T) (sLow G q Q n T) (actualPeriod K (lowerN n T) (sLow G q Q n T)))
      (K1row (lowerN n T) (sLow G q Q n T))
      (CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n))) (bbar / 3)]
  have hS : DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
      (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
      (DiskShiftFamily.kOfList (lowerLegs q Q n T)) (ChiralSoftRegular.atZero Q) (lowerN n T) =
      diskSourceCanonical (lowerN n T) (sLow G q Q n T)
        (actualPeriod K (lowerN n T) (sLow G q Q n T))
        (DiskSource.Cvec (Matrix.toBilin' G) (DiskShiftFamily.kOfList (lowerLegs q Q n T))
          (ChiralSoftRegular.atZero Q) (lowerN n T)) := rfl
  have hO : DiskOrdinary.diskOrdinarySource (Matrix.toBilin' G)
      (DiskShiftFamily.kOfList (lowerLegs q Q n T)) (ChiralSoftRegular.atZero Q) (lowerN n T) =
      ((columns (lowerN n T)).map fun r => K1row (lowerN n T) (sLow G q Q n T) r *
        DiskSource.Cvec (Matrix.toBilin' G) (DiskShiftFamily.kOfList (lowerLegs q Q n T))
          (ChiralSoftRegular.atZero Q) (lowerN n T) r).sum := rfl
  rw [hS, hO, diskSourceCanonical_eq_sum_W]
  ring

/-- **AF3 (the node H bridge, functional form).**  234 `cyclicCutResidueIdentity_of_rows` with its
four row hypotheses replaced by: on every contracted word of `T₀ = cseg (stdWord n) c₀` the cyclic
leading row holds and, for some diagonal function `bf` (depending on the word), the contracted row
and the functional cyclic cut row with one common lower scalar `bbar` hold.  `LowerOrdinaryZero`,
`LowerCyclicInvariance` and the label binders are 234's verbatim; `bbar` multiplies the lower
ordinary source, which `LowerOrdinaryZero` kills. -/
theorem cyclicCutResidueIdentity_of_rows_fun (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (bbar : K) (hn4 : 4 ≤ n) (hc1 : 1 ≤ c₀.2)
    (hc2 : c₀.2 ≤ n - 2)
    (h : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      CyclicLeadingRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) c ∧
        ∃ bf : List ℕ → K,
          RowContractionFun G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) bf c ∧
            CyclicCutRowFun G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) bf bbar c)
    (hord : LowerOrdinaryZero G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀))
    (hinv : LowerCyclicInvariance G q Q n c₀) :
    CyclicCutResidueIdentity G q Q n c₀ := by
  obtain ⟨hT, hTnd, hTb, -⟩ := cseg_facts n c₀ hc1 hc2
  unfold CyclicCutResidueIdentity
  rw [cut_value_eq_lower_fun G q Q n _ bbar hn4 hT hTnd hTb h]
  unfold LowerOrdinaryZero at hord
  unfold LowerCyclicInvariance at hinv
  rw [hord, hinv]
  ring

/-- **AF3 at start `0`.**  For `c₀.1 = 0` the lower cyclic invariance is 234
`lowerCyclicInvariance_of_start_zero`, so node H reduces to the functional cyclic rows and the lower
ordinary zero (234 `cyclicCutResidueIdentity_of_rows_start_zero`, functional form). -/
theorem cyclicCutResidueIdentity_of_rows_fun_start_zero (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (bbar : K)
    (hn4 : 4 ≤ n) (h0 : c₀.1 = 0) (hc1 : 1 ≤ c₀.2) (hc2 : c₀.2 ≤ n - 2)
    (h : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      CyclicLeadingRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) c ∧
        ∃ bf : List ℕ → K,
          RowContractionFun G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) bf c ∧
            CyclicCutRowFun G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) bf bbar c)
    (hord : LowerOrdinaryZero G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) :
    CyclicCutResidueIdentity G q Q n c₀ :=
  cyclicCutResidueIdentity_of_rows_fun G q Q n c₀ bbar hn4 hc1 hc2 h hord
    (lowerCyclicInvariance_of_start_zero G q Q n c₀ hn4 h0 hc1 hc2)

/-! ### D. AF4 — the constant-diagonal `Prop`s are the functional ones at a constant function -/

/-- **AF4 (N2(b)).**  `TDomainFactorisationFun … (fun _ => b) c` is 234 `TDomainFactorisation … b c`
(definitional). -/
theorem tDomainFactorisationFun_const (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b : K) (c : List ℕ × List ℕ) :
    TDomainFactorisationFun G q Q n T (fun _ => b) c ↔ TDomainFactorisation G q Q n T b c :=
  Iff.rfl

omit [CharZero K] in
/-- **AF4 (N4).**  `HardCutRowZeroFun … (fun _ => b) c` is 234 `HardCutRowZero … b c`
(definitional). -/
theorem hardCutRowZeroFun_const (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b : K) (c : List ℕ × List ℕ) :
    HardCutRowZeroFun G q Q n T (fun _ => b) c ↔ HardCutRowZero G q Q n T b c :=
  Iff.rfl

omit [CharZero K] in
/-- **AF4 (cyclic N4).**  `CyclicCutRowFun … (fun _ => b) b c` is 234 `CyclicCutRow … b c`
(definitional). -/
theorem cyclicCutRowFun_const (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b : K) (c : List ℕ × List ℕ) :
    CyclicCutRowFun G q Q n T (fun _ => b) b c ↔ CyclicCutRow G q Q n T b c :=
  Iff.rfl

/-- The functional D2 row body from N2(a), the functional N2(b), N3 and the functional N4 with one
diagonal function `bf` for the block (AF1 on every contracted word). -/
theorem rows_fun_of_factorisation (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (bf : List ℕ → K) (hn4 : 4 ≤ n) (hT : T ≠ [])
    (h : ∀ c ∈ cwords n T, OffDomainRowZero G q Q n T c ∧ TDomainFactorisationFun G q Q n T bf c ∧
      HardLeadingRowZero G q Q n T c ∧ HardCutRowZeroFun G q Q n T bf c) :
    ∀ c ∈ cwords n T, HardLeadingRowZero G q Q n T c ∧
      ∃ bf' : List ℕ → K, RowContractionFun G q Q n T bf' c ∧ HardCutRowZeroFun G q Q n T bf' c :=
  fun c hc => ⟨(h c hc).2.2.1, bf,
    rowContractionFun_of_factorisation G q Q n T bf c hn4 hT hc (h c hc).1 (h c hc).2.1,
    (h c hc).2.2.2⟩

/-- The functional H row body from N2(a), the functional N2(b), the cyclic leading row and the
functional cyclic cut row with one diagonal function `bf` and one lower scalar `bbar` (AF1 on every
contracted word). -/
theorem cyclic_rows_fun_of_factorisation (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (bf : List ℕ → K) (bbar : K) (hn4 : 4 ≤ n)
    (hT : T ≠ [])
    (h : ∀ c ∈ cwords n T, OffDomainRowZero G q Q n T c ∧ TDomainFactorisationFun G q Q n T bf c ∧
      CyclicLeadingRow G q Q n T c ∧ CyclicCutRowFun G q Q n T bf bbar c) :
    ∀ c ∈ cwords n T, CyclicLeadingRow G q Q n T c ∧
      ∃ bf' : List ℕ → K, RowContractionFun G q Q n T bf' c ∧
        CyclicCutRowFun G q Q n T bf' bbar c :=
  fun c hc => ⟨(h c hc).2.2.1, bf,
    rowContractionFun_of_factorisation G q Q n T bf c hn4 hT hc (h c hc).1 (h c hc).2.1,
    (h c hc).2.2.2⟩

/-- **AF4, D2 rows: old ⇒ new.**  The 234 D2 row conjunction with one constant `b` gives the
functional D2 row body (with `bf = fun _ => b`). -/
theorem rows_fun_of_rows (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b : K) (hn4 : 4 ≤ n) (hT : T ≠ [])
    (h : ∀ c ∈ cwords n T, OffDomainRowZero G q Q n T c ∧ TDomainFactorisation G q Q n T b c ∧
      HardLeadingRowZero G q Q n T c ∧ HardCutRowZero G q Q n T b c) :
    ∀ c ∈ cwords n T, HardLeadingRowZero G q Q n T c ∧
      ∃ bf : List ℕ → K, RowContractionFun G q Q n T bf c ∧ HardCutRowZeroFun G q Q n T bf c :=
  rows_fun_of_factorisation G q Q n T (fun _ => b) hn4 hT fun c hc =>
    ⟨(h c hc).1, (tDomainFactorisationFun_const G q Q n T b c).mpr (h c hc).2.1, (h c hc).2.2.1,
      (hardCutRowZeroFun_const G q Q n T b c).mpr (h c hc).2.2.2⟩

/-- **AF4, H rows: old ⇒ new.**  The 234 cyclic row conjunction with one constant `b` gives the
functional H row body (with `bf = fun _ => b` and `bbar = b`). -/
theorem cyclic_rows_fun_of_rows (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b : K) (hn4 : 4 ≤ n) (hT : T ≠ [])
    (h : ∀ c ∈ cwords n T, OffDomainRowZero G q Q n T c ∧ TDomainFactorisation G q Q n T b c ∧
      CyclicLeadingRow G q Q n T c ∧ CyclicCutRow G q Q n T b c) :
    ∀ c ∈ cwords n T, CyclicLeadingRow G q Q n T c ∧
      ∃ bf : List ℕ → K, RowContractionFun G q Q n T bf c ∧ CyclicCutRowFun G q Q n T bf b c :=
  cyclic_rows_fun_of_factorisation G q Q n T (fun _ => b) b hn4 hT fun c hc =>
    ⟨(h c hc).1, (tDomainFactorisationFun_const G q Q n T b c).mpr (h c hc).2.1, (h c hc).2.2.1,
      (cyclicCutRowFun_const G q Q n T b c).mpr (h c hc).2.2.2⟩

/-! ### D'. Interface transparency: with `∃ bf` per contracted word, the functional row bodies
constrain one scalar per word

For a free `bf`, `RowContractionFun`, `HardCutRowZeroFun` and `CyclicCutRowFun` see `bf` only through
`Σ_σ bf(σ) · K₁(col c σ)`.  If some filling `σ₀` of `c` has `K₁(col c σ₀) ≠ 0`, that scalar can be
chosen freely, so the functional row bodies of `RowInputsFun` (with `∃ bf` inside `∀ c`) are
equivalent to the group identities that AF2/AF3 derive from them.  The converses below make this
explicit; they do not prove any open input. -/

/-- **Transparency (D2).**  Converse of `groupW_zero_of_rows_fun`: under N3 on every contracted word
and one filling `σ₀` of `c` with `K₁(col c σ₀) ≠ 0`, the group vanishing `G_c = 0` gives some `bf`
with the contracted row and the functional N4 at `c`. -/
theorem exists_rows_fun_of_groupW_zero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (c : List ℕ × List ℕ) (σ₀ : List ℕ)
    (hσ₀ : σ₀ ∈ blockPerms n T c) (hK : K1row n (s0 G q Q n) (col c σ₀) ≠ 0)
    (hlead : ∀ c' ∈ cwords n T, HardLeadingRowZero G q Q n T c')
    (hG : groupW n (s0 G q Q n) (actualPeriod K n (s0 G q Q n)) (Matrix.toBilin' G) (k0 q Q n)
      T c = 0) :
    ∃ bf : List ℕ → K, RowContractionFun G q Q n T bf c ∧ HardCutRowZeroFun G q Q n T bf c := by
  have hA1 : ∑ c' ∈ cwords n T, perLow G q Q n T c' c *
      ∑ σ ∈ blockPerms n T c', K1row n (s0 G q Q n) (col c' σ) *
        CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) = 0 := by
    refine Finset.sum_eq_zero fun c' hc' => ?_
    have h := hlead c' hc'
    unfold HardLeadingRowZero at h
    rw [h, mul_zero]
  obtain ⟨bf, hbf⟩ : ∃ bf : List ℕ → K,
      ∑ σ ∈ blockPerms n T c, bf σ * K1row n (s0 G q Q n) (col c σ) =
        ((columns n).map fun r => K1row n (s0 G q Q n) r *
          ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) r (col c τ) *
            CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum := by
    refine ⟨fun σ => if σ = σ₀ then ((columns n).map fun r => K1row n (s0 G q Q n) r *
        ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) r (col c τ) *
          CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum /
        K1row n (s0 G q Q n) (col c σ₀) else 0, ?_⟩
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (blockPerms n T c) σ₀]
    simp only [hσ₀, ↓reduceIte]
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hK, mul_one]
  refine ⟨bf, ?_, ?_⟩
  · unfold RowContractionFun
    rw [hbf, hA1, zero_add]
  · unfold HardCutRowZeroFun
    rw [groupW_eq] at hG
    have hsplit : ∑ σ ∈ blockPerms n T c,
        (6 * K3row n (s0 G q Q n) (col c σ) *
            CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
          bf σ * K1row n (s0 G q Q n) (col c σ)) =
        6 * ∑ σ ∈ blockPerms n T c, K3row n (s0 G q Q n) (col c σ) *
            CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
          ∑ σ ∈ blockPerms n T c, bf σ * K1row n (s0 G q Q n) (col c σ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    rw [hsplit, hbf]
    linear_combination 3 * hG

/-- **Transparency (H).**  Converse of `groupW_eq_lower_fun`: under the cyclic leading row on every
contracted word and one filling `σ₀` of `c` with `K₁(col c σ₀) ≠ 0`, the cyclic group identity
`G_c = numer(T) · W_low(low c) + (bbar/3) · K₁_low(low c)` gives some `bf` with the contracted row
and the functional cyclic cut row (lower scalar `bbar`) at `c`. -/
theorem exists_cyclic_rows_fun_of_groupW_eq (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (bbar : K) (c : List ℕ × List ℕ)
    (σ₀ : List ℕ) (hσ₀ : σ₀ ∈ blockPerms n T c) (hK : K1row n (s0 G q Q n) (col c σ₀) ≠ 0)
    (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hlead : ∀ c' ∈ cwords n T, CyclicLeadingRow G q Q n T c')
    (hG : groupW n (s0 G q Q n) (actualPeriod K n (s0 G q Q n)) (Matrix.toBilin' G) (k0 q Q n)
        T c =
      CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
          colWeight (lowerN n T) (sLow G q Q n T)
            (actualPeriod K (lowerN n T) (sLow G q Q n T)) (low n T c) +
        bbar / 3 * K1row (lowerN n T) (sLow G q Q n T) (low n T c)) :
    ∃ bf : List ℕ → K, RowContractionFun G q Q n T bf c ∧
      CyclicCutRowFun G q Q n T bf bbar c := by
  have hre := sum_cwords_low hn4 hT hTnd hTb (fun r => K1row (lowerN n T) (sLow G q Q n T) r *
    actualPeriod K (lowerN n T) (sLow G q Q n T) r (low n T c))
  have hA1 : ∑ c' ∈ cwords n T, perLow G q Q n T c' c *
      ∑ σ ∈ blockPerms n T c', K1row n (s0 G q Q n) (col c' σ) *
        CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) =
      CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
        ((columns (lowerN n T)).map fun r => K1row (lowerN n T) (sLow G q Q n T) r *
          actualPeriod K (lowerN n T) (sLow G q Q n T) r (low n T c)).sum := by
    rw [← hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    have h := hlead c' hc'
    unfold CyclicLeadingRow at h
    rw [h, perLow]
    ring
  obtain ⟨bf, hbf⟩ : ∃ bf : List ℕ → K,
      ∑ σ ∈ blockPerms n T c, bf σ * K1row n (s0 G q Q n) (col c σ) =
        ((columns n).map fun r => K1row n (s0 G q Q n) r *
          ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) r (col c τ) *
            CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum -
        ∑ c' ∈ cwords n T, perLow G q Q n T c' c *
          ∑ σ ∈ blockPerms n T c', K1row n (s0 G q Q n) (col c' σ) *
            CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) := by
    refine ⟨fun σ => if σ = σ₀ then (((columns n).map fun r => K1row n (s0 G q Q n) r *
        ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) r (col c τ) *
          CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum -
        ∑ c' ∈ cwords n T, perLow G q Q n T c' c *
          ∑ σ ∈ blockPerms n T c', K1row n (s0 G q Q n) (col c' σ) *
            CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n))) /
        K1row n (s0 G q Q n) (col c σ₀) else 0, ?_⟩
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (blockPerms n T c) σ₀]
    simp only [hσ₀, ↓reduceIte]
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hK, mul_one]
  refine ⟨bf, ?_, ?_⟩
  · unfold RowContractionFun
    rw [hbf]
    ring
  · unfold CyclicCutRowFun
    rw [groupW_eq, colWeight] at hG
    have hsplit : ∑ σ ∈ blockPerms n T c,
        (2 * K3row n (s0 G q Q n) (col c σ) *
            CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
          bf σ / 3 * K1row n (s0 G q Q n) (col c σ)) =
        2 * ∑ σ ∈ blockPerms n T c, K3row n (s0 G q Q n) (col c σ) *
            CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
          (1 / 3 : K) * ∑ σ ∈ blockPerms n T c, bf σ * K1row n (s0 G q Q n) (col c σ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    rw [hsplit, hbf, hA1]
    linear_combination hG

end

/-! ### E. AF5 — the D2 and H bridges at one root of the 031 shift (functional rows) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **D2 bridge at one spurious root, functional rows.**  239 `hD2_at_of_rows` with its row
hypothesis replaced by the functional D2 row body (N3 and, per contracted word, some `bf` with the
contracted row and the functional N4), through `nonCyclicCutVanishing_of_rows_fun`.  *Conditional*;
not a proof of node D2.  Theorem 1 of the paper remains open. -/
theorem hD2_at_of_rows_fun (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hNe : Even N)
    (hsepb : ShiftRootClassification230.RootSeparated G p a b)
    (hsimpb : ShiftRootClassification230.SimpleChannelRoots G p a b)
    (T : Finset ℕ) (hT : ShiftRootClassification230.SpuriousClass N T)
    (hm : ShiftRootClassification230.hardMass G p a b T = 0)
    (L : List ℕ) (hLnd : L.Nodup) (hLT : L.toFinset = T)
    (hrows : ∀ c ∈ HardCutRowReduction234.cwords (N + 2) L,
      HardCutRowReduction234.HardLeadingRowZero G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L c ∧
        ∃ bf : List ℕ → K,
          FunctionalRowDefs246.RowContractionFun G
              (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2) L bf c ∧
            FunctionalRowDefs246.HardCutRowZeroFun G
              (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2) L bf c) :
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
  have hvan := nonCyclicCutVanishing_of_rows_fun G
    (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
    (SourceShiftSoft.shiftSeries p a b none) (N + 2) L (by omega) hLne hrows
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

/-- **H bridge at one cyclic interval, functional rows.**  239 `hid_at_of_rows` with its row
hypothesis replaced by the functional H row body (cyclic leading row and, per contracted word, some
`bf` with the contracted row and the functional cyclic cut row, one lower scalar `bbar`), through
`cyclicCutResidueIdentity_of_rows_fun(_start_zero)`.  `hord`, `hinv` are 239's verbatim.
*Conditional*; not a proof of node H.  Theorem 1 of the paper remains open. -/
theorem hid_at_of_rows_fun (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (q : ℕ × ℕ) (hq : q ∈ SourceDenominator.civs N) (bbar : K)
    (hrows : ∀ c ∈ HardCutRowReduction234.cwords (N + 2)
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q),
      HardCutRowReduction234.CyclicLeadingRow G
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2)
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) c ∧
        ∃ bf : List ℕ → K,
          FunctionalRowDefs246.RowContractionFun G
              (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)
              (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bf c ∧
            FunctionalRowDefs246.CyclicCutRowFun G
              (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)
              (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bf bbar c)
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
  · exact cyclicCutResidueIdentity_of_rows_fun_start_zero G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2) q bbar
      (by omega) h0 (by omega) (by omega) hrows hord
  · exact cyclicCutResidueIdentity_of_rows_fun G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2) q bbar
      (by omega) (by omega) (by omega) hrows hord (hinv h0)

end

/-! ### F. AF5 — `RowInputsFun`, the successor of 245 `RowInputsFive` -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AF5: the row-level open inputs at one 031 witness, functional diagonal.**  245
`ThreeLetterClosure245.RowInputsFive` verbatim (binders, fields and the docstrings of the unchanged
fields), except the bodies (and docstrings) of the node-D2 field `hrows` (still only for
`5 ≤ T.card`) and of the node-H field `hcyc`: the constant-diagonal 234 row conjunctions are
replaced by the functional row bodies of 246 (N3 resp. the cyclic leading row, and per contracted
word some diagonal function `bf` with `RowContractionFun` and `HardCutRowZeroFun` resp.
`CyclicCutRowFun`; for node H one lower scalar `bbar` per channel).  Interface successor; every
field of `RowInputsFun` other than `Dp`, `hDp` is an open obligation; nothing here inhabits it;
Theorem 1 remains OPEN.  The only new structure of this file. -/
structure RowInputsFun (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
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
  /-- Node H (open): the functional 246 cyclic row-level identities and the lower ordinary zero at
  every on-shell cyclic channel (245 `hcyc` with the constant-diagonal 234 row conjunction replaced
  by: on every contracted word, the cyclic leading row and, for some diagonal function `bf`, the
  contracted row `RowContractionFun` and the functional cyclic cut row `CyclicCutRowFun` with one
  lower scalar `bbar` per channel; the `LowerCyclicInvariance` conjunct stays removed, as in 244). -/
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
                (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bf bbar c) ∧
      HardCutRowReduction234.LowerOrdinaryZero G
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)

/-- **AF5: `RowInputsFive → RowInputsFun`** (the old interface implies the new one).  Field copy;
`hrows` and `hcyc` by AF1 + AF4 (`rows_fun_of_rows`, `cyclic_rows_fun_of_rows`, with
`bf = fun _ => bT` and `bbar = bT`); `L ≠ []` from `5 ≤ T.card`, `T₀ ≠ []` from 234 `cseg_facts`.
No field of either structure is proved here. -/
def rowInputsFun_of_five (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N)
    (r : ThreeLetterClosure245.RowInputsFive G p s hN) : RowInputsFun G p s hN where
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
  hrows := fun b hb hsepb T hsp h5 hm => by
    obtain ⟨L, hLnd, hLT, bT, h⟩ := r.hrows b hb hsepb T hsp h5 hm
    have hLne : L ≠ [] := by
      rintro rfl
      rw [← hLT] at h5
      simp at h5
    exact ⟨L, hLnd, hLT, rows_fun_of_rows G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
      (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L bT (by omega) hLne h⟩
  hcyc := fun b hb q hq hm => by
    obtain ⟨bT, h, hord⟩ := r.hcyc b hb q hq hm
    obtain ⟨-, -, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
    obtain ⟨hT, -, -, -⟩ := HardCutRowReduction234.cseg_facts (N + 2) q (by omega) (by omega)
    exact ⟨bT, cyclic_rows_fun_of_rows G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
      (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bT (by omega) hT h, hord⟩

/-- **The removed conjunct from the lower-order induction hypothesis** (local copy of 244
`hinv_of_lower`, which takes a `RowInputsLow` as a whole but uses only its node-I fields
`Dp hDp hD0 hsep hsimp`; here they are read from `r : RowInputsFun`, same proof text through the
public 244 lemmas `cutPremises_of_hardMass`, `lowerCyclicInvariance_of_lower`).
`LowerCyclicInvariance` is derived from the induction hypothesis, not proved as an identity.
Theorem 1 of the paper remains open. -/
theorem hinv_of_lower_fun (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop) (G : Matrix ι ι K)
    {N : ℕ} (p : Option (Fin N) → ι → K) (s : DiskFirstDifference.ShiftWitness G p)
    (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (r : RowInputsFun G p s hN)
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
      Conf (N - q.2 + 1) (InductionThreadedAssembly244.contractedLow p s.a b q)) :
    ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p s.a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
      q.1 ≠ 0 → HardCutRowReduction234.LowerCyclicInvariance G
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) q := by
  intro b hb q hq hm h0
  have hN2 : N % 2 = 0 := Nat.even_iff.mp hNe
  obtain ⟨-, hq2, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
  obtain ⟨U, hU, hcut, hgd⟩ := InductionThreadedAssembly244.cutPremises_of_hardMass G p s hN hNe
    hG hnull r.Dp r.hDp r.hD0 r.hsep r.hsimp b hb q hq hm
  exact InductionThreadedAssembly244.lowerCyclicInvariance_of_lower G p s.a b q hq
    (hih _ _ (by omega) (by omega) (by omega) (hcl b hb q hq U hU hcut hgd))
    (hih _ _ (by omega) (by omega) (by omega) (hclLow b hb q hq h0 U hU hcut hgd))

/-- **AF5: `RowInputsFun` (+ the lower cyclic invariance for `q.1 ≠ 0`) `→` 231 `OpenInputs`.**
*Conditional*.  `hD2` by the case split 245 `three_or_five_le`: three-letter spurious classes by
245 `hD2_three_at_shift` (no row input used), the others by `R.hrows` and `hD2_at_of_rows_fun`;
`hsing` by 235 `hsing_of_witness`; `hid` by `R.hcyc`, `hid_at_of_rows_fun` and `hinv`; the other
fields are copied.  Theorem 1 of the paper remains open. -/
def openInputs_of_rowInputsFun (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (R : RowInputsFun G p s hN)
    (hinv : ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p s.a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
      q.1 ≠ 0 → HardCutRowReduction234.LowerCyclicInvariance G
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) q) :
    ConditionalAssembly231.OpenInputs G p s hN where
  Dp := R.Dp
  hDp := R.hDp
  hD0 := R.hD0
  hDs := R.hDs
  hsep := R.hsep
  hsimp := R.hsimp
  hD2 := fun b hb hsepb T hT hm => by
    rcases ThreeLetterClosure245.three_or_five_le hT with h3 | h5
    · exact ThreeLetterClosure245.hD2_three_at_shift G p s.a hNe hG hnull b hsepb
        (R.hsimp b hb hsepb) T hT h3 hm
    · obtain ⟨L, hLnd, hLT, h⟩ := R.hrows b hb hsepb T hT h5 hm
      exact hD2_at_of_rows_fun G p s.a b hNe hsepb (R.hsimp b hb hsepb) T hT hm L hLnd hLT h
  hlead := R.hlead
  hother := R.hother
  hrest := R.hrest
  hsing := SingletCubicZero235.hsing_of_witness G p s R.Dp hN hNe hG hnull R.hDp R.hD0 R.hsingGen
  hid := fun b hb q hq hm => by
    obtain ⟨bbar, h, hord⟩ := R.hcyc b hb q hq hm
    exact hid_at_of_rows_fun G p s.a b q hq bbar h hord (hinv b hb q hq hm)

variable [DecidableEq K]

/-- **AF5 (`theorem1_of_row_inputs_fun_exists`, conditional).**  245
`theorem1_of_row_inputs_five_exists` with `RowInputsFive` replaced by `RowInputsFun` in `hgood`;
`Conf`, `G`, `hG`, `hconf` and both closure clauses are exactly 245's (= 244's).  Proof: strong
induction on `N` as in 244 `theorem1_of_row_inputs_low_exists`, applying 231
`theorem1_of_open_inputs_exists` to the class 244 `confLower Conf G` with the open inputs
`openInputs_of_rowInputsFun` (the lower cyclic invariance from `hinv_of_lower_fun`).
*Conditional*; **this does not close Theorem 1 of the paper, which remains open.** -/
theorem theorem1_of_row_inputs_fun_exists (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputsFun G p s (by omega)) ∧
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
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p hN hNe hc
    refine ConditionalAssembly231.theorem1_of_open_inputs_exists
      (InductionThreadedAssembly244.confLower Conf G) G hG
      (fun M pM h => hconf M pM h.1) ?_ N p hN hNe
      ⟨hc, fun N' p' hlt h4 he hc' => ih N' hlt p' h4 he hc'⟩
    intro M pM h6 hMe hcM
    obtain ⟨hcM, hih⟩ := hcM
    obtain ⟨s, ⟨r⟩, hcl, hclLow⟩ := hgood M pM h6 hMe hcM
    refine ⟨s, ⟨openInputs_of_rowInputsFun G pM s _ hMe hG (hconf M pM hcM).1 r
      (hinv_of_lower_fun Conf G pM s _ hMe hG (hconf M pM hcM).1 r hih hcl hclLow)⟩, ?_⟩
    intro b hb q hq U hU hcut hgd
    obtain ⟨-, -, hq3, -⟩ := SourceDenominator.mem_civs.mp hq
    exact ⟨hcl b hb q hq U hU hcut hgd,
      fun N' p' hlt h4 he hc' => hih N' p' (by omega) h4 he hc'⟩

/-- **AF5 in the `029` shape of `DiskSource.Theorem1StatementOf`** (as 245
`theorem1StatementOf_row_inputs_five_exists`).  *Conditional*; Theorem 1 of the paper remains
open. -/
theorem theorem1StatementOf_row_inputs_fun_exists
    (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop) (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputsFun G p s (by omega)) ∧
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
  have h := theorem1_of_row_inputs_fun_exists Conf G hG hconf hgood N p hN hNe hc
  rw [DiskShiftFamily.range_map_kOf, ← h]
  rfl

end

end

end YMEYM.FunctionalRowInterface246
