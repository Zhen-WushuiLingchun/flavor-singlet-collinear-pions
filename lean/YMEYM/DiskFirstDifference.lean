import YMEYM.SourceShiftResidue
import YMEYM.DiskShiftFamily
import YMEYM.ShiftDataAlgebra

/-!
# Theorem 1 on a configuration class, from the actual disk and local families

This module runs the frozen strong induction `YMEYM.all_multiplicity_uniqueness` on the **actual**
amplitude families

* local side `A = ChiralAction.treeSum (Matrix.toBilin' G) (p none) ((hardWord N).map p)`, the
  frozen chiral source of the `028` label dictionary `Option (Fin N)`, and
* disk side `B = DiskShiftFamily.diskAt F G p`, the actual `029/030` disk source evaluated on the
  polynomial period family `F`,

with the `ShiftData` of the induction being the **actual difference** of the two numerators on the
**actual conserved shift** carried by a `ShiftWitness`.

## Claim boundary (read before quoting this file)

`theorem1_of_disk_inputs` is **not** a proof of Theorem 1.  It reduces Theorem 1, on a class
`Conf` of configurations, to exactly three groups of inputs, and nothing else:

1. `hshift` — the class carries a good conserved shift at every even `N ≥ 6`.  This is the paper's
   generic-kinematics choice (four-dimensional, and a genericity statement about the momenta,
   the shift coefficients and the channel norms, packaged literally as `ShiftWitness`);
2. `hclosed` — the class is closed under contraction at a channel root, i.e. the contracted
   configuration of a cut is again in the class;
3. `hdisk` — the disk-side obligations `DiskShiftFamily.DiskShiftInputs`: locality of the shifted
   disk numerator over the physical channel product, the degree count, the pion Adler zeros, the
   third-order singlet zero and the sewing residues.

The local side is fully discharged by the frozen `YMEYM.SourceShiftData` and by B1a
(`YMEYM.SourceShiftResidue`), and the six-input seed is the proved
`YMEYM.DiskShiftFamily.seed_six`.  No hypothesis on a *value*, *degree*, *residue* or *regularity*
of the disk source or of the local tree sum is added anywhere: `hG`, `hconf` and the fields of
`ShiftWitness` speak only about the metric, the momenta, the shift coefficients, the channel
polynomial and the channel norms at the stated points.

The three-state zeros of `YMEYM.ShiftDataAlgebra` (`treeSum_two`, `diskSource_three_state_zero`)
are **not** needed by this induction: `SourceDenominator.civs N` contains only intervals of length
at most `N - 3`, so every contracted configuration retains at least four pions (`2 ≤ j` in the
strong induction), and the induction never descends below the `N = 4` seed.

## Contents

* `ShiftWitness` — the conserved-shift record: literally the hypotheses of the frozen
  `SourceShiftData.exists_localShiftData` and of B1a, minus the four (`hw`, `hsing`, `hnull`,
  `hcover`) that the `hardWord` lemmas and the configuration class supply.
* `chan_card_of_lead` — a bridge lemma proved here: cyclic leading regularity of the shifted word
  forces `chan.card = 2 * (civs |w|).card`, which is what converts the disk-side degree count
  `DiskShiftInputs.hdeg` into the degree bound required by `YMEYM.ShiftData.sub`.
* `contracted` and its dictionaries (`contracted_none`, `map_hardWord_contracted`,
  `kOf_contracted`, `diskAt_contracted`).
* `differenceData` and its four properties.
* `theorem1_of_disk_inputs` and the `029`-shaped corollary `theorem1StatementOf_shape`.
-/

set_option autoImplicit false

namespace YMEYM.DiskFirstDifference

open scoped Polynomial

noncomputable section

/-! ### A. The conserved-shift witness -/

section Witness

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **All `028` hypotheses of the conserved shift in one record, kinematic data only.**

These are literally the hypotheses of the frozen `SourceShiftData.exists_localShiftData` and of
B1a's residue theorems, with `w := DiskShiftFamily.hardWord N` and `singlet := none`, minus `hw`,
`hsing` (supplied by `DiskShiftFamily.hardWord_nodup` and
`DiskShiftFamily.none_not_mem_hardWord`), and minus `hnull`, `hcover` (supplied by the
configuration class and by `DiskShiftFamily.cover`).

Every field is a statement about the momenta `p`, the shift coefficients `a`, the channel
polynomial of the shifted word, or channel norms at the stated points.  No field is a statement
about the value, the degree, the residues or the regularity of the local tree sum or of the disk
source. -/
structure ShiftWitness (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K) where
  /-- The conserved shift coefficients. -/
  a : Option (Fin N) → K
  /-- The polynomial numerator of the shifted local source. -/
  num : Polynomial K
  /-- The channel polynomial of the shifted hard word. -/
  cpoly : Polynomial K
  /-- The leading constant of the channel polynomial. -/
  c : K
  /-- The channel root set. -/
  chan : Finset K
  hnum : algebraMap (Polynomial K) (RatFunc K) num =
    SourceShiftNumerator.Az p a G none (DiskShiftFamily.hardWord N) *
      SourceDenominator.cden (CayleyDegree.metric G)
        ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a))
  hcp : algebraMap (Polynomial K) (RatFunc K) cpoly =
    SourceDenominator.cden (CayleyDegree.metric G)
      ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a))
  hc0 : c ≠ 0
  hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b)
  ha0 : ∀ i, a i ≠ 0
  hainj : Function.Injective a
  hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0
  hsoft : ∀ i ∈ DiskShiftFamily.hardWord N, (a i)⁻¹ ∉ chan
  hsoftφ : (a none)⁻¹ ∉ chan
  hr0 : ChiralSoftRegular.CyclicRegularChannels G
    ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (0 : K)))
  hlead : ChiralDegree.CyclicLeadingRegular G
    ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a))
  hrp : ∀ i ∈ DiskShiftFamily.hardWord N, ChiralSoftRegular.CyclicRegularChannels G
    ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a i)⁻¹))
  hrφ : ChiralSoftRegular.CyclicRegularChannels G
    ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a none)⁻¹))

end Witness

/-! ### B. The channel count of the shifted word

`DiskShiftFamily.DiskShiftInputs.hdeg` bounds the disk numerator by `8 + 2 * |civs N|`, while
`YMEYM.ShiftData.sub` needs a bound by `chan.card + 8`.  The two agree because cyclic leading
regularity of the shifted word (`ShiftWitness.hlead`, a condition on channel norms of the momenta)
forces every cyclic interval propagator to have degree exactly two. -/

section Count

variable {K : Type*} [Field K] {I ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every cyclic positional interval factor of the shifted word has degree exactly two, by cyclic
leading regularity. -/
theorem cq_natDegree (G : Matrix ι ι K) (p : I → ι → K) (a : I → K) (w : List I)
    (hlead : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a)))
    (q : ℕ × ℕ) (hq : q ∈ SourceDenominator.civs w.length) :
    (SourceShiftResidue.cq G p a w q).natDegree = 2 := by
  obtain ⟨hq1, hq2, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
  have hmaplen : (w.map (ChiralShift.shifted p a)).length = w.length := List.length_map ..
  have hseglen :
      (SourceDenominator.cseg (w.map (ChiralShift.shifted p a)) q).length = q.2 := by
    simp only [SourceDenominator.cseg, List.length_take, List.length_rotate, hmaplen]
    omega
  have hL := hlead q.1 (by rw [hmaplen]; exact hq1)
    (SourceDenominator.cseg (w.map (ChiralShift.shifted p a)) q)
    (List.take_sublist _ _) (by rw [hseglen]; exact hq3)
    (by rw [hseglen, hmaplen]; omega) (by rw [hseglen]; exact Nat.odd_iff.mpr hq2)
  rw [← SourceShiftResidue.cq_spec G p a w q, RatFunc.intDegree_polynomial] at hL
  exact_mod_cast hL

/-- **The channel count.**  Under the splitting hypothesis and cyclic leading regularity, the
number of channel roots is twice the number of cyclic positional intervals. -/
theorem chan_card_of_lead (G : Matrix ι ι K) (p : I → ι → K) (a : I → K) (w : List I)
    (cpoly : Polynomial K) (c : K) (chan : Finset K)
    (hcp : algebraMap (Polynomial K) (RatFunc K) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hlead : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a))) :
    chan.card = 2 * (SourceDenominator.civs w.length).card := by
  have hcq : ∀ q ∈ SourceDenominator.civs w.length,
      (SourceShiftResidue.cq G p a w q).natDegree = 2 := fun q hq =>
    cq_natDegree G p a w hlead q hq
  have hne : ∀ q ∈ SourceDenominator.civs w.length, SourceShiftResidue.cq G p a w q ≠ 0 := by
    intro q hq h
    have h2 := hcq q hq
    rw [h, Polynomial.natDegree_zero] at h2
    exact absurd h2 (by norm_num)
  have hprod : cpoly = ∏ q ∈ SourceDenominator.civs w.length, SourceShiftResidue.cq G p a w q :=
    SourceShiftResidue.cpoly_eq_prod G p a w cpoly hcp
  have hsum : ∑ q ∈ SourceDenominator.civs w.length, (SourceShiftResidue.cq G p a w q).natDegree
      = ∑ _q ∈ SourceDenominator.civs w.length, 2 := Finset.sum_congr rfl hcq
  have hdeg1 : cpoly.natDegree = 2 * (SourceDenominator.civs w.length).card := by
    rw [hprod, Polynomial.natDegree_prod _ _ hne, hsum, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
  have hdeg2 : cpoly.natDegree = chan.card := by
    rw [hsplit, Polynomial.natDegree_C_mul hc0]
    exact channelDenominator_natDegree chan
  rw [← hdeg2, hdeg1]

end Count

/-! ### C. The contracted configuration -/

section Contracted

variable {K : Type*} [Field K] {ι : Type*}

/-- **The contracted configuration at a cut.**  The parent keeps the endpoint value of the shifted
singlet momentum; the hard labels carry the merged pion of the cut interval followed by the
remaining hard momenta, all at the endpoint. -/
def contracted {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) (q : ℕ × ℕ) :
    Option (Fin (N - q.2 + 1)) → ι → K :=
  fun o => o.elim (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none))
    (fun i => (((DiskShiftFamily.Iq p a b q).sum :: DiskShiftFamily.Rq p a b q).map
      ChiralSoftRegular.atZero).getD i 0)

theorem contracted_none {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (q : ℕ × ℕ) :
    contracted p a b q none =
      ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none) := rfl

theorem contractedList_length {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (b : K) (q : ℕ × ℕ) :
    (((DiskShiftFamily.Iq p a b q).sum :: DiskShiftFamily.Rq p a b q).map
        ChiralSoftRegular.atZero).length = N - q.2 + 1 := by
  simp only [List.length_map, List.length_cons, DiskShiftFamily.Rq, List.length_drop,
    List.length_rotate, DiskShiftFamily.length_wS]

/-- A list of the right length is recovered from its `getD` table on `List.finRange`. -/
theorem finRange_map_getD {α : Type*} (L : List α) (d : α) (n : ℕ) (h : L.length = n) :
    (List.finRange n).map (fun i : Fin n => L.getD (i : ℕ) d) = L := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_finRange]
  exact List.getD_eq_getElem _ _ h2

/-- **First dictionary of B1d.2**: the hard word of the contracted configuration is the contracted
word of B1a. -/
theorem map_hardWord_contracted {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (b : K) (q : ℕ × ℕ) :
    (DiskShiftFamily.hardWord (N - q.2 + 1)).map (contracted p a b q) =
      ((DiskShiftFamily.Iq p a b q).sum :: DiskShiftFamily.Rq p a b q).map
        ChiralSoftRegular.atZero := by
  rw [DiskShiftFamily.hardWord, List.map_map]
  exact finRange_map_getD _ 0 _ (contractedList_length p a b q)

/-- **Second dictionary of B1d.2**: the `029` momentum assignment of the contracted configuration
is the one of the contracted word. -/
theorem kOf_contracted {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (q : ℕ × ℕ) :
    DiskShiftFamily.kOf (contracted p a b q) =
      DiskShiftFamily.kOfList (((DiskShiftFamily.Iq p a b q).sum ::
        DiskShiftFamily.Rq p a b q).map ChiralSoftRegular.atZero) := by
  rw [← map_hardWord_contracted, DiskShiftFamily.kOfList_map]

end Contracted

/-! ### D. `rfl` bridges between B1a's and B1b's shifted words -/

section Bridges

variable {K : Type*} [Field K] {ι : Type*} {N : ℕ}

theorem wS_eq (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) :
    SourceShiftResidue.wS p a (DiskShiftFamily.hardWord N) b = DiskShiftFamily.wS p a b := rfl

theorem Iq_eq (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) (q : ℕ × ℕ) :
    SourceShiftResidue.Iq p a (DiskShiftFamily.hardWord N) b q = DiskShiftFamily.Iq p a b q := rfl

theorem Rq_eq (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) (q : ℕ × ℕ) :
    SourceShiftResidue.Rq p a (DiskShiftFamily.hardWord N) b q = DiskShiftFamily.Rq p a b q := rfl

/-- Every letter of the hard word is a hard label. -/
theorem hardWord_get_some (k : Fin (DiskShiftFamily.hardWord N).length) :
    ∃ i : Fin N, (DiskShiftFamily.hardWord N).get k = some i :=
  Option.ne_none_iff_exists'.mp (DiskShiftFamily.mem_hardWord.mp (List.get_mem _ _))

end Bridges

/-! ### E. The difference `ShiftData` of the two actual families -/

section Difference

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq K] in
/-- The undeformed disk source of the contracted configuration, in the exact shape in which it
occurs on the right of `DiskShiftFamily.DiskShiftInputs.hres`. -/
theorem diskAt_contracted (F : DiskShiftFamily.PeriodFamily) (G : Matrix ι ι K) {N : ℕ}
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) (q : ℕ × ℕ) :
    DiskShiftFamily.diskAt F G (contracted p a b q) =
      DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G) (DiskShiftFamily.P2of F K)
        (DiskShiftFamily.kOfList (((DiskShiftFamily.Iq p a b q).sum ::
          DiskShiftFamily.Rq p a b q).map ChiralSoftRegular.atZero))
        (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none)) (N - q.2 + 3) := by
  rw [DiskShiftFamily.diskAt, kOf_contracted, contracted_none]

/-- **B1d.3.  The difference `ShiftData` of the actual families on the actual conserved shift.**

Numerator `C c⁻¹ * numDisk - C c⁻¹ * num`, channels `chan`, soft points the shift points; the
degree bound comes from `DiskShiftInputs.hdeg` together with the channel count
`chan_card_of_lead`, which is itself a consequence of `ShiftWitness.hlead`. -/
def differenceData (F : DiskShiftFamily.PeriodFamily) (G : Matrix ι ι K) {N : ℕ}
    (p : Option (Fin N) → ι → K) (s : ShiftWitness G p)
    (d : DiskShiftFamily.DiskShiftInputs F G p s.a s.c s.chan) : YMEYM.ShiftData K N :=
  ((SourceShiftData.localShiftData G p s.a none (DiskShiftFamily.hardWord N) s.num s.cpoly s.c
      s.chan s.hnum s.hcp s.hc0 s.hsplit DiskShiftFamily.hardWord_nodup
      DiskShiftFamily.none_not_mem_hardWord s.ha0 s.hainj s.hsoft s.hsoftφ s.hr0 s.hlead).sub
    (Polynomial.C s.c⁻¹ * d.numDisk)
    (by
      show (Polynomial.C s.c⁻¹ * d.numDisk).natDegree ≤ s.chan.card + 8
      rw [Polynomial.natDegree_C_mul (inv_ne_zero s.hc0)]
      have hcard : s.chan.card = 2 * (SourceDenominator.civs N).card := by
        have h := chan_card_of_lead G p s.a (DiskShiftFamily.hardWord N) s.cpoly s.c s.chan
          s.hcp s.hc0 s.hsplit s.hlead
        rwa [DiskShiftFamily.length_hardWord] at h
      have hd := d.hdeg
      omega)).reindex DiskShiftFamily.length_hardWord

/-- **The value at the undeformed point is the actual first difference.** -/
theorem differenceData_atZero (F : DiskShiftFamily.PeriodFamily) (G : Matrix ι ι K) {N : ℕ}
    (p : Option (Fin N) → ι → K) (s : ShiftWitness G p)
    (d : DiskShiftFamily.DiskShiftInputs F G p s.a s.c s.chan)
    (hreg : DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none)
      (N + 2)) :
    (differenceData F G p s d).atZero =
      DiskShiftFamily.diskAt F G p -
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((DiskShiftFamily.hardWord N).map p) := by
  rw [differenceData, YMEYM.ShiftData.reindex_atZero, YMEYM.ShiftData.sub_atZero,
    SourceShiftData.localShiftData_atZero]
  congr 1
  exact DiskShiftFamily.diskAz_atZero F G p s.a d.numDisk s.cpoly s.c s.chan s.hc0 d.hrep s.hcp
    s.hsplit s.hr0 hreg

/-- **The pion Adler zeros of the difference.** -/
theorem differenceData_pionSoft (F : DiskShiftFamily.PeriodFamily) (G : Matrix ι ι K) {N : ℕ}
    (p : Option (Fin N) → ι → K) (s : ShiftWitness G p)
    (d : DiskShiftFamily.DiskShiftInputs F G p s.a s.c s.chan)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) :
    (differenceData F G p s d).pionSoft := by
  rw [differenceData, YMEYM.ShiftData.reindex_pionSoft]
  refine YMEYM.ShiftData.sub_pionSoft _ _ _ ?_ ?_
  · exact SourceShiftData.localShiftData_pionSoft G p s.a none (DiskShiftFamily.hardWord N)
      s.num s.cpoly s.c s.chan s.hnum s.hcp s.hc0 s.hsplit DiskShiftFamily.hardWord_nodup
      DiskShiftFamily.none_not_mem_hardWord s.ha0 s.hainj s.hsoft s.hsoftφ s.hr0 s.hlead
      (fun i _ => hnull i) s.hrp
  · intro k
    obtain ⟨i, hi⟩ := hardWord_get_some (N := N) k
    show (Polynomial.X - Polynomial.C (s.a ((DiskShiftFamily.hardWord N).get k))⁻¹) ∣
      Polynomial.C s.c⁻¹ * d.numDisk
    rw [hi]
    exact dvd_mul_of_dvd_right (d.hpion i) _

/-- **The third-order singlet zero of the difference.** -/
theorem differenceData_singletSoft (F : DiskShiftFamily.PeriodFamily) (G : Matrix ι ι K) {N : ℕ}
    (p : Option (Fin N) → ι → K) (s : ShiftWitness G p)
    (d : DiskShiftFamily.DiskShiftInputs F G p s.a s.c s.chan) :
    (differenceData F G p s d).singletSoft := by
  rw [differenceData, YMEYM.ShiftData.reindex_singletSoft]
  refine YMEYM.ShiftData.sub_singletSoft _ _ _ ?_ ?_
  · exact SourceShiftData.localShiftData_singletSoft G p s.a none (DiskShiftFamily.hardWord N)
      s.num s.cpoly s.c s.chan s.hnum s.hcp s.hc0 s.hsplit DiskShiftFamily.hardWord_nodup
      DiskShiftFamily.none_not_mem_hardWord s.ha0 s.hainj s.hsoft s.hsoftφ s.hr0 s.hlead s.hrφ
  · show (Polynomial.X - Polynomial.C (s.a none)⁻¹) ^ 3 ∣ Polynomial.C s.c⁻¹ * d.numDisk
    exact dvd_mul_of_dvd_right d.hsinglet _

/-- **The residue condition of the difference, from lower-multiplicity agreement.**

The hypothesis `hlow` is exactly the statement that the *contracted* configuration of every cut
already satisfies Theorem 1.  It is supplied by the induction hypothesis of
`YMEYM.all_multiplicity_uniqueness`, never assumed at the current multiplicity. -/
theorem differenceData_zeroResidues_of_lower (F : DiskShiftFamily.PeriodFamily)
    (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K) (s : ShiftWitness G p)
    (d : DiskShiftFamily.DiskShiftInputs F G p s.a s.c s.chan)
    (hlow : ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
      PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
      DiskShiftFamily.diskAt F G (contracted p s.a b q) =
        ChiralAction.treeSum (Matrix.toBilin' G) (contracted p s.a b q none)
          ((DiskShiftFamily.hardWord (N - q.2 + 1)).map (contracted p s.a b q))) :
    (differenceData F G p s d).zeroResidues := by
  rw [differenceData, YMEYM.ShiftData.reindex_zeroResidues,
    YMEYM.ShiftData.sub_zeroResidues_iff]
  intro b hb
  have hb' : b ∈ s.chan := hb
  obtain ⟨q, hq, U, hU, hcut, hgood⟩ :=
    SourceShiftResidue.exists_cut_data G p s.a (DiskShiftFamily.hardWord N) s.cpoly s.c s.chan b
      s.hc0 s.hcp s.hsplit hb'
  have hqN : q ∈ SourceDenominator.civs N := by
    rwa [DiskShiftFamily.length_hardWord] at hq
  have hgoodN : ∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
      CayleyPoleFactorization.Good G (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q') := by
    intro q' hq' hne
    exact hgood q' (by rwa [DiskShiftFamily.length_hardWord]) hne
  have hdisk := d.hres b hb' q hqN U hU hcut hgoodN
  have hlocal := SourceShiftResidue.local_residue_eq G p s.a none (DiskShiftFamily.hardWord N)
    s.num s.cpoly s.c s.chan b q s.hnum s.hcp s.hc0 s.hsplit hb' hq U hU hcut hgood
  show simpleResidue s.chan (Polynomial.C s.c⁻¹ * d.numDisk) b
      = simpleResidue s.chan (Polynomial.C s.c⁻¹ * s.num) b
  rw [hdisk, hlocal, ← diskAt_contracted F G p s.a b q,
    hlow b hb' q hqN U hU hcut hgoodN, contracted_none, map_hardWord_contracted]
  rw [Iq_eq, Rq_eq]

end Difference

/-! ### F. The assembled theorem -/

section Assembled

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The placeholder `ShiftData`** used below the induction threshold `m ≥ 3`: numerator `0`, no
channels, and the injective soft-point table `none ↦ 0`, `some i ↦ i + 1`.  It carries no
information about any amplitude and no property of it is ever used. -/
def ShiftData.trivial (K : Type*) [Field K] [CharZero K] (n : ℕ) : YMEYM.ShiftData K n where
  numerator := 0
  channels := ∅
  softPoint := fun o => o.elim 0 (fun i => ((i : ℕ) : K) + 1)
  softPoint_injective := by
    have hval : ∀ i : Fin n, ((i : ℕ) : K) + 1 ≠ 0 := by
      intro i hi
      have h1 : (((i : ℕ) + 1 : ℕ) : K) = ((0 : ℕ) : K) := by push_cast; exact hi
      have h2 := Nat.cast_inj.mp h1
      omega
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (show ((j : ℕ) : K) + 1 = 0 from h.symm) (hval j)
    · exact absurd (show ((i : ℕ) : K) + 1 = 0 from h) (hval i)
    · have h' : ((i : ℕ) : K) + 1 = ((j : ℕ) : K) + 1 := h
      exact congrArg some (Fin.eq_of_val_eq (Nat.cast_inj.mp (add_right_cancel h')))
  softPoint_regular := by intro i b hb; simp at hb
  zero_regular := by intro b hb; simp at hb
  degree_bound := by simp

end Assembled

/-! ### G. The `028` / `029` coordinate dictionaries used by the seed -/

section SeedDict

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nullness of every momentum transports to the `029` one-based assignment. -/
theorem kOf_null {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (h : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (i : ℕ) :
    Matrix.toBilin' G (DiskShiftFamily.kOf p i) (DiskShiftFamily.kOf p i) = 0 := by
  simp only [DiskShiftFamily.kOf]
  split
  · exact h _
  · simp

omit [Fintype ι] [DecidableEq ι] in
/-- The hard entries of the `029` one-based assignment. -/
theorem kOf_some {N : ℕ} (p : Option (Fin N) → ι → K) (i : Fin N) :
    DiskShiftFamily.kOf p ((i : ℕ) + 1) = p (some i) := by
  have hi : (i : ℕ) < N := i.isLt
  rw [DiskShiftFamily.kOf, dif_pos (⟨by omega, by omega⟩ :
    1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ N)]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- **The conservation dictionary**: the `029` sum over `Finset.Icc 1 N` plus the parent momentum
is the `028` sum over `Option (Fin N)`. -/
theorem sum_kOf_Icc {N : ℕ} (p : Option (Fin N) → ι → K) :
    (∑ i ∈ Finset.Icc 1 N, DiskShiftFamily.kOf p i) + p none = ∑ o, p o := by
  have himg : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [himg, Finset.sum_image (by intro a _ b _ hab; simpa using hab),
    ← Fin.sum_univ_eq_sum_range (fun i => DiskShiftFamily.kOf p (i + 1)) N,
    Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => kOf_some p i), Fintype.sum_option]
  exact add_comm _ _

end SeedDict

/-! ### H. The theorem -/

section Theorem

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (F : DiskShiftFamily.PeriodFamily) (G : Matrix ι ι K)

omit [DecidableEq K] in
/-- **The seed of the induction, in the `028` dictionary.**  At four hard pions (`n = 6` disk
inputs) the pinned disk source is the frozen regular six-input source of batch `030`, and
`DiskShiftFamily.seed_six` identifies it with the local chiral source. -/
theorem seed_of_kinematics (hF : DiskShiftFamily.Extends6 F)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x) (n : ℕ)
    (p : Option (Fin n) → ι → K) (hn : n = 4)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (hcons : ∑ o, p o = 0)
    (hreg : DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none)
      (n + 2)) :
    DiskShiftFamily.diskAt F G p =
      ChiralAction.treeSum (Matrix.toBilin' G) (p none) ((DiskShiftFamily.hardWord n).map p) := by
  subst hn
  have hcons' : (∑ i ∈ Finset.Icc 1 4, DiskShiftFamily.kOf p i) + p none = 0 := by
    rw [sum_kOf_Icc]
    exact hcons
  exact DiskShiftFamily.seed_six hF G p hG (fun i _ _ => kOf_null G p hnull i) (hnull none)
    hcons' hreg

/-- **B1d.4.  Theorem 1 on the class `Conf`, conditional only on the three groups of inputs.**

`hshift` (a good conserved shift exists at every even `N ≥ 6`), `hclosed` (the class is closed
under contraction at a channel root) and `hdisk` (the disk-side obligation record) are the only
inputs.  `hG` and `hconf` are the standing kinematic assumptions: symmetry of the metric,
nullness, momentum conservation and regular channels.  Nothing about the value, degree, residues
or regularity of either source is assumed. -/
theorem theorem1_of_disk_inputs (hF : DiskShiftFamily.Extends6 F)
    (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hshift : ∀ N p, 6 ≤ N → Conf N p → Nonempty (ShiftWitness G p))
    (hdisk : ∀ N p, 6 ≤ N → Conf N p → ∀ s : ShiftWitness G p,
      Nonempty (DiskShiftFamily.DiskShiftInputs F G p s.a s.c s.chan))
    (hclosed : ∀ N p, 6 ≤ N → Conf N p → ∀ s : ShiftWitness G p, ∀ b ∈ s.chan,
      ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K, PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
        (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
      Conf (N - q.2 + 1) (contracted p s.a b q)) :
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
        (differenceData F G c.1.2
          ((hshift c.1.1 c.1.2 (by rw [c.2.1]; omega) c.2.2).some)
          ((hdisk c.1.1 c.1.2 (by rw [c.2.1]; omega) c.2.2
            ((hshift c.1.1 c.1.2 (by rw [c.2.1]; omega) c.2.2).some)).some)).reindex c.2.1
      else ShiftData.trivial K (2 * m))
    ?_ ?_ ?_ ?_ ?_
  · -- the six-input seed
    rintro ⟨⟨n, p⟩, hn, hc⟩
    obtain ⟨hnull, hcons, hreg⟩ := hconf n p hc
    exact seed_of_kinematics F G hF hG n p hn hnull hcons hreg
  · -- the represented first difference
    intro m hm c
    simp only [dif_pos hm]
    rw [YMEYM.ShiftData.reindex_atZero]
    exact differenceData_atZero F G c.1.2 _ _ (hconf c.1.1 c.1.2 c.2.2).2.2
  · -- the pion Adler zeros
    intro m hm c
    simp only [dif_pos hm]
    rw [YMEYM.ShiftData.reindex_pionSoft]
    exact differenceData_pionSoft F G c.1.2 _ _ (hconf c.1.1 c.1.2 c.2.2).1
  · -- the third-order singlet zero
    intro m hm c
    simp only [dif_pos hm]
    rw [YMEYM.ShiftData.reindex_singletSoft]
    exact differenceData_singletSoft F G c.1.2 _ _
  · -- the residues, from the strong induction hypothesis
    intro m hm hlower c
    simp only [dif_pos hm]
    rw [YMEYM.ShiftData.reindex_zeroResidues]
    refine differenceData_zeroResidues_of_lower F G c.1.2 _ _ ?_
    intro b hb q hq U hU hcut hgood
    obtain ⟨hq1, hq2, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
    have hN : c.1.1 = 2 * m := c.2.1
    have hcl := hclosed c.1.1 c.1.2 (by omega) c.2.2 _ b hb q hq U hU hcut hgood
    exact hlower ((c.1.1 - q.2 + 1) / 2) (by omega) (by omega)
      ⟨⟨c.1.1 - q.2 + 1, _⟩,
        (by show c.1.1 - q.2 + 1 = 2 * ((c.1.1 - q.2 + 1) / 2); omega), hcl⟩

/-- **The same statement in the `029` shape of `DiskSource.Theorem1StatementOf`.** -/
theorem theorem1StatementOf_shape (hF : DiskShiftFamily.Extends6 F)
    (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hshift : ∀ N p, 6 ≤ N → Conf N p → Nonempty (ShiftWitness G p))
    (hdisk : ∀ N p, 6 ≤ N → Conf N p → ∀ s : ShiftWitness G p,
      Nonempty (DiskShiftFamily.DiskShiftInputs F G p s.a s.c s.chan))
    (hclosed : ∀ N p, 6 ≤ N → Conf N p → ∀ s : ShiftWitness G p, ∀ b ∈ s.chan,
      ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K, PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
        (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
      Conf (N - q.2 + 1) (contracted p s.a b q)) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskSource.diskSource (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2)
          (DiskShiftFamily.P2of F K (N + 2)
            (DiskSource.mandelstam (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none)
              (N + 2))) =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((List.range N).map fun i => DiskShiftFamily.kOf p (i + 1)) := by
  intro N p hN hNe hc
  have h := theorem1_of_disk_inputs F G hF Conf hG hconf hshift hdisk hclosed N p hN hNe hc
  rw [DiskShiftFamily.range_map_kOf, ← h]
  rfl

end Theorem

end

end YMEYM.DiskFirstDifference
