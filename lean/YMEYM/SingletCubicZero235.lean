import YMEYM.ShiftFieldInterfaces226
import YMEYM.ShiftRootClassification230

/-!
# 235 — the singlet cubic zero `hsing` on the 031 shift from channel genericity (node G)

Component 226 (`ShiftFieldInterfaces226.singlet_expansion_of_physical_paths`, G6) reduced the
third-order singlet expansion `hsing` of the actual shifted disk source

  `εr (a none)⁻¹ (diskAz DiskActualPeriodFamily.family G p a) = inclusion (X ^ 3 * A)`

to the verbatim 083/046 positional-domain hypothesis `hpaths` at the singlet point
`b∅ := (a none)⁻¹`: for every column `r ∈ columns (N + 2)`, collinear-interpolation data `l M t`
whose hard word is the shifted leg word `[k 1] ++ r.map k` (`k := kOf (shiftSeries p a b∅)`) and
which is `CayleySplitSoft.Physical` for the parent datum `Q := -(a none) • p none`.

This file constructs those data on the 031 shift itself (the path is the shift, linear in `X`):

* **U1** `hpaths_of_shift`: `hpaths` from the shift kinematics (`hG`, `hnull`, `hshift`,
  `a none ≠ 0`, `a` injective, `N ≥ 4` even) and three explicit genericity conditions at the
  singlet point: `SingletHardGeneric` (no non-soft odd hard channel on shell at `b∅`),
  `SingletMixedGeneric` (no even mixed channel on shell at `b∅`) and `SingletPairGeneric`
  (`B₀(p ∅, p x) ≠ 0`).
* **U2** `hsing_of_shift`: U1 + 226 G6.
* **U3** `singletHardGeneric_of_cyclicRegular` (from the 031 witness field `hrφ`),
  `singletPairGeneric_of_D0` (from `Dp ≠ 0`, via 230), and `hsing_of_witness`, where the only
  input beyond the 031 `ShiftWitness`, `Dp ≠ 0` and the kinematics is `SingletMixedGeneric`.
  Obstructions to deriving `SingletMixedGeneric` from 231 `OpenInputs`: the singlet point is a
  root of `Dp` with every soft channel on shell (`singlet_mem_roots`, `singlet_soft_onShell`),
  so the premise of `hsep` fails there and `RootSeparated` fails there
  (`not_rootSeparated_singlet`), i.e. `hsep`, `hsimp`, `hD2` say nothing at `b∅`.
* **U5** `singletMixedGeneric_of_hpaths`: conversely the literal `hpaths` at `b∅` implies
  `SingletMixedGeneric`; the new condition is forced by the 226 G6 route.

No hypothesis mentions `diskAz`, `εr` or the conclusion.  No paper statement is proved here, and
Theorem 1 of the paper remains open.
-/

set_option autoImplicit false

namespace YMEYM.SingletCubicZero235

noncomputable section

open scoped Polynomial
open ChiralSoftRegular CayleyTrees

/-! ### A. The genericity conditions at the singlet point -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **Odd hard genericity at the singlet point.**  No odd hard channel of 230 `root_some_channel`
(`HardOddClass`) other than the soft ones (`SoftClass`, forced on shell at `b∅`) is on shell at
`b∅ = (a none)⁻¹`.  A condition on endpoint channel masses of the shift only. -/
def SingletHardGeneric (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) : Prop :=
  ∀ T : Finset ℕ, ShiftRootClassification230.HardOddClass N T →
    ¬ ShiftRootClassification230.SoftClass N T →
    ShiftRootClassification230.hardMass G p a (a none)⁻¹ T ≠ 0

/-- **Even mixed genericity at the singlet point.**  No even mixed (half-parent) channel of 230
(`MixedEvenClass`) is on shell at `b∅ = (a none)⁻¹` (where the half-parent endpoint vanishes, so
these are the even hard channel masses, `mixedMass_singlet`).  A condition on endpoint channel
masses of the shift only. -/
def SingletMixedGeneric (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) : Prop :=
  ∀ J : Finset ℕ, ShiftRootClassification230.MixedEvenClass N J →
    ShiftRootClassification230.mixedMass G p a (a none)⁻¹ J ≠ 0

/-- **Pairing genericity.**  The undeformed singlet–pion pairings `B₀(p ∅, p x)` are nonzero. -/
def SingletPairGeneric (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) : Prop :=
  ∀ x : Fin N, Matrix.toBilin' G (p none) (p (some x)) ≠ 0

end

/-! ### B. Shift kinematics (no metric) -/

section

variable {K : Type*} [Field K] {ι : Type*} {N : ℕ}

/-- At `b∅ = (a none)⁻¹` the singlet leg of the shift **is** the collinear parent of
`Q = -(a none) • p none`, as a power series (226 has the lifted form). -/
theorem shiftSeries_singlet_eq_parent (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (ha : a none ≠ 0) :
    SourceShiftSoft.shiftSeries p a (a none)⁻¹ none =
      CayleyCollinearInterpolation.parent (fun j => -(a none * p none j)) := by
  funext j
  simp only [SourceShiftSoft.shiftSeries, CayleyCollinearInterpolation.parent,
    CayleyCollinearInterpolation.soft, inv_mul_cancel₀ ha, sub_self, zero_mul, map_zero,
    zero_sub, one_mul, map_neg, mul_neg]

/-- **Series conservation of the shift.**  From the conserved-shift identity at `z = b, 0, 1`, the
power-series momenta of all labels sum to zero. -/
theorem sum_shiftSeries_eq_zero (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (b : K) :
    ∑ o, SourceShiftSoft.shiftSeries p a b o = 0 := by
  have hc : ∀ (z : K) (j : ι), ∑ o, (1 - z * a o) * p o j = 0 := by
    intro z j
    have h := congrFun (hshift z) j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
  have h0 : ∀ j, ∑ o, a o * p o j = 0 := by
    intro j
    have e : ∀ o, a o * p o j = (1 - 0 * a o) * p o j - (1 - 1 * a o) * p o j := by
      intro o
      ring
    rw [Finset.sum_congr rfl (fun o _ => e o), Finset.sum_sub_distrib, hc 0 j, hc 1 j, sub_zero]
  funext j
  have e : ∀ o, SourceShiftSoft.shiftSeries p a b o j =
      PowerSeries.C ((1 - b * a o) * p o j) - PowerSeries.X * PowerSeries.C (a o * p o j) :=
    fun o => rfl
  rw [Finset.sum_apply, Finset.sum_congr rfl (fun o _ => e o), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← map_sum, ← map_sum, hc b j, h0 j, map_zero, mul_zero, sub_zero]
  rfl

/-- Local copy of 031 `DiskFirstDifference.kOf_some` over any coefficient type with zero (the
frozen lemma is stated over a field; the power-series legs need `PowerSeries K`). -/
theorem kOf_some_gen {R : Type*} [Zero R] (f : Option (Fin N) → ι → R) (i : Fin N) :
    DiskShiftFamily.kOf f ((i : ℕ) + 1) = f (some i) := by
  have hi : (i : ℕ) < N := i.isLt
  rw [DiskShiftFamily.kOf, dif_pos (⟨by omega, by omega⟩ :
    1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ N)]
  rfl

/-- Local generalization of 031 `DiskFirstDifference.sum_kOf_Icc` to any additive coefficient
monoid (same proof). -/
theorem sum_kOf_Icc_gen {R : Type*} [AddCommMonoid R] (f : Option (Fin N) → ι → R) :
    (∑ i ∈ Finset.Icc 1 N, DiskShiftFamily.kOf f i) + f none = ∑ o, f o := by
  have himg : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨c, hc, rfl⟩
      omega
  rw [himg, Finset.sum_image (by intro c _ d _ hcd; simpa using hcd),
    ← Fin.sum_univ_eq_sum_range (fun i => DiskShiftFamily.kOf f (i + 1)) N,
    Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => kOf_some_gen f i), Fintype.sum_option]
  exact add_comm _ _

/-- The leg word `1 :: r` of a column carries every hard label once: its `kOf` sum plus the
singlet leg is the sum over all labels. -/
theorem column_sum_kOf {R : Type*} [AddCommMonoid R] (f : Option (Fin N) → ι → R)
    {r : List ℕ} (hr : r ∈ DiskKernelRows.columns (N + 2)) :
    ((1 :: r).map (DiskShiftFamily.kOf f)).sum + f none = ∑ o, f o := by
  have hp := ((ShiftRootClassification230.column_perm hr).cons 1).map (DiskShiftFamily.kOf f)
  rw [hp.sum_eq, ShiftRootRegularity228.sum_one_hardLabels_eq_Icc N _ ?_, sum_kOf_Icc_gen]
  intro i hi
  unfold DiskShiftFamily.kOf
  split
  · rename_i h
    exact absurd h hi
  · rfl

/-- **Series conservation of a column word** (`Physical.cons`): the shifted hard legs of
`1 :: r` plus the collinear parent of `Q = -(a none) • p none` vanish as power series. -/
theorem column_cons (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (ha : a none ≠ 0) {r : List ℕ}
    (hr : r ∈ DiskKernelRows.columns (N + 2)) :
    ((1 :: r).map (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹))).sum +
      CayleyCollinearInterpolation.parent (fun j => -(a none * p none j)) = 0 := by
  rw [← shiftSeries_singlet_eq_parent p a ha, column_sum_kOf _ hr,
    sum_shiftSeries_eq_zero p a hshift]

end

/-! ### C. Metric facts on the shift -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- Entrywise symmetry of `G` from symmetry of its bilinear form. -/
theorem symm_entry (G : Matrix ι ι K)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v) : ∀ i j, G i j = G j i := by
  intro i j
  have h := hG (Pi.single i 1) (Pi.single j 1)
  rwa [Matrix.toBilin'_single, Matrix.toBilin'_single] at h

/-- Every shifted leg is null **as a power series**. -/
theorem seriesMetric_shiftSeries_self (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K)
    (o : Option (Fin N)) :
    seriesMetric G (SourceShiftSoft.shiftSeries p a b o)
      (SourceShiftSoft.shiftSeries p a b o) = 0 := by
  rw [ShiftRootRegularity228.shiftSeries_eq_smul]
  have hc : seriesMetric G (fun j => PowerSeries.C (p o j)) (fun j => PowerSeries.C (p o j)) =
      PowerSeries.C (Matrix.toBilin' G (p o) (p o)) := by
    simp [seriesMetric, Matrix.toBilin'_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hc, hnull o, map_zero, mul_zero]

/-- The `029` one-based shifted legs are null as power series. -/
theorem seriesMetric_kOf_shift_self (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K) (i : ℕ) :
    seriesMetric G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b) i)
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b) i) = 0 := by
  simp only [DiskShiftFamily.kOf]
  split
  · exact seriesMetric_shiftSeries_self G p a hnull b _
  · simp

/-- The parent datum `Q = -(a none) • p none` is null. -/
theorem parent_nullQ (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) :
    Matrix.toBilin' G (fun j => -(a none * p none j)) (fun j => -(a none * p none j)) = 0 := by
  have hQ : (fun j => -(a none * p none j)) = (-(a none)) • p none := by
    funext j
    simp [neg_mul]
  rw [hQ]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hnull none, mul_zero]

/-- **The collinear pole residues are nonzero** (`PositionalDomain.left/right`): for every hard
label `1 ≤ i ≤ N`, `B₀(k_i(0), Q) = (a_x - a_∅)·B₀(p_x, p_∅) ≠ 0` at `b∅` (`x = i - 1`). -/
theorem pair_ne_zero_at (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (ha : a none ≠ 0) (hainj : Function.Injective a) (hpair : SingletPairGeneric G p) (i : ℕ)
    (h1 : 1 ≤ i) (hi : i ≤ N) :
    Matrix.toBilin' G
        (atZero (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) i))
        (fun j => -(a none * p none j)) ≠ 0 := by
  have hk : DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) i =
      SourceShiftSoft.shiftSeries p a (a none)⁻¹ (some ⟨i - 1, by omega⟩) := by
    simp only [DiskShiftFamily.kOf, dif_pos (⟨h1, hi⟩ : 1 ≤ i ∧ i ≤ N)]
  have hQ : (fun j => -(a none * p none j)) = (-(a none)) • p none := by
    funext j
    simp [neg_mul]
  have hc1 : (1 - (a none)⁻¹ * a (some ⟨i - 1, by omega⟩)) ≠ 0 := by
    intro h0
    have h2 : (a none)⁻¹ * a (some ⟨i - 1, by omega⟩) = 1 := by linear_combination -h0
    have heq : a none = a (some ⟨i - 1, by omega⟩) := (inv_mul_eq_one₀ ha).mp h2
    exact absurd (hainj heq) (by simp)
  have hc2 : -(a none) ≠ 0 := neg_ne_zero.mpr ha
  have hc3 : Matrix.toBilin' G (p (some ⟨i - 1, by omega⟩)) (p none) ≠ 0 := by
    rw [hG]
    exact hpair _
  rw [hk, ShiftRootRegularity228.atZero_shift, hQ]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_ne_zero hc2 (mul_ne_zero hc1 hc3)

/-- At the singlet point the half-parent endpoint vanishes: every mixed mass is the hard mass of
the same label set. -/
theorem mixedMass_singlet (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (ha : a none ≠ 0) (J : Finset ℕ) :
    ShiftRootClassification230.mixedMass G p a (a none)⁻¹ J =
      ShiftRootClassification230.hardMass G p a (a none)⁻¹ J := by
  unfold ShiftRootClassification230.mixedMass ShiftRootClassification230.hardMass
  rw [ShiftRootRegularity228.atZero_shift, inv_mul_cancel₀ ha, sub_self, zero_smul, smul_zero,
    add_zero]

end

/-! ### D. The positional domain of a column word at the singlet point -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- The endpoint label word of collinear data whose hard word is `(1 :: r).map k`. -/
theorem word_endpoint_eq (k : ℕ → ι → PowerSeries K) (r : List ℕ) (l : ι → PowerSeries K)
    (M : List (ι → PowerSeries K)) (t : ι → PowerSeries K)
    (hH : CayleyCollinearInterpolation.hardWord l M t = (1 :: r).map k) :
    (CayleyCollinearInterpolation.word l M t).map CayleyCollinearInterpolation.endpoint =
      (1 :: r).map (fun i => atZero (k i)) ++ [0] := by
  rw [CayleyCollinearDomain.word_map_endpoint, hH]
  simp [List.map_map, Function.comp_def, CayleyCollinearDomain.atZero_zero]

/-- **Interval classification at the singlet point.**  Every positional interval required by
`PositionalDomain.interval` of a column word has nonzero endpoint norm, given the two singlet
channel genericity conditions: intervals ending before the zero letter are non-soft odd hard
channels, intervals ending at it are even mixed channels. -/
theorem interval_ne_zero (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hN : 4 ≤ N) (hNe : Even N) (ha : a none ≠ 0)
    (hodd : SingletHardGeneric G p a) (heven : SingletMixedGeneric G p a) {r : List ℕ}
    (hr : r ∈ DiskKernelRows.columns (N + 2)) (s d : ℕ) (hd : d % 2 = 1) (h3 : 3 ≤ d)
    (hdN : d + 1 ≤ N) (hsd : s + d ≤ N + 1) (hx0 : ¬ (s = 0 ∧ d + 1 = N))
    (hx1 : ¬ (s = 1 ∧ d + 1 = N)) :
    CayleyTrees.prop (Matrix.toBilin' G)
      (CayleyDenominator.seg ((1 :: r).map (fun i =>
        atZero (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) i)) ++ [0])
        (s, d)) ≠ 0 := by
  have hlen : (1 :: r).length = N := by
    rw [List.length_cons, ShiftRootClassification230.column_length hr]
    omega
  have hN2 : 2 ≤ N := by omega
  have hNm : N % 2 = 0 := Nat.even_iff.mp hNe
  by_cases hsdN : s + d ≤ (1 :: r).length
  · rw [ShiftRootClassification230.seg_append_last_left (1 :: r) _ 0 s d hsdN]
    have hS : ((1 :: r).drop s).take d <:+: 1 :: r := CayleyDenominator.seg_infix (1 :: r) (s, d)
    have hnd := ShiftRootClassification230.infix_column_nodup hr hS
    have hsub := ShiftRootClassification230.infix_column_subset hN2 hr hS
    have hSlen : (((1 :: r).drop s).take d).length = d := by
      rw [List.length_take, List.length_drop]
      omega
    have hcard : (((1 :: r).drop s).take d).toFinset.card = d := by
      rw [List.toFinset_card_of_nodup hnd, hSlen]
    have hsum : ((((1 :: r).drop s).take d).map (fun i =>
        atZero (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) i))).sum =
        atZero ((((1 :: r).drop s).take d).map
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹))).sum := by
      rw [← zero_sum, List.map_map]
      rfl
    have hd3 : d + 3 ≤ N := by
      by_cases hdd : d + 1 = N
      · exfalso
        have hs1 : s ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs1 with h0 | h0
        · exact hx0 ⟨h0, hdd⟩
        · exact hx1 ⟨h0, hdd⟩
      · omega
    show Matrix.toBilin' G _ _ ≠ 0
    rw [CayleyTrees.total, hsum, ShiftRootClassification230.hard_block_mass G p a _ hnd]
    refine hodd _ ⟨hsub, ?_, ?_, ?_⟩ ?_
    · rw [hcard]
      exact Nat.odd_iff.mpr hd
    · rw [hcard]
      exact h3
    · rw [hcard]
      omega
    · rintro ⟨-, hc⟩
      rw [hcard] at hc
      omega
  · have heq : s + d = (1 :: r).length + 1 := by omega
    rw [ShiftRootClassification230.seg_append_last_right (1 :: r) _ 0 s d heq (by omega)]
    have hS : (1 :: r).drop s <:+ 1 :: r := List.drop_suffix _ _
    have hnd := ShiftRootClassification230.infix_column_nodup hr hS.isInfix
    have hsub := ShiftRootClassification230.infix_column_subset hN2 hr hS.isInfix
    have hSlen : ((1 :: r).drop s).length = d - 1 := by
      rw [List.length_drop]
      omega
    have hcard : ((1 :: r).drop s).toFinset.card = d - 1 := by
      rw [List.toFinset_card_of_nodup hnd, hSlen]
    have hsum : (((1 :: r).drop s).map (fun i =>
        atZero (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) i)) ++
          [(0 : ι → K)]).sum =
        atZero (((1 :: r).drop s).map
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹))).sum := by
      rw [List.sum_append, List.sum_singleton, add_zero, ← zero_sum, List.map_map]
      rfl
    show Matrix.toBilin' G _ _ ≠ 0
    rw [CayleyTrees.total, hsum, ShiftRootClassification230.hard_block_mass G p a _ hnd,
      ← mixedMass_singlet G p a ha]
    refine heven _ ⟨hsub, ?_, ?_, ?_⟩
    · rw [hcard]
      exact Nat.even_iff.mpr (by omega)
    · rw [hcard]
      omega
    · rw [hcard]
      omega

end

/-! ### E. U1 and U2 -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **U1 for one column.**  The 031 shift at the singlet point, read along the column `r`, is a
`CayleySplitSoft.Physical` collinear family with hard word `[k 1] ++ r.map k` and parent datum
`Q = -(a none) • p none`: `l = k 1`, `M = r'.map k`, `t = k t'` for `r = r' ++ [t']`. -/
theorem physical_of_column (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (ha : a none ≠ 0)
    (hainj : Function.Injective a) (hodd : SingletHardGeneric G p a)
    (heven : SingletMixedGeneric G p a) (hpair : SingletPairGeneric G p) {r : List ℕ}
    (hr : r ∈ DiskKernelRows.columns (N + 2)) :
    ∃ l M t, CayleyCollinearInterpolation.hardWord l M t =
        [DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) 1] ++
          r.map (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹)) ∧
      CayleySplitSoft.Physical G (fun j => -(a none * p none j)) l M t := by
  have hlen := ShiftRootClassification230.column_length hr
  obtain ⟨r', t', hrt⟩ : ∃ (r' : List ℕ) (t' : ℕ), r = r' ++ [t'] := by
    rcases List.eq_nil_or_concat r with h | ⟨L, c, h⟩
    · rw [h] at hlen
      simp at hlen
      omega
    · exact ⟨L, c, by rw [h, List.concat_eq_append]⟩
  have hH : CayleyCollinearInterpolation.hardWord
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) 1)
      (r'.map (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹)))
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) t') =
      (1 :: r).map (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹)) := by
    rw [hrt]
    simp [CayleyCollinearInterpolation.hardWord]
  have hr'len : r'.length = N - 2 := by
    rw [hrt, List.length_append, List.length_singleton] at hlen
    omega
  have hHlen : (CayleyCollinearInterpolation.hardWord
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) 1)
      (r'.map (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹)))
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) t')).length = N := by
    rw [hH, List.length_map, List.length_cons, hlen]
    omega
  have ht' : 1 ≤ t' ∧ t' ≤ N := by
    have hmem : t' ∈ 1 :: r := by
      rw [hrt]
      simp
    have hb := PositionalDenominatorDictionary220.column_bounds (by omega)
      (ShiftRootClassification230.column_perm hr) t' hmem
    omega
  have hNm : N % 2 = 0 := Nat.even_iff.mp hNe
  refine ⟨_, _, _, hH.trans (by simp), ?_⟩
  refine
    { symm := symm_entry G hG
      two_le := by
        rw [List.length_map]
        omega
      even := by
        rw [List.length_map, hr'len]
        omega
      cons := by
        rw [hH]
        exact column_cons p a hshift ha hr
      null := by
        rw [hH]
        intro h hh
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hh
        exact seriesMetric_kOf_shift_self G p a hnull _ i
      nullQ := parent_nullQ G p a hnull
      domain :=
        { interval := by
            intro s d hd h3 hdN hsd hx0 hx1
            rw [hHlen] at hdN hsd hx0 hx1
            rw [List.map_take, List.map_drop, word_endpoint_eq _ r _ _ _ hH]
            exact interval_ne_zero G p a hN hNe ha hodd heven hr s d hd h3 hdN hsd hx0 hx1
          left := pair_ne_zero_at G p a hG ha hainj hpair 1 le_rfl (by omega)
          right := pair_ne_zero_at G p a hG ha hainj hpair t' ht'.1 ht'.2 } }

/-- **U1 (`hpaths` on the 031 shift at the singlet point).**  Verbatim the hypothesis `hpaths`
of 226 `singlet_expansion_of_physical_paths`, from the shift kinematics and the three singlet
genericity conditions. -/
theorem hpaths_of_shift (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (ha : a none ≠ 0)
    (hainj : Function.Injective a) (hodd : SingletHardGeneric G p a)
    (heven : SingletMixedGeneric G p a) (hpair : SingletPairGeneric G p) :
    ∀ r ∈ DiskKernelRows.columns (N + 2), ∃ l M t,
      CayleyCollinearInterpolation.hardWord l M t =
          [DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) 1] ++
            r.map (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹)) ∧
        CayleySplitSoft.Physical G (fun j => -(a none * p none j)) l M t :=
  fun _ hr => physical_of_column G p a hN hNe hG hnull hshift ha hainj hodd heven hpair hr

/-- **U2 (`hsing` on the 031 shift).**  The third-order singlet expansion of the actual shifted
disk source at `b∅ = (a none)⁻¹`, from the shift kinematics and the three singlet genericity
conditions (U1 + 226 G6 `singlet_expansion_of_physical_paths`). -/
theorem hsing_of_shift [CharZero K] (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (ha : a none ≠ 0)
    (hainj : Function.Injective a) (hodd : SingletHardGeneric G p a)
    (heven : SingletMixedGeneric G p a) (hpair : SingletPairGeneric G p) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a none)⁻¹ (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X ^ 3 * A) :=
  ShiftFieldInterfaces226.singlet_expansion_of_physical_paths G p a ha hN
    (hpaths_of_shift G p a hN hNe hG hnull hshift ha hainj hodd heven hpair)

end

/-! ### F. U3 — discharging the genericity from existing data, and why the even part is new -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **U3a.**  The odd hard genericity at the singlet point follows from cyclic channel regularity
of the shifted hard word at `b∅` (the 031 `ShiftWitness` field `hrφ`): its channel sets are all
sublists, hence every odd label set of size `3 … N - 3`.  Needs `N` even (so that a non-soft odd
class has size `≤ N - 3`). -/
theorem singletHardGeneric_of_cyclicRegular (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hNe : Even N)
    (hreg : ChiralSoftRegular.CyclicRegularChannels G
      ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a none)⁻¹))) :
    SingletHardGeneric G p a := by
  intro T hT hsoft
  obtain ⟨hsub, hoddc, h3, hle⟩ := hT
  have hNm := Nat.even_iff.mp hNe
  have hne : T.card ≠ N + 2 - 3 := fun h => hsoft ⟨hsub, h⟩
  have hcardN : T.card + 3 ≤ N := by
    obtain ⟨m, hm⟩ := hoddc
    omega
  have hw : (DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a none)⁻¹) =
      (DiskSource.stdWord (N + 2)).map
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹)) := by
    rw [ShiftRootClassification230.stdWord_eq, List.map_map, ← DiskShiftFamily.range_map_kOf]
    rfl
  have hLnd : ((DiskSource.stdWord (N + 2)).filter (fun i => decide (i ∈ T))).Nodup :=
    (ShiftRootClassification230.stdWord_nodup N).filter _
  have hLT : ((DiskSource.stdWord (N + 2)).filter (fun i => decide (i ∈ T))).toFinset = T := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      ShiftRootClassification230.mem_stdWord]
    constructor
    · rintro ⟨-, hi⟩
      exact hi
    · intro hi
      have := Finset.mem_Icc.mp (hsub hi)
      exact ⟨⟨this.1, by omega⟩, hi⟩
  have hlenL : (((DiskSource.stdWord (N + 2)).filter (fun i => decide (i ∈ T))).map
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹))).length = T.card := by
    rw [List.length_map, ← List.toFinset_card_of_nodup hLnd, hLT]
  have hwlen : ((DiskShiftFamily.hardWord N).map
      (SourceShiftSoft.shiftSeries p a (a none)⁻¹)).length = N := by
    rw [List.length_map, DiskShiftFamily.length_hardWord]
  have hreg0 := hreg 0 (by omega)
  rw [List.rotate_zero, hwlen] at hreg0
  have hsl : (((DiskSource.stdWord (N + 2)).filter (fun i => decide (i ∈ T))).map
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹))).Sublist
      ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a none)⁻¹)) := by
    rw [hw]
    exact List.filter_sublist.map _
  have hne0 := hreg0 _ hsl (by rw [hlenL]; omega) (by rw [hlenL]; omega)
    (by rw [hlenL]; exact hoddc)
  rw [← hLT, ← ShiftRootClassification230.hard_block_mass G p a _ hLnd, ← zero_sum]
  exact hne0

/-- **U3b.**  The pairing genericity follows from `Dp ≠ 0` (230 `pairing_ne_zero_of_D0`): the
soft channel of `x + 1` is a factor of the 143 presentation polynomial. -/
theorem singletPairGeneric_of_D0 [CharZero K] (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) : SingletPairGeneric G p :=
  fun x => ShiftRootClassification230.pairing_ne_zero_of_D0 G p a Dp hN hNe hG hnull hshift hDp
    hD0 x

/-- **U3c (`hsing` at a 031 witness).**  For a 031 `ShiftWitness` `s` with a nonzero
representative `Dp` of its 143 presentation denominator (the 231 `OpenInputs` fields `Dp`, `hDp`,
`hD0`), the only genericity input left is `SingletMixedGeneric G p s.a`: the odd part comes from
`s.hrφ`, the pairing part from `hD0`, the shift data from `s`. -/
theorem hsing_of_witness [CharZero K] (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0) (heven : SingletMixedGeneric G p s.a) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a none)⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        inclusion (PowerSeries.X ^ 3 * A) :=
  hsing_of_shift G p s.a hN hNe hG hnull s.hshift (s.ha0 none) s.hainj
    (singletHardGeneric_of_cyclicRegular G p s.a hNe s.hrφ) heven
    (singletPairGeneric_of_D0 G p s.a Dp hN hNe hG hnull s.hshift hDp hD0)

/-- **U4 obstruction (i).**  At the singlet point every soft channel is on shell. -/
theorem singlet_soft_onShell [CharZero K] (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (ha : a none ≠ 0) (x : Fin N) :
    ShiftRootClassification230.hardMass G p a (a none)⁻¹
      (Finset.Icc 1 (N + 2 - 2) \ {(x : ℕ) + 1}) = 0 :=
  (ShiftRootClassification230.soft_onShell_iff G p a (a none)⁻¹ hG hnull hshift x).mpr
    (Or.inr (Or.inl (inv_mul_cancel₀ ha)))

/-- **U4 obstruction (ii).**  The premise of the 231 `OpenInputs.hsep` clause fails at the
singlet point: some soft channel is on shell there. -/
theorem singlet_hsep_premise_false [CharZero K] (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hN : 1 ≤ N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (ha : a none ≠ 0) :
    ¬ ∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
      ShiftRootClassification230.hardMass G p a (a none)⁻¹ T ≠ 0 := by
  intro h
  have hsub : ({((⟨0, by omega⟩ : Fin N) : ℕ) + 1} : Finset ℕ) ⊆ Finset.Icc 1 (N + 2 - 2) := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]
    simp only at hi
    omega
  have hcard := PositionalDenominatorDictionary220.card_Icc_sdiff (n := N + 2) hsub
  rw [Finset.card_singleton] at hcard
  exact h _ ⟨Finset.sdiff_subset, by rw [hcard]; omega⟩
    (singlet_soft_onShell G p a hG hnull hshift ha ⟨0, by omega⟩)

/-- **U4 obstruction (iii).**  The singlet point is a root of every nonzero representative `Dp`
of the 143 presentation denominator (`N ≥ 4` even): a soft channel, an odd hard factor, is on
shell there.  So it is a root at which `OpenInputs.hsep` is silent. -/
theorem singlet_mem_roots [CharZero K] (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (ha : a none ≠ 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) : (a none)⁻¹ ∈ Dp.roots := by
  rw [Polynomial.mem_roots hD0, Polynomial.IsRoot.def]
  have hsub : ({((⟨0, by omega⟩ : Fin N) : ℕ) + 1} : Finset ℕ) ⊆ Finset.Icc 1 (N + 2 - 2) := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]
    simp only at hi
    omega
  have hcard := PositionalDenominatorDictionary220.card_Icc_sdiff (n := N + 2) hsub
  rw [Finset.card_singleton] at hcard
  have hNm := Nat.even_iff.mp hNe
  refine ShiftRootClassification230.eval_eq_zero_of_hard G p a _ Dp (by omega) hDp _
    ⟨Finset.sdiff_subset, ?_, ?_, ?_⟩ (singlet_soft_onShell G p a hG hnull hshift ha ⟨0, by omega⟩)
  · rw [hcard]
    exact Nat.odd_iff.mpr (by omega)
  · rw [hcard]
    omega
  · rw [hcard]
    omega

/-- **U4 obstruction (iv).**  Root separation fails at the singlet point (`N ≥ 3`), so the 231
clauses `hsimp` and `hD2`, which are conditional on `RootSeparated`, are silent there. -/
theorem not_rootSeparated_singlet [CharZero K] (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (hN : 3 ≤ N) (ha : a none ≠ 0) :
    ¬ ShiftRootClassification230.RootSeparated G p a (a none)⁻¹ :=
  ShiftRootClassification230.not_separated_of_singlet G p a _ hnull hshift hN
    (inv_mul_cancel₀ ha)

end

/-! ### G. U5 — the even genericity is forced by the 226 G6 route -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **U5 (necessity).**  If the literal 226 hypothesis `hpaths` holds on the 031 shift at the
singlet point, then `SingletMixedGeneric` holds.  For an even label set `J` with `1 ∉ J` the column
`R ++ F` (`F` the labels of `J`, `R` the others) has the positional interval
`(N - |J|, |J| + 1)` = `F` followed by the zero letter, whose endpoint norm is the mass of `J`;
for `1 ∈ J` use the complement (230 `mixedMass_compl`). -/
theorem singletMixedGeneric_of_hpaths [CharZero K] (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (hN : 4 ≤ N) (hNe : Even N)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (ha : a none ≠ 0)
    (hpaths : ∀ r ∈ DiskKernelRows.columns (N + 2), ∃ l M t,
      CayleyCollinearInterpolation.hardWord l M t =
          [DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) 1] ++
            r.map (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹)) ∧
        CayleySplitSoft.Physical G (fun j => -(a none * p none j)) l M t) :
    SingletMixedGeneric G p a := by
  have hNm := Nat.even_iff.mp hNe
  have key : ∀ J : Finset ℕ, ShiftRootClassification230.MixedEvenClass N J → 1 ∉ J →
      ShiftRootClassification230.mixedMass G p a (a none)⁻¹ J ≠ 0 := by
    intro J hJ h1
    obtain ⟨hsub, hev, h2, hle⟩ := hJ
    have hJe : J.card % 2 = 0 := Nat.even_iff.mp hev
    have hJ' : J ⊆ Finset.Icc 1 N := by simpa using hsub
    have hperm : ((DiskKernelRows.hardLabels (N + 2)).filter (fun i => !decide (i ∈ J)) ++
        (DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J))).Perm
        (DiskKernelRows.hardLabels (N + 2)) :=
      List.perm_append_comm.trans (List.filter_append_perm _ _)
    have hr : ((DiskKernelRows.hardLabels (N + 2)).filter (fun i => !decide (i ∈ J)) ++
        (DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J))) ∈
        DiskKernelRows.columns (N + 2) :=
      List.mem_permutations'.mpr hperm
    have hFnd : ((DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J))).Nodup :=
      (ShiftRootClassification230.nodup_hardLabels (N + 2)).filter _
    have hFJ : ((DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J))).toFinset =
        J := by
      rw [ShiftRootClassification230.toFinset_filter_mem (by omega) J hJ']
      exact Finset.erase_eq_of_notMem h1
    have hFlen : ((DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J))).length =
        J.card := by
      rw [← List.toFinset_card_of_nodup hFnd, hFJ]
    have hRF : ((DiskKernelRows.hardLabels (N + 2)).filter (fun i => !decide (i ∈ J))).length +
        ((DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J))).length = N - 1 := by
      rw [← List.length_append, hperm.length_eq,
        PositionalDenominatorDictionary220.length_hardLabels]
      omega
    have hcard : J.card = N + 2 - 2 - (N + 2 - 2 - J.card) := by omega
    obtain ⟨l, M, t, hH, hP⟩ := hpaths _ hr
    have hHk : CayleyCollinearInterpolation.hardWord l M t =
        (1 :: ((DiskKernelRows.hardLabels (N + 2)).filter (fun i => !decide (i ∈ J)) ++
          (DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J)))).map
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹)) := by
      rw [hH]
      simp
    have hHlen : (CayleyCollinearInterpolation.hardWord l M t).length = N := by
      rw [hHk, List.length_map, List.length_cons, List.length_append]
      omega
    have hint := hP.domain.interval (N - J.card) (J.card + 1) (by omega) (by omega)
      (by rw [hHlen]; omega) (by rw [hHlen]; omega) (by rw [hHlen]; omega)
      (by rw [hHlen]; omega)
    rw [List.map_take, List.map_drop, word_endpoint_eq _ _ _ _ _ hHk] at hint
    have hseg := ShiftRootClassification230.seg_append_last_right
      (1 :: ((DiskKernelRows.hardLabels (N + 2)).filter (fun i => !decide (i ∈ J)) ++
        (DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J))))
      (fun i => atZero (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) i))
      (0 : ι → K) (N - J.card) (J.card + 1)
      (by rw [List.length_cons, List.length_append]; omega) (by omega)
    have hdrop : (1 :: ((DiskKernelRows.hardLabels (N + 2)).filter (fun i => !decide (i ∈ J)) ++
        (DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J)))).drop
          (N - J.card) =
        (DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J)) := by
      rw [← List.cons_append]
      exact List.drop_left' (by rw [List.length_cons]; omega)
    have hseg2 : ((((1 :: ((DiskKernelRows.hardLabels (N + 2)).filter
        (fun i => !decide (i ∈ J)) ++
          (DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J)))).map
        (fun i => atZero (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) i)) ++
          [(0 : ι → K)]).drop (N - J.card)).take (J.card + 1)) =
        ((1 :: ((DiskKernelRows.hardLabels (N + 2)).filter (fun i => !decide (i ∈ J)) ++
          (DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J)))).drop
            (N - J.card)).map
          (fun i => atZero (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) i)) ++
          [(0 : ι → K)] := hseg
    rw [hseg2, hdrop] at hint
    have hsum : (((DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J))).map
        (fun i => atZero (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) i)) ++
          [(0 : ι → K)]).sum =
        atZero (((DiskKernelRows.hardLabels (N + 2)).filter (fun i => decide (i ∈ J))).map
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹))).sum := by
      rw [List.sum_append, List.sum_singleton, add_zero, ← zero_sum, List.map_map]
      rfl
    unfold CayleyTrees.prop CayleyTrees.total at hint
    rw [hsum, ShiftRootClassification230.hard_block_mass G p a _ hFnd,
      hFJ] at hint
    rw [mixedMass_singlet G p a ha]
    exact hint
  intro J hJ
  by_cases h1 : 1 ∈ J
  · obtain ⟨hsub, hev, h2, hle⟩ := hJ
    rw [← ShiftRootClassification230.mixedMass_compl G p a hshift _ J hsub]
    have hc := PositionalDenominatorDictionary220.card_Icc_sdiff (n := N + 2) hsub
    obtain ⟨m, hm⟩ := hev
    refine key _ ⟨Finset.sdiff_subset, ?_, ?_, ?_⟩ ?_
    · rw [hc]
      exact Nat.even_iff.mpr (by omega)
    · rw [hc]
      omega
    · rw [hc]
      omega
    · intro h
      exact (Finset.mem_sdiff.mp h).2 h1
  · exact key J hJ h1

end

end

end YMEYM.SingletCubicZero235
