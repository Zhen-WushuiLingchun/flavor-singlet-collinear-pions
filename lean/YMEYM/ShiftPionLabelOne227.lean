import YMEYM.ShiftFieldInterfaces226
import YMEYM.PhysicalPionSource169
import YMEYM.ActualShiftHalfParent209
import YMEYM.DiskFirstDifference

/-!
# The first-pion Adler zero of the actual shifted disk source (component 227)

Component 226 reduced the `hpion` field of 031's `DiskShiftFamily.DiskShiftInputs` to the expansion
statement

  (F)  `∀ i : Fin N, ∃ A, εr (a (some i))⁻¹ (diskAz family G p a) = inclusion (X * A)`.

This file proves (F) **for the single label `some ⟨0, _⟩`** (the one-based hard label `1`), by
instantiating the frozen 169 theorem `PhysicalPionSource169.actual_source_zero` on the 031 shift
path at `z = (a (some ⟨0, _⟩))⁻¹ + X`, through 209's dictionary
`ActualShiftHalfParent209.actual_shift_source_dictionary`.

* **A (I1)** kinematics of the shift path: every shifted momentum is a power-series multiple of the
  constant lift of the original one (`shiftSeries_eq_smul`), hence null if the original is null
  (`shift_leg_null`, `shift_parent_null`); the path is conserved (`shift_conserve`); the first hard
  leg is soft at the pion point (`shift_first_leg_eq`, `shift_first_leg_soft`).
* **B (I2)** `pairing_specializes`: a pairing of lifted power-series vectors specializes to the
  pairing of the endpoint vectors.
* **C** a congruence lemma (the 029 disk source reads its leg function only on the labels
  `1, …, n-2`), the identification of 203's `sourceAlong` with the disk source on the equal-split
  legs `legS`, and the general power-series-path form `sourceAlong_specializes_zero` of 169.
* **D (I3/I4)** `hpion_label_one_of_generic` (packet form), `hpion_label_one_of_pairing` (with
  `hne` replaced by the undeformed pairing condition `B(p₁, p_none) ≠ 0`, via `hne_of_pairing`),
  `hpion_label_one_of_endpoint` (in addition `hother` stated on the explicit endpoint legs, via
  `atZero_legS_shift`), the `ShiftWitness` conveniences, the 031 field shape
  `hpion_label_one_dvd` through 226's `hpion_of_expansion`, and
  `hpion_expansions_of_other_labels`, which reduces 226's all-label (F) to its restriction to the
  labels `i ≠ ⟨0, _⟩` (the exact residual, taken as the hypothesis `hrest`).

**Hypotheses.**  Besides the 031 shift data (`hshift`, `a (some ⟨0,_⟩) ≠ 0`), nullness of the
original momenta and symmetry of `G`, the theorems assume `4 ≤ N`, `Even N` (the parity is
required by 169, which needs `Even n` for `n = N + 2`; it is not in the packet's I3 display), the
first-leg/parent pairing condition `hne` (or its undeformed form `hB`), and the endpoint channel
genericity `hother` (verbatim the 169 hypothesis on the endpoint legs).  None of them is a
statement about the value, regularity or zeros of the source.

**Not proved.**  (F) for the labels `some i`, `i ≠ ⟨0, _⟩`: the 029 disk source is not manifestly
cyclic in the hard labels and 166/169 are proved for the root label only.  `hne`, `hother` are
generic-shift obligations (node I) and remain hypotheses.  No paper statement is proved here, and
Theorem 1 of the paper remains open.
-/

set_option autoImplicit false

namespace YMEYM.ShiftPionLabelOne227

noncomputable section

open ChiralSoftRegular DiskKernelRows DiskPeriodBG PhysicalMassDictionary160
open DiskActualPeriodSpecialization

/-! ### A. The shift path (I1) -/

section

variable {K : Type*} [Field K] {ι : Type*}

/-- The 028 shifted momentum at `z = b + X` is the power-series multiple
`C (1 - b a) - X C a` of the constant lift of the original momentum. -/
theorem shiftSeries_eq_smul {I : Type*} (p : I → ι → K) (a : I → K) (b : K) (o : I) :
    SourceShiftSoft.shiftSeries p a b o =
      (PowerSeries.C (1 - b * a o) - PowerSeries.X * PowerSeries.C (a o)) •
        (fun j => PowerSeries.C (p o j)) := by
  funext j
  simp only [SourceShiftSoft.shiftSeries, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

/-- The scalar `C (1 - b x) - X C x` is never the zero power series. -/
theorem shiftCoeff_ne_zero (x b : K) :
    PowerSeries.C (1 - b * x) - PowerSeries.X * PowerSeries.C x ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff (0 + 1)) h
  have h0 := congrArg (PowerSeries.coeff 0) h
  rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, map_zero] at h1
  rw [map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_C, map_zero, sub_zero] at h0
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, zero_sub, neg_eq_zero,
    PowerSeries.coeff_zero_C] at h1
  rw [h1, mul_zero, sub_zero] at h0
  exact one_ne_zero h0

/-- The 029 one-based leg `1` of a 028 configuration is its first hard momentum. -/
theorem kOf_one {V : Type*} [Zero V] {N : ℕ} (s : Option (Fin N) → ι → V) (h : 0 < N) :
    DiskShiftFamily.kOf s 1 = s (some ⟨0, h⟩) := by
  rw [DiskShiftFamily.kOf, dite_eq_left ⟨le_refl 1, h⟩]

variable [Fintype ι] [DecidableEq ι]

/-- The power-series pairing of constant lifts is the lift of the pairing. -/
theorem seriesMetric_C (G : Matrix ι ι K) (u v : ι → K) :
    seriesMetric G (fun j => PowerSeries.C (u j)) (fun j => PowerSeries.C (v j)) =
      PowerSeries.C (Matrix.toBilin' G u v) := by
  simp [seriesMetric, Matrix.toBilin'_apply]

/-- Pairings of the shifted momenta. -/
theorem seriesMetric_shiftSeries {I : Type*} (G : Matrix ι ι K) (p : I → ι → K) (a : I → K)
    (b : K) (o o₂ : I) :
    seriesMetric G (SourceShiftSoft.shiftSeries p a b o) (SourceShiftSoft.shiftSeries p a b o₂) =
      ((PowerSeries.C (1 - b * a o) - PowerSeries.X * PowerSeries.C (a o)) *
        (PowerSeries.C (1 - b * a o₂) - PowerSeries.X * PowerSeries.C (a o₂))) *
        PowerSeries.C (Matrix.toBilin' G (p o) (p o₂)) := by
  rw [shiftSeries_eq_smul, shiftSeries_eq_smul]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, seriesMetric_C]
  ring

/-- A shifted momentum is null along the whole path if the original momentum is null. -/
theorem shift_null {I : Type*} (G : Matrix ι ι K) (p : I → ι → K) (a : I → K) (b : K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (o : I) :
    seriesMetric G (SourceShiftSoft.shiftSeries p a b o) (SourceShiftSoft.shiftSeries p a b o) =
      0 := by
  rw [seriesMetric_shiftSeries, hnull o, map_zero, mul_zero]

/-- **I1 (hard legs null).**  Every one-based leg of the shift path is null (the legs outside
`1..N` are `0`). -/
theorem shift_leg_null {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (i : ℕ) :
    seriesMetric G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b) i)
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b) i) = 0 := by
  simp only [DiskShiftFamily.kOf]
  split
  · exact shift_null G p a b hnull _
  · simp

/-- **I1 (parent null).** -/
theorem shift_parent_null {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) :
    seriesMetric G (SourceShiftSoft.shiftSeries p a b none)
      (SourceShiftSoft.shiftSeries p a b none) = 0 :=
  shift_null G p a b hnull none

omit [Fintype ι] [DecidableEq ι] in
/-- The one-based hard labels `1 :: hardLabels (N + 2)` are `1, …, N`. -/
theorem hardLabels_cons_eq {N : ℕ} (hN : 1 ≤ N) :
    1 :: hardLabels (N + 2) = (List.range N).map (· + 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, hardLabels,
    show M + 1 + 2 - 3 = M by omega, List.range'_eq_map_range, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- The 029 sum over the one-based hard labels plus the parent is the 028 sum over
`Option (Fin N)`. -/
theorem sum_labels_kOf {M : Type*} [AddCommMonoid M] {N : ℕ} (s : Option (Fin N) → ι → M) :
    ((1 :: hardLabels (N + 2)).map (DiskShiftFamily.kOf s)).sum + s none = ∑ o, s o := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp [hardLabels, DiskShiftFamily.kOf]
    rfl
  · rw [hardLabels_cons_eq hpos, List.map_map, Fintype.sum_option, add_comm]
    congr 1
    rw [Function.comp_def, DiskShiftFamily.range_map_kOf s, Fin.sum_univ_def]
    simp only [DiskShiftFamily.hardWord, List.map_map, Function.comp_def]

omit [Fintype ι] [DecidableEq ι] in
/-- The shifted momenta sum to zero for every `b` (conservation of the 031 shift). -/
theorem sum_shiftSeries {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (b : K) :
    ∑ o, SourceShiftSoft.shiftSeries p a b o = 0 := by
  funext j
  have hb := congrFun (hshift b) j
  have h0 := congrFun (hshift 0) j
  have h1 := congrFun (hshift 1) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero_mul, sub_zero, one_mul,
    Pi.zero_apply] at hb h0 h1
  have ha : ∑ i, a i * p i j = 0 := by
    have hs : ∑ i, a i * p i j = ∑ i, p i j - ∑ i, (1 - a i) * p i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hs, h0, h1, sub_zero]
  have hC : ∑ o, SourceShiftSoft.shiftSeries p a b o j =
      PowerSeries.C (∑ i, (1 - b * a i) * p i j) -
        PowerSeries.X * PowerSeries.C (∑ i, a i * p i j) := by
    simp only [SourceShiftSoft.shiftSeries, Finset.sum_sub_distrib, map_sum, Finset.mul_sum]
  rw [Finset.sum_apply, hC, hb, ha, map_zero, mul_zero, sub_zero, Pi.zero_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- **I1 (conservation).**  The one-based hard legs and the parent of the shift path sum to
zero. -/
theorem shift_conserve {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (b : K) :
    CayleyTrees.total ((1 :: hardLabels (N + 2)).map
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))) +
      SourceShiftSoft.shiftSeries p a b none = 0 := by
  have h := sum_labels_kOf (SourceShiftSoft.shiftSeries p a b)
  rw [sum_shiftSeries p a hshift b] at h
  simpa only [CayleyTrees.total] using h

omit [Fintype ι] [DecidableEq ι] in
/-- **I1 (first leg at the pion point).**  At `b₁ = (a (some ⟨0,_⟩))⁻¹` the first hard leg is
`-X` times the constant lift of `a₁ • p₁`. -/
theorem shift_first_leg_eq {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (h : 0 < N) (ha : a (some ⟨0, h⟩) ≠ 0) :
    DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some ⟨0, h⟩))⁻¹) 1 =
      fun j => -(PowerSeries.X * PowerSeries.C (a (some ⟨0, h⟩) * p (some ⟨0, h⟩) j)) := by
  rw [kOf_one _ h]
  funext j
  simp only [SourceShiftSoft.shiftSeries, inv_mul_cancel₀ ha, sub_self, zero_mul, map_zero,
    zero_sub]

omit [Fintype ι] [DecidableEq ι] in
/-- **I1 (first leg soft).** -/
theorem shift_first_leg_soft {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (h : 0 < N) (ha : a (some ⟨0, h⟩) ≠ 0) :
    atZero (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some ⟨0, h⟩))⁻¹) 1) = 0 := by
  rw [kOf_one _ h, SourceShiftSoft.atZero_shiftSeries, inv_mul_cancel₀ ha, sub_self, zero_smul]

end

/-! ### B. Specialization of pairings (I2) -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **I2.**  The Laurent pairing of two lifted power-series vectors specializes to the pairing of
their endpoint values. -/
theorem pairing_specializes (G : Matrix ι ι K) (u v : ι → PowerSeries K) :
    CayleySoftRegular.Specializes (metric G (lift u) (lift v))
      (Matrix.toBilin' G (atZero u) (atZero v)) :=
  ⟨seriesMetric G u v, (metric_lift G u v).symm, metric_zero G u v⟩

/-- Symmetry of `toBilin' G` gives symmetry of the matrix entries. -/
theorem entry_symm_of_bilin (G : Matrix ι ι K)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v) (i j : ι) : G i j = G j i := by
  have h := hG (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.toBilin'_apply, Pi.single_apply] using h

/-- Symmetry of the Laurent metric (169's `hD`) from symmetry of `toBilin' G`. -/
theorem metric_symm (G : Matrix ι ι K)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (u v : ι → LaurentSeries K) : metric G u v = metric G v u := by
  simp only [metric, Matrix.toBilin'_apply, Matrix.map_apply]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [entry_symm_of_bilin G hG j i]
  ring

end

/-! ### C. The disk source reads its legs only on `1..n-2`; the general path form of 169 -/

section

variable {L V : Type*} [Field L] [CharZero L] [AddCommGroup V] [Module L V]

omit [CharZero L] in
/-- The equal-split legs depend on `k` only through the labels `1..n-2`. -/
theorem endpointLegN_congr (k k₂ : ℕ → V) (P : V) (n : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ n - 2 → k i = k₂ i) :
    DiskSource.endpointLegN L k P n = DiskSource.endpointLegN L k₂ P n := by
  funext i
  by_cases hi : 1 ≤ i ∧ i ≤ n - 2
  · simp only [DiskSource.endpointLegN, ite_eq_left hi, h i hi.1 hi.2]
  · simp only [DiskSource.endpointLegN, ite_eq_right hi]

omit [CharZero L] in
/-- The Mandelstam table depends on `k` only through the labels `1..n-2`. -/
theorem mandelstam_congr (B : LinearMap.BilinForm L V) (k k₂ : ℕ → V) (P : V) (n : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ n - 2 → k i = k₂ i) :
    DiskSource.mandelstam B k P n = DiskSource.mandelstam B k₂ P n := by
  funext i j
  simp only [DiskSource.mandelstam]
  rw [endpointLegN_congr (L := L) k k₂ P n h]

omit [CharZero L] in
/-- On a basis column the Cayley vector depends on `k` only through the labels `1..n-2`. -/
theorem Cvec_congr (B : LinearMap.BilinForm L V) (k k₂ : ℕ → V) (P : V) (n : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ n - 2 → k i = k₂ i) (hn : 3 ≤ n) (r : List ℕ) (hr : r ∈ columns n) :
    DiskSource.Cvec B k P n r = DiskSource.Cvec B k₂ P n r := by
  have hr2 : ∀ i ∈ r, k i = k₂ i := by
    intro i hi
    have hmem : i ∈ hardLabels n := (List.mem_permutations'.mp hr).subset hi
    simp only [hardLabels, List.mem_range'_1] at hmem
    exact h i (by omega) (by omega)
  simp only [DiskSource.Cvec, h 1 le_rfl (by omega), List.map_congr_left hr2]

omit [CharZero L] in
/-- The canonical disk source reads its vector argument only on the basis columns. -/
theorem diskSourceCanonical_congr (n : ℕ) (s : ℕ → ℕ → L) (P2 : List ℕ → List ℕ → L)
    (C C₂ : List ℕ → L) (hC : ∀ r ∈ columns n, C r = C₂ r) :
    diskSourceCanonical n s P2 C = diskSourceCanonical n s P2 C₂ := by
  have h1 : ((columns n).map fun r => K3row n s r * C r) =
      (columns n).map fun r => K3row n s r * C₂ r :=
    List.map_congr_left fun r hr => by rw [hC r hr]
  have h2 : ∀ r, ((columns n).map fun r2 => P2 r r2 * C r2) =
      (columns n).map fun r2 => P2 r r2 * C₂ r2 :=
    fun r => List.map_congr_left fun r2 hr2 => by rw [hC r2 hr2]
  simp only [diskSourceCanonical, h1, h2]

omit [CharZero L] in
/-- **The 029 disk source depends on its leg function only through the labels `1..n-2`.** -/
theorem diskSource_congr (B : LinearMap.BilinForm L V) (k k₂ : ℕ → V) (P : V) (n : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ n - 2 → k i = k₂ i) (hn : 3 ≤ n) (P2 : List ℕ → List ℕ → L) :
    DiskSource.diskSource B k P n P2 = DiskSource.diskSource B k₂ P n P2 := by
  unfold DiskSource.diskSource
  rw [mandelstam_congr B k k₂ P n h]
  exact diskSourceCanonical_congr n _ P2 _ _ fun r hr => Cvec_congr B k k₂ P n h hn r hr

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem lift_add_vec (u v : ι → PowerSeries K) : lift (u + v) = lift u + lift v := by
  funext j
  simp [lift]

/-- 203's `sourceAlong` is the literal disk source on the power-series equal-split legs `legS`. -/
theorem sourceAlong_eq_legS (G : Matrix ι ι K) (k : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : 3 ≤ n) :
    ActualSourceCutSpecialization203.sourceAlong G k Q n =
      DiskSource.diskSource (metric G) (fun i => lift (DiskShiftFamily.legS k Q n i)) (lift Q) n
        (actualPeriod (LaurentSeries K) n
          (DiskSource.mandelstam (metric G) (fun i => lift (DiskShiftFamily.legS k Q n i))
            (lift Q) n)) := by
  have h : ∀ i, 1 ≤ i → i ≤ n - 2 → lift (k i) = lift (DiskShiftFamily.legS k Q n i) := by
    intro i h1 h2
    simp only [DiskShiftFamily.legS, ite_eq_left (And.intro h1 h2)]
  unfold ActualSourceCutSpecialization203.sourceAlong
  rw [mandelstam_congr (metric G) _ _ (lift Q) n h, diskSource_congr (metric G) _ _ (lift Q) n h hn]

/-- **169 on a power-series path.**  The actual polynomial-period disk source `sourceAlong` of a
null conserved power-series path whose first hard leg is soft specializes to `0`, under the
first-leg/parent pairing condition `hne` and the endpoint channel genericity `hother` (169's
hypothesis on the endpoint equal-split legs). -/
theorem sourceAlong_specializes_zero (G : Matrix ι ι K) (k : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : 6 ≤ n) (he : Even n)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hx : atZero (k 1) = 0)
    (hknull : ∀ i, 1 ≤ i → i ≤ n - 2 → seriesMetric G (k i) (k i) = 0)
    (hQ : seriesMetric G Q Q = 0)
    (hc : CayleyTrees.total ((1 :: hardLabels n).map k) + Q = 0)
    (hne : metric G (lift (k 1)) (lift Q) ≠ 0)
    (hother : ∀ r ∈ columns n, ∀ T : List ℕ,
      T.Sublist (r ++ [n - 1]) → 2 ≤ T.length →
      T.length < (r ++ [n - 1]).length → ¬ T.Perm r →
      sA (pairTable (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS k Q n i))) T ≠ 0) :
    CayleySoftRegular.Specializes (ActualSourceCutSpecialization203.sourceAlong G k Q n) 0 := by
  have hleg : ∀ i, 1 ≤ i → i ≤ n - 2 → DiskShiftFamily.legS k Q n i = k i := by
    intro i h1 h2
    simp only [DiskShiftFamily.legS, ite_eq_left (And.intro h1 h2)]
  have hbound : ∀ i ∈ 1 :: hardLabels n, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · simp only [hardLabels, List.mem_range'_1] at hi
      omega
  rw [sourceAlong_eq_legS G k Q n (by omega)]
  refine PhysicalPionSource169.actual_source_zero (Matrix.toBilin' G) (metric G)
    (fun i => atZero (DiskShiftFamily.legS k Q n i)) (fun i => lift (DiskShiftFamily.legS k Q n i))
    (lift Q) n hn he hG (metric_symm G hG)
    (fun i j => pairing_specializes G _ _) ?_ ?_ ?_ ?_ ?_ ?_ hother
  · -- hx
    simp only [hleg 1 le_rfl (by omega), hx]
  · -- hqnull
    intro i hi
    obtain ⟨h1, h2⟩ := hbound i hi
    simp only [hleg i h1 h2, metric_lift, hknull i h1 h2, map_zero]
  · -- hP
    rw [metric_lift, hQ, map_zero]
  · -- hc
    have hmap : ((hardLabels n).map fun i => lift (DiskShiftFamily.legS k Q n i)) =
        ((hardLabels n).map k).map lift := by
      rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      obtain ⟨h1, h2⟩ := hbound i (List.mem_cons_of_mem 1 hi)
      simp only [Function.comp_apply, hleg i h1 h2]
    rw [hmap, lift_sum, hleg 1 le_rfl (by omega), ← lift_add_vec, ← lift_add_vec]
    have hc2 : k 1 + ((hardLabels n).map k).sum + Q = 0 := by
      simpa only [CayleyTrees.total, List.map_cons, List.sum_cons, add_assoc] using hc
    rw [hc2]
    exact DiskShiftFamily.lift_zero
  · -- hne
    simpa only [hleg 1 le_rfl (by omega)] using hne
  · -- hqa
    have hl : DiskShiftFamily.legS k Q n (n - 1) = DiskShiftFamily.halfVec Q := by
      simp only [DiskShiftFamily.legS, ite_eq_right (show ¬(1 ≤ n - 1 ∧ n - 1 ≤ n - 2) by omega),
        true_or, ite_true]
    simp only [hl]
    exact DiskShiftFamily.lift_halfVec Q

omit [CharZero K] in
/-- A Laurent series specializing to `0` is `X` times a power series. -/
theorem exists_X_mul_of_specializes_zero (S : LaurentSeries K)
    (h : CayleySoftRegular.Specializes S 0) :
    ∃ A : PowerSeries K, S = inclusion (PowerSeries.X * A) := by
  obtain ⟨A, hA, h0⟩ := h
  obtain ⟨B, hB⟩ := PowerSeries.X_dvd_iff.mpr h0
  exact ⟨B, by rw [← hA, hB]⟩

end

/-! ### D. The label-1 Adler zero on the 031 shift (I3, I4) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **I3 (packet form).**  Expansion statement (F) of 226 for the first hard label
`some ⟨0, _⟩`: the actual shifted disk source vanishes to first order at `(a (some ⟨0,_⟩))⁻¹`.
Hypotheses: 031 shift data, nullness, symmetry, `4 ≤ N`, `Even N`, the first-leg/parent pairing
condition `hne` and the endpoint channel genericity `hother` (both on the shift path only). -/
theorem hpion_label_one_of_generic (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hN : 4 ≤ N) (he : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (ha : a (some ⟨0, by omega⟩) ≠ 0)
    (hne : metric G
        (lift (DiskShiftFamily.kOf
          (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹) 1))
        (lift (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹ none)) ≠ 0)
    (hother : ∀ r ∈ columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      sA (pairTable (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹))
        (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some ⟨0, by omega⟩))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X * A) := by
  apply exists_X_mul_of_specializes_zero
  rw [ActualShiftHalfParent209.actual_shift_source_dictionary]
  have hN1 : N + 2 - 1 = N + 1 := by omega
  refine sourceAlong_specializes_zero G _ _ (N + 2) (by omega) (he.add even_two) hG
    (shift_first_leg_soft p a (by omega) ha) (fun i _ _ => shift_leg_null G p a _ hnull i)
    (shift_parent_null G p a _ hnull) (shift_conserve p a hshift _) hne ?_
  rw [hN1]
  exact hother

omit [CharZero K] in
/-- The first-leg/parent pairing condition `hne` of I3 follows from the undeformed endpoint
pairing `B(p₁, p_none) ≠ 0` (no condition on `a` is needed: the shift scalars
`C (1 - b a) - X C a` are nonzero power series). -/
theorem hne_of_pairing (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (h : 0 < N)
    (hB : Matrix.toBilin' G (p (some ⟨0, h⟩)) (p none) ≠ 0) :
    metric G
        (lift (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some ⟨0, h⟩))⁻¹) 1))
        (lift (SourceShiftSoft.shiftSeries p a (a (some ⟨0, h⟩))⁻¹ none)) ≠ 0 := by
  rw [kOf_one _ h, metric_lift, seriesMetric_shiftSeries]
  intro h0
  have h1 := SourceShiftSoft.inclusion_injective (h0.trans (map_zero _).symm)
  refine mul_ne_zero (mul_ne_zero (shiftCoeff_ne_zero _ _) (shiftCoeff_ne_zero _ _)) ?_ h1
  intro hC
  apply hB
  simpa using congrArg PowerSeries.constantCoeff hC

/-- **I3 with the undeformed pairing condition** `B(p₁, p_none) ≠ 0` in place of `hne`. -/
theorem hpion_label_one_of_pairing (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hN : 4 ≤ N) (he : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (ha : a (some ⟨0, by omega⟩) ≠ 0)
    (hB : Matrix.toBilin' G (p (some ⟨0, by omega⟩)) (p none) ≠ 0)
    (hother : ∀ r ∈ columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      sA (pairTable (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹))
        (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some ⟨0, by omega⟩))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X * A) :=
  hpion_label_one_of_generic G p a hN he hG hnull hshift ha
    (hne_of_pairing G p a (by omega) hB) hother

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The endpoint equal-split legs of the shift path at `b` are the equal-split legs of the
undeformed configuration `(1 - b a o) • p o` (so `hother` is a condition on `K`-momenta only). -/
theorem atZero_legS_shift (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (n i : ℕ) :
    atZero (DiskShiftFamily.legS (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) n i) =
      DiskSource.endpointLegN K (DiskShiftFamily.kOf fun o => (1 - b * a o) • p o)
        ((1 - b * a none) • p none) n i := by
  have hk : (fun i => atZero (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b) i)) =
      DiskShiftFamily.kOf fun o => (1 - b * a o) • p o := by
    rw [DiskShiftFamily.kOf_comp atZero DiskShiftFamily.atZero_zero]
    congr 1
    funext o
    exact SourceShiftSoft.atZero_shiftSeries p a b o
  rw [← DiskShiftFamily.endpointLegN_atZero, hk, SourceShiftSoft.atZero_shiftSeries]

/-- **I3, fully endpoint form.**  Both remaining hypotheses are stated on the undeformed endpoint
configuration `(1 - b₁ a o) • p o` at `b₁ = (a (some ⟨0,_⟩))⁻¹`: the pairing `hB` and the
channel genericity `hother` on its equal-split legs. -/
theorem hpion_label_one_of_endpoint (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hN : 4 ≤ N) (he : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (ha : a (some ⟨0, by omega⟩) ≠ 0)
    (hB : Matrix.toBilin' G (p (some ⟨0, by omega⟩)) (p none) ≠ 0)
    (hother : ∀ r ∈ columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      sA (pairTable (Matrix.toBilin' G) (DiskSource.endpointLegN K
        (DiskShiftFamily.kOf fun o => (1 - (a (some ⟨0, by omega⟩))⁻¹ * a o) • p o)
        ((1 - (a (some ⟨0, by omega⟩))⁻¹ * a none) • p none) (N + 2))) T ≠ 0) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some ⟨0, by omega⟩))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X * A) := by
  refine hpion_label_one_of_pairing G p a hN he hG hnull hshift ha hB ?_
  intro r hr T hT h2 hlt hperm
  have hfun : (fun i => atZero (DiskShiftFamily.legS
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹))
        (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i)) =
      DiskSource.endpointLegN K
        (DiskShiftFamily.kOf fun o => (1 - (a (some ⟨0, by omega⟩))⁻¹ * a o) • p o)
        ((1 - (a (some ⟨0, by omega⟩))⁻¹ * a none) • p none) (N + 2) :=
    funext fun i => atZero_legS_shift p a _ (N + 2) i
  rw [hfun]
  exact hother r hr T hT h2 hlt hperm

/-- **I4 (convenience, `hne` form).**  I3 for a 031 `ShiftWitness`. -/
theorem hpion_label_one_of_witness (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (he : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hne : metric G
        (lift (DiskShiftFamily.kOf
          (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹) 1))
        (lift (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹ none)) ≠ 0)
    (hother : ∀ r ∈ columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      sA (pairTable (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹))
        (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠
          0) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a (some ⟨0, by omega⟩))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        inclusion (PowerSeries.X * A) :=
  hpion_label_one_of_generic G p s.a hN he hG hnull s.hshift (s.ha0 _) hne hother

/-- **I4 (convenience, endpoint form).**  `hpion_label_one_of_endpoint` for a 031
`ShiftWitness`. -/
theorem hpion_label_one_of_witness_endpoint (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (he : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hB : Matrix.toBilin' G (p (some ⟨0, by omega⟩)) (p none) ≠ 0)
    (hother : ∀ r ∈ columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      sA (pairTable (Matrix.toBilin' G) (DiskSource.endpointLegN K
        (DiskShiftFamily.kOf fun o => (1 - (s.a (some ⟨0, by omega⟩))⁻¹ * s.a o) • p o)
        ((1 - (s.a (some ⟨0, by omega⟩))⁻¹ * s.a none) • p none) (N + 2))) T ≠ 0) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a (some ⟨0, by omega⟩))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        inclusion (PowerSeries.X * A) :=
  hpion_label_one_of_endpoint G p s.a hN he hG hnull s.hshift (s.ha0 _) hB hother

/-- **The 031 `hpion` field at the label `⟨0, _⟩`** (through 226's `hpion_of_expansion`): for any
polynomial numerator `numDisk` of the actual shifted disk source over `cden`, the pion point of the
first hard label is a root. -/
theorem hpion_label_one_dvd (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (numDisk : Polynomial K)
    (hrep : algebraMap (Polynomial K) (RatFunc K) numDisk =
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hN : 4 ≤ N) (he : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (ha : a (some ⟨0, by omega⟩) ≠ 0)
    (hne : metric G
        (lift (DiskShiftFamily.kOf
          (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹) 1))
        (lift (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹ none)) ≠ 0)
    (hother : ∀ r ∈ columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      sA (pairTable (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹))
        (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0) :
    (Polynomial.X - Polynomial.C (a (some ⟨0, by omega⟩))⁻¹) ∣ numDisk := by
  obtain ⟨A, hA⟩ := hpion_label_one_of_generic G p a hN he hG hnull hshift ha hne hother
  exact ShiftFieldInterfaces226.hpion_of_expansion G p a numDisk hrep ⟨0, by omega⟩ A hA

/-- **The exact residual of 226's (F).**  Under the hypotheses of I3, 226's expansion hypothesis
`hpion` (for all labels) is equivalent to its restriction `hrest` to the labels
`i ≠ ⟨0, _⟩`; `hrest` is **not** proved here. -/
theorem hpion_expansions_of_other_labels (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hN : 4 ≤ N) (he : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (ha : a (some ⟨0, by omega⟩) ≠ 0)
    (hne : metric G
        (lift (DiskShiftFamily.kOf
          (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹) 1))
        (lift (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹ none)) ≠ 0)
    (hother : ∀ r ∈ columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      sA (pairTable (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹))
        (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0)
    (hrest : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X * A)) :
    ∀ i : Fin N, ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X * A) := by
  intro i
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    exact hpion_label_one_of_generic G p a hN he hG hnull hshift ha hne hother
  · exact hrest i hi

end

end

end YMEYM.ShiftPionLabelOne227
