import YMEYM.ReducedDenominatorBridge221
import YMEYM.HardChannelSimplePole223

/-!
# 228 — the (R1) and (R3) clauses on the 031 shift from endpoint genericity

Component 221 reduced the `hrep` field of `DiskShiftFamily.DiskShiftInputs` for the actual shifted
disk source `diskAz DiskActualPeriodFamily.family G p a` to two root-regularity inputs: `hreg`
(a power-series expansion at every root of the 143 presentation polynomial `Dp` outside `chan`) and
`hsimple` (at most a simple pole at every root in `chan`).

On the 031 shift path `q := kOf (shiftSeries p a b)`, `Q := shiftSeries p a b none`, `n := N + 2`
this file

* **J1** derives the kinematic hypotheses of 204/209/220/223 (`hsymm`, `hKnull`, `hPnull`,
  `hConserve`) from the shift data alone: symmetry of `G`, nullness of every `p o` and the
  conserved-shift identity `∀ z, ∑ o, (1 - z * a o) • p o = 0` (031 `ShiftWitness.hshift`);
* **J2** states the (R1) clause at a half-parent root with only endpoint genericity (220
  `HardGeneric`, `MixedGeneric`), the simple half-parent cut and the shift data as hypotheses
  (209 + 220 B1–B3 + J1);
* **J3** states the (R3) clause at a hard root with only endpoint genericity (223
  `HardGenericExcept`, `MixedGenericAll`), the simple hard cut and the shift data (223 + J1);
* **J4** packages the root data of both kinds as `GenericRootData` and applies 221
  `hrep_of_root_regularity`;
* **J5** (auxiliary finding about the J4 interface) proves that every pion point
  `(a (some x))⁻¹` with `a (some x) ≠ 0` is a zero of the presentation polynomial (a soft channel
  of `N − 1` hard labels is a 143 factor) and that `GenericRootData` fails at such a root; hence
  `GenericRootData` is false for every 031 `ShiftWitness` with `Dp ≠ 0` (`N ≥ 4` even).

**`GenericRootData` is false in general.**  A root of `Dp` outside `chan` may be a non-cyclic
hard channel root (node D2), where the required statement is regularity and no half-parent block
exists; J5 shows moreover that the pion points are always such non-half-parent roots.  J4 therefore
closes `hrep` only on shifts all of whose non-physical roots are half-parent roots, and by J5 no
shift with a nonzero hard shift coefficient is of this kind: J4 is vacuous on the genuine 031
domain.  J4 is **not** `hrep`.  No paper statement is proved here and Theorem 1 of the paper
remains open.
-/

set_option autoImplicit false

namespace YMEYM.ShiftRootRegularity228

noncomputable section

open scoped Polynomial
open ChiralSoftRegular DiskKernelRows DiskShiftFamily CayleyTrees
open PositionalDenominatorDictionary220 HardChannelSimplePole223

/-! ### J1a. A label-sum identity (no field needed) -/

section

/-- The root-last hard label list `1 :: hardLabels (N + 2)` sums like `Finset.Icc 1 N` for any
function vanishing outside `{1,…,N}` (uniform in `N`; for `N = 0` both sides are `f 1 = 0`). -/
theorem sum_one_hardLabels_eq_Icc {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M)
    (hf : ∀ i, ¬ (1 ≤ i ∧ i ≤ N) → f i = 0) :
    ((1 :: hardLabels (N + 2)).map f).sum = ∑ i ∈ Finset.Icc 1 N, f i := by
  rw [← List.sum_toFinset f (nodup_one_hardLabels (N + 2))]
  symm
  apply Finset.sum_subset
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [List.mem_toFinset]
    simp only [List.mem_cons, hardLabels, List.mem_range'_1]
    omega
  · intro i _ hi
    apply hf
    rwa [Finset.mem_Icc] at hi

end

/-! ### J1b. The shift kinematics -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- **J1 (literal form).** The 028 power-series momentum of the conserved shift at `z = b + X`. -/
theorem shiftSeries_apply (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (o : Option (Fin N)) :
    SourceShiftSoft.shiftSeries p a b o = fun j =>
      PowerSeries.C ((1 - b * a o) * p o j) - PowerSeries.X * PowerSeries.C (a o * p o j) :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- **J1 (scalar form).** The shifted momentum of letter `o` is the scalar power series
`(1 - b a_o) - a_o X` times the constant vector `p o`. -/
theorem shiftSeries_eq_smul (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (o : Option (Fin N)) :
    SourceShiftSoft.shiftSeries p a b o =
      (PowerSeries.C (1 - b * a o) - PowerSeries.X * PowerSeries.C (a o)) •
        (fun j => PowerSeries.C (p o j)) := by
  funext j
  simp only [SourceShiftSoft.shiftSeries, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- **J1 (endpoint form).** At `X = 0` the shifted momentum is `(1 - b a_o) • p o`. -/
theorem atZero_shift (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (o : Option (Fin N)) :
    atZero (SourceShiftSoft.shiftSeries p a b o) = (1 - b * a o) • p o :=
  SourceShiftSoft.atZero_shiftSeries p a b o

omit [Fintype ι] [DecidableEq ι] in
/-- The endpoint of the 029 one-based assignment of the shifted momenta is the 029 one-based
assignment of the scaled momenta `(1 - b a_o) • p o`. -/
theorem atZero_kOf_shift_apply (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (i : ℕ) :
    atZero (kOf (SourceShiftSoft.shiftSeries p a b) i) = kOf (fun o => (1 - b * a o) • p o) i := by
  have h := congrFun (kOf_comp atZero atZero_zero (SourceShiftSoft.shiftSeries p a b)) i
  rw [h]
  simp only [atZero_shift]

omit [Fintype ι] [DecidableEq ι] in
/-- Function form of `atZero_kOf_shift_apply`. -/
theorem atZero_kOf_shift (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) :
    (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) =
      kOf (fun o => (1 - b * a o) • p o) :=
  funext (atZero_kOf_shift_apply p a b)

/-- Every endpoint label momentum of the shift is null (all labels, not only the hard ones). -/
theorem shift_null_all (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K) (i : ℕ) :
    Matrix.toBilin' G (atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
      (atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) = 0 := by
  rw [atZero_kOf_shift_apply]
  refine DiskFirstDifference.kOf_null G _ (fun o => ?_) i
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hnull o, mul_zero]

/-- **J1 (`hKnull`).** The hard endpoint momenta of the shift are null. -/
theorem shift_hKnull (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K) :
    ∀ i, 1 ≤ i → i ≤ (N + 2) - 2 →
      Matrix.toBilin' G (atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
        (atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) = 0 :=
  fun i _ _ => shift_null_all G p a hnull b i

/-- **J1 (`hPnull`).** The endpoint parent momentum of the shift is null. -/
theorem shift_hPnull (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K) :
    Matrix.toBilin' G (atZero (SourceShiftSoft.shiftSeries p a b none))
      (atZero (SourceShiftSoft.shiftSeries p a b none)) = 0 := by
  rw [atZero_shift]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hnull none, mul_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- **J1 (`hConserve`).** The endpoint of the shift is momentum conserving, from the
conserved-shift identity at `z = b`. -/
theorem shift_hConserve (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (b : K) :
    total (((1 :: hardLabels (N + 2)).map (kOf (SourceShiftSoft.shiftSeries p a b))).map atZero) +
      atZero (SourceShiftSoft.shiftSeries p a b none) = 0 := by
  have hmap : ((1 :: hardLabels (N + 2)).map (kOf (SourceShiftSoft.shiftSeries p a b))).map atZero
      = (1 :: hardLabels (N + 2)).map (kOf (fun o => (1 - b * a o) • p o)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    exact atZero_kOf_shift_apply p a b i
  have hzero : ∀ i, ¬ (1 ≤ i ∧ i ≤ N) → kOf (fun o => (1 - b * a o) • p o) i = 0 := by
    intro i hi
    unfold kOf
    split
    · rename_i h
      exact absurd h hi
    · rfl
  have hsum := DiskFirstDifference.sum_kOf_Icc (fun o => (1 - b * a o) • p o)
  unfold total
  rw [hmap, sum_one_hardLabels_eq_Icc N _ hzero, atZero_shift, hsum]
  exact hshift b

end

/-! ### J2, J3. The (R1) and (R3) clauses from endpoint genericity -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **J2 (core form, `n = N + 2` even and `≥ 4`).** At a simple half-parent cut `I ++ [½Q]` of the
031 shift at `b`, with every hard channel and every mixed channel other than `I`, `Iᶜ` off-shell at
the endpoint, the actual shifted disk source has a power-series expansion at `b`. -/
theorem hreg_half_parent_of_generic_core (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hn : Even (N + 2)) (hn4 : 4 ≤ N + 2)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (I : List ℕ) (hI2 : 2 ≤ I.length) (hsub : I.Subperm (hardLabels (N + 2)))
    (hIodd : (I.length + 1) % 2 = 1)
    (hhard : HardGeneric (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) (N + 2))
    (hmixed : MixedGeneric (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
      (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2) I.toFinset)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G
      (I.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
        [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum
      (I.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
        [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a) = inclusion A := by
  have hKnull := shift_hKnull G p a hnull b
  have hPnull := shift_hPnull G p a hnull b
  have hConserve := shift_hConserve p a hshift b
  exact ActualShiftHalfParent209.actual_shift_half_parent_regular G p a b hn hn4 I hI2 hsub hIodd
    (hpos_of_generic G _ _ (N + 2) hn4 I hsub hConserve hhard hmixed)
    (hother_of_generic G _ _ (N + 2) hn4 I hsub hhard hmixed)
    hG hKnull hPnull hConserve
    (hright_of_generic G _ _ (N + 2) hn4 I hsub hG hKnull hPnull hhard hmixed) U hU hcut

/-- **J2 (packet form).** The (R1) clause of 221 at a half-parent root of the 031 shift, with only
endpoint genericity, the simple cut and the shift data as hypotheses (`N ≥ 4` even). -/
theorem hreg_half_parent_of_generic (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (I : List ℕ) (hI2 : 2 ≤ I.length) (hsub : I.Subperm (hardLabels (N + 2)))
    (hIodd : (I.length + 1) % 2 = 1)
    (hhard : HardGeneric (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) (N + 2))
    (hmixed : MixedGeneric (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
      (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2) I.toFinset)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G
      (I.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
        [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum
      (I.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
        [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a) = inclusion A :=
  hreg_half_parent_of_generic_core G p a b (hNe.add even_two) (by omega) hG hnull hshift I hI2
    hsub hIodd hhard hmixed U hU hcut

/-- **J3 (core form, `n = N + 2` even and `≥ 4`).** At a simple proper hard cut `T` of the 031
shift at `b`, with every other hard channel and every mixed channel `J ∉ {∅, all}` off-shell at
the endpoint, `(z - b) · diskAz` has a power-series expansion at `b`. -/
theorem hsimple_hard_of_generic_core (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hn : Even (N + 2)) (hn4 : 4 ≤ N + 2)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ (N + 2) - 2)
    (hTodd : Odd T.length) (hT3 : 3 ≤ T.length) (hT4 : T.length + 4 ≤ N + 2)
    (hhard : HardGenericExcept (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) (N + 2) T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
      (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum
      (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K, SourceShiftSoft.εr b
      (diskAz DiskActualPeriodFamily.family G p a *
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) = inclusion A :=
  hsimple_of_hard_cut_proper G p a b hn hn4 T hTnd hTb hTodd hT3 hT4 hG
    (shift_hKnull G p a hnull b) (shift_hPnull G p a hnull b) (shift_hConserve p a hshift b)
    hhard hmixed U hU hcut

/-- **J3 (packet form).** The (R3) clause of 221 at a hard root of the 031 shift, with only
endpoint genericity, the simple proper hard cut and the shift data as hypotheses (`N ≥ 4` even). -/
theorem hsimple_hard_of_generic (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ (N + 2) - 2)
    (hTodd : Odd T.length) (hT3 : 3 ≤ T.length) (hT4 : T.length + 4 ≤ N + 2)
    (hhard : HardGenericExcept (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) (N + 2) T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
      (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum
      (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K, SourceShiftSoft.εr b
      (diskAz DiskActualPeriodFamily.family G p a *
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) = inclusion A :=
  hsimple_hard_of_generic_core G p a b (hNe.add even_two) (by omega) hG hnull hshift T hTnd hTb
    hTodd hT3 hT4 hhard hmixed U hU hcut

end

/-! ### J4. Root data of both kinds and the `hrep` shape

`GenericRootData` is **false in general**: a root of `Dp` outside `chan` may be a non-cyclic hard
channel root (node D2), where the required statement is regularity and no half-parent block
exists.  The theorems below therefore close the `hrep` shape only on shifts all of whose
non-physical roots are half-parent roots; they are not `hrep`. -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- Every root of the presentation polynomial is a generic simple cut of exactly one channel: a
half-parent block outside `chan`, or a proper hard block in `chan`.  **False in general** (non-cyclic
hard channel roots, node D2); see the module docstring. -/
def GenericRootData (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (Dp : K[X]) (chan : Finset K) : Prop :=
  (∀ b ∈ Dp.roots, b ∉ chan → ∃ (I : List ℕ) (U : PowerSeries K),
      2 ≤ I.length ∧ I.Subperm (hardLabels (N + 2)) ∧ (I.length + 1) % 2 = 1 ∧
      HardGeneric (Matrix.toBilin' G)
        (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) (N + 2) ∧
      MixedGeneric (Matrix.toBilin' G)
        (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
        (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2) I.toFinset ∧
      PowerSeries.constantCoeff U ≠ 0 ∧
      seriesMetric G
        (I.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
          [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum
        (I.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
          [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum = PowerSeries.X * U) ∧
  (∀ b ∈ Dp.roots, b ∈ chan → ∃ (T : List ℕ) (U : PowerSeries K),
      T.Nodup ∧ (∀ i ∈ T, 1 ≤ i ∧ i ≤ (N + 2) - 2) ∧ Odd T.length ∧ 3 ≤ T.length ∧
      T.length + 4 ≤ N + 2 ∧
      HardGenericExcept (Matrix.toBilin' G)
        (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) (N + 2) T.toFinset ∧
      MixedGenericAll (Matrix.toBilin' G)
        (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
        (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2) ∧
      PowerSeries.constantCoeff U ≠ 0 ∧
      seriesMetric G (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum
        (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum = PowerSeries.X * U)

/-- **J4 (core form, `n = N + 2` even and `≥ 4`).** 221 `hrep_of_root_regularity` with the
`hreg` clauses from J2 and the `hsimple` clauses from J3. -/
theorem hrep_of_genericRootData_core (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp cpoly : K[X]) (c : K) (chan : Finset K)
    (hn : Even (N + 2)) (hn4 : 4 ≤ N + 2)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (hDs : Dp.Splits)
    (hcp : algebraMap K[X] (RatFunc K) cpoly = SourceDenominator.cden (CayleyDegree.metric G)
      ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0) (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hgen : GenericRootData G p a Dp chan) :
    ∃ numDisk : K[X], algebraMap K[X] (RatFunc K) numDisk =
      diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)) := by
  refine ReducedDenominatorBridge221.hrep_of_root_regularity G p a Dp cpoly c chan hDp hD0 hDs
    hcp hc0 hsplit ?_ ?_
  · intro b hb hbc
    obtain ⟨I, U, hI2, hsub, hIodd, hhard, hmixed, hU, hcut⟩ := hgen.1 b hb hbc
    exact hreg_half_parent_of_generic_core G p a b hn hn4 hG hnull hshift I hI2 hsub hIodd hhard
      hmixed U hU hcut
  · intro b hb hbc
    obtain ⟨T, U, hTnd, hTb, hTodd, hT3, hT4, hhard, hmixed, hU, hcut⟩ := hgen.2 b hb hbc
    exact hsimple_hard_of_generic_core G p a b hn hn4 hG hnull hshift T hTnd hTb hTodd hT3 hT4
      hhard hmixed U hU hcut

/-- **J4 (packet form).** The exact `hrep` shape of `DiskShiftInputs` for the actual shifted disk
source from the 221 polynomial data and `GenericRootData` (`N ≥ 4` even).  Not `hrep`:
`GenericRootData` is false in general (node D2). -/
theorem hrep_of_genericRootData (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp cpoly : K[X]) (c : K) (chan : Finset K)
    (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (hDs : Dp.Splits)
    (hcp : algebraMap K[X] (RatFunc K) cpoly = SourceDenominator.cden (CayleyDegree.metric G)
      ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0) (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hgen : GenericRootData G p a Dp chan) :
    ∃ numDisk : K[X], algebraMap K[X] (RatFunc K) numDisk =
      diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)) :=
  hrep_of_genericRootData_core G p a Dp cpoly c chan (hNe.add even_two) (by omega) hG hnull hshift
    hDp hD0 hDs hcp hc0 hsplit hgen

/-- **J4 (031 witness form).** The same with the 031 `ShiftWitness` supplying `a`, `cpoly`, `c`,
`chan`, `hcp`, `hc0`, `hsplit` and `hshift`. -/
theorem hrep_of_genericRootData_witness (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0) (hDs : Dp.Splits)
    (hgen : GenericRootData G p s.a Dp s.chan) :
    ∃ numDisk : K[X], algebraMap K[X] (RatFunc K) numDisk =
      diskAz DiskActualPeriodFamily.family G p s.a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p s.a)) :=
  hrep_of_genericRootData G p s.a Dp s.cpoly s.c s.chan hN hNe hG hnull s.hshift hDp hD0 hDs
    s.hcp s.hc0 s.hsplit hgen

end

/-! ### J5 (auxiliary obstruction). `GenericRootData` fails at every pion point

Every column of the 143 presentation denominator contains, among the proper odd intervals of its
root-last word, a *soft channel*: the `N − 1` hard labels other than one label `ℓ` (for `ℓ = 1` the
block `r` of any column, for `ℓ ≥ 2` the prefix `1 :: E` of the column `E ++ [ℓ]`). By conservation
its endpoint total on the shift is `-(P + k_ℓ)`, so its mass vanishes at the pion point
`z = (a_ℓ)⁻¹` (where `k_ℓ = 0`). Hence every pion point is a zero of `Dp` (J5d), and at a pion point
both clauses of `GenericRootData` fail because the pair channel through the vanished leg is on
shell (J5c). Consequently `GenericRootData` is false for every shift with some hard `a_x ≠ 0` and
`Dp ≠ 0` (J5f), in particular for every 031 `ShiftWitness` with `Dp ≠ 0` (J5g): the J4 theorems are
vacuous on that domain. This is a finding about the J4 interface, not progress on `hrep`. -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- At the pion point `b = (a (some x))⁻¹` the endpoint momentum of the label `x + 1` vanishes. -/
theorem atZero_kOf_shift_pion (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (x : Fin N)
    (hx : a (some x) ≠ 0) :
    atZero (kOf (SourceShiftSoft.shiftSeries p a (a (some x))⁻¹) ((x : ℕ) + 1)) = 0 := by
  simp only [atZero_kOf_shift_apply, DiskFirstDifference.kOf_some, inv_mul_cancel₀ hx, sub_self,
    zero_smul]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The power-series root-last disk word `[q 1] ++ r.map q ++ [½Q]`. -/
theorem diskWordS_dropLast (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (r : List ℕ) :
    (diskWordS q Q r).dropLast = q 1 :: (r.map q ++ [halfVec Q]) := by
  have h : diskWordS q Q r = (q 1 :: (r.map q ++ [halfVec Q])) ++ [halfVec Q] := by
    simp [diskWordS]
  rw [h, List.dropLast_concat]

/-- **J5a (column expansion).** Under `z = b + X` one 143 column factor of the shift becomes the
inclusion of the product of the series masses of the proper odd intervals of the power-series
root-last word. -/
theorem columnDen_expand (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (r : List ℕ) :
    SourceShiftSoft.εr b (DiskPresentationDenominator143.columnDen (CayleyDegree.metric G)
        (kOf (ChiralShift.shifted p a)) (ChiralShift.shifted p a none) r) =
      inclusion (∏ q ∈ CayleyDenominator.pivs
          (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) r).dropLast.length,
        seriesMetric G
          (CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) r).dropLast q).sum
          (CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) r).dropLast q).sum) := by
  have hk : (fun i => CayleyFunctorial.mapVec (SourceShiftSoft.εr b)
        (kOf (ChiralShift.shifted p a) i)) =
      fun i => lift (kOf (SourceShiftSoft.shiftSeries p a b) i) := by
    rw [kOf_comp (CayleyFunctorial.mapVec (SourceShiftSoft.εr b))
      (CayleyFunctorial.mapVec_zero _) (ChiralShift.shifted p a)]
    rw [kOf_comp lift DiskShiftFamily.lift_zero (SourceShiftSoft.shiftSeries p a b)]
    congr 1
    funext o
    exact SourceShiftSoft.mapVec_εr_shifted p a b o
  have hword : (DiskSource.diskWord (RatFunc K) (kOf (ChiralShift.shifted p a))
        (ChiralShift.shifted p a none) r).map
        (CayleyFunctorial.mapVec (SourceShiftSoft.εr b)) =
      (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) r).map lift := by
    rw [← DiskShiftFamily.diskWord_map (SourceShiftSoft.εr b), hk,
      SourceShiftSoft.mapVec_εr_shifted, ← diskWordS_lift]
  unfold DiskPresentationDenominator143.columnDen
  rw [SourceShiftSoft.cayleyMetric_eq,
    ← SourceHomogeneous.pden_map (SourceShiftSoft.εr b) (G.map ⇑(RatFunc.C : K →+* RatFunc K)),
    SourceShiftSoft.toBilin'_map_εr, List.map_dropLast, hword, ← List.map_dropLast,
    CayleyDenominator.pden_eq, List.length_map, map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [SourceHomogeneous.seg_map, prop_lift]

/-- **J5b (value of the presentation polynomial).** If `Dp` represents the 143 presentation
denominator of the shift, its value at `b` is the product, over all columns and all proper odd
intervals of the root-last word, of the endpoint masses of the shift at `b`. -/
theorem presentationPoly_eval (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (Dp : K[X])
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a) :
    Dp.eval b = ((columns (N + 2)).map (fun r => ∏ q ∈ CayleyDenominator.pivs
          (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) r).dropLast.length,
        Matrix.toBilin' G
          (atZero (CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) r).dropLast q).sum)
          (atZero (CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) r).dropLast q).sum))).prod := by
  have h3 : SourceShiftSoft.εr b (DiskPresentationDenominator143.shiftPresentationDen G p a) =
      inclusion (((columns (N + 2)).map (fun r => ∏ q ∈ CayleyDenominator.pivs
          (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) r).dropLast.length,
        seriesMetric G
          (CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) r).dropLast q).sum
          (CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) r).dropLast q).sum)).prod) := by
    unfold DiskPresentationDenominator143.shiftPresentationDen
      DiskPresentationDenominator143.presentationDen
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    exact columnDen_expand G p a b r
  have h5 : ((Dp.comp (Polynomial.X + Polynomial.C b) : K[X]) : PowerSeries K) =
      ((columns (N + 2)).map (fun r => ∏ q ∈ CayleyDenominator.pivs
          (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) r).dropLast.length,
        seriesMetric G
          (CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) r).dropLast q).sum
          (CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) r).dropLast q).sum)).prod := by
    apply SourceShiftSoft.inclusion_injective
    rw [← SourceShiftSoft.εr_algebraMap, hDp, h3]
  have h6 := congrArg PowerSeries.constantCoeff h5
  rw [ReducedDenominatorBridge221.shift_constantCoeff, map_list_prod, List.map_map] at h6
  rw [h6]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, map_prod, ChiralSoftRegular.metric_zero]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The soft interval `(1, N − 1)` of the root-last word of a column `r` is the block `r`. -/
theorem seg_soft_first (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (r : List ℕ)
    (hr : r.length = N - 1) :
    CayleyDenominator.seg (q 1 :: (r.map q ++ [halfVec Q])) (1, N - 1) = r.map q := by
  simp only [CayleyDenominator.seg, List.drop_one, List.tail_cons]
  exact List.take_left' (by rw [List.length_map, hr])

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The soft interval `(0, N − 1)` of the root-last word of the column `E ++ [ℓ]` is `1 :: E`. -/
theorem seg_soft_last (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (E : List ℕ) (ℓ : ℕ)
    (hN : 2 ≤ N) (hE : E.length = N - 2) :
    CayleyDenominator.seg (q 1 :: ((E ++ [ℓ]).map q ++ [halfVec Q])) (0, N - 1) =
      (1 :: E).map q := by
  simp only [CayleyDenominator.seg, List.drop_zero]
  rw [show N - 1 = (N - 2) + 1 by omega, List.take_succ_cons, List.map_append,
    List.append_assoc, List.take_left' (by rw [List.length_map, hE])]
  rfl

omit [CharZero K] in
/-- A soft label list whose endpoint total is `-(P + k_ℓ)` has null mass once `k_ℓ = 0` and `P` is
null. -/
theorem soft_mass_zero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (L : List ℕ) (ℓ : ℕ)
    (ht : (L.map fun i => atZero (q i)).sum + atZero (q ℓ) + atZero Q = 0)
    (hk : atZero (q ℓ) = 0) (hP : Matrix.toBilin' G (atZero Q) (atZero Q) = 0) :
    Matrix.toBilin' G (atZero (L.map q).sum) (atZero (L.map q).sum) = 0 := by
  have hs : atZero (L.map q).sum = -atZero Q := by
    rw [← zero_sum, List.map_map, Function.comp_def]
    rw [hk, add_zero] at ht
    exact eq_neg_of_add_eq_zero_left ht
  rw [hs, bilin_neg_neg]
  exact hP

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- On the shift, a soft label list `L` (the labels `1 :: hardLabels` other than `ℓ`) has endpoint
total `-(P + k_ℓ)`. -/
theorem soft_total (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (b : K) (L : List ℕ) (ℓ : ℕ)
    (hL : (1 :: hardLabels (N + 2)).Perm (ℓ :: L)) :
    (L.map fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)).sum +
      atZero (kOf (SourceShiftSoft.shiftSeries p a b) ℓ) +
        atZero (SourceShiftSoft.shiftSeries p a b none) = 0 := by
  have hC := shift_hConserve p a hshift b
  unfold total at hC
  rw [List.map_map, Function.comp_def] at hC
  have hp := (hL.map (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))).sum_eq
  rw [hp, List.map_cons, List.sum_cons] at hC
  rw [← hC]
  abel

omit [CharZero K] in
/-- **J5c.** At a pion point `b = (a (some x))⁻¹` which is a root of `Dp`, both clauses of
`GenericRootData` fail: the pair channel through the vanished leg `x + 1` is on shell. -/
theorem not_genericRootData_of_pion_root (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (chan : Finset K) (hN3 : 3 ≤ N)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (x : Fin N) (hx : a (some x) ≠ 0)
    (hroot : (a (some x))⁻¹ ∈ Dp.roots) :
    ¬ GenericRootData G p a Dp chan := by
  intro hgen
  have hxN : (x : ℕ) < N := x.isLt
  obtain ⟨y, hy1, hyN, hyx⟩ : ∃ y : ℕ, 1 ≤ y ∧ y ≤ N ∧ y ≠ (x : ℕ) + 1 := by
    by_cases h : (x : ℕ) = 0
    · exact ⟨2, by omega, by omega, by omega⟩
    · exact ⟨1, le_refl 1, by omega, by omega⟩
  have hsub : ({(x : ℕ) + 1, y} : Finset ℕ) ⊆ Finset.Icc 1 (N + 2 - 2) := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]
    omega
  have hcard : ({(x : ℕ) + 1, y} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hyx)
  have hpair : Matrix.toBilin' G
      (∑ i ∈ ({(x : ℕ) + 1, y} : Finset ℕ),
        atZero (kOf (SourceShiftSoft.shiftSeries p a (a (some x))⁻¹) i))
      (∑ i ∈ ({(x : ℕ) + 1, y} : Finset ℕ),
        atZero (kOf (SourceShiftSoft.shiftSeries p a (a (some x))⁻¹) i)) = 0 := by
    rw [Finset.sum_pair (Ne.symm hyx), atZero_kOf_shift_pion p a x hx, zero_add]
    exact shift_null_all G p a hnull _ y
  by_cases hb : (a (some x))⁻¹ ∈ chan
  · obtain ⟨T, U, hTnd, -, -, hT3, -, hhard, -⟩ := hgen.2 _ hroot hb
    refine hhard _ hsub (by rw [hcard]) (by rw [hcard]; omega) ?_ hpair
    intro h
    have hc := congrArg Finset.card h
    rw [hcard, List.toFinset_card_of_nodup hTnd] at hc
    omega
  · obtain ⟨I, U, -, -, -, hhard, -⟩ := hgen.1 _ hroot hb
    exact hhard _ hsub (by rw [hcard]) (by rw [hcard]; omega) hpair

/-- **J5d.** Every pion point with `a (some x) ≠ 0` is a zero of the presentation polynomial
(`N ≥ 4` even): the soft channel of the label `x + 1` is a factor of `Dp`. -/
theorem presentationPoly_eval_pion (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (x : Fin N) (hx : a (some x) ≠ 0) :
    Dp.eval (a (some x))⁻¹ = 0 := by
  rw [presentationPoly_eval G p a _ Dp hDp]
  apply List.prod_eq_zero
  rw [List.mem_map]
  have hxN : (x : ℕ) < N := x.isLt
  obtain ⟨m, hm⟩ := hNe
  have hlen : (hardLabels (N + 2)).length = N - 1 := by
    have h := length_hardLabels (N + 2)
    omega
  have hk0 := atZero_kOf_shift_pion p a x hx
  have hPnull := shift_hPnull G p a hnull (a (some x))⁻¹
  by_cases h0 : (x : ℕ) = 0
  · refine ⟨hardLabels (N + 2), List.mem_permutations'.mpr (List.Perm.refl _), ?_⟩
    rw [diskWordS_dropLast]
    apply Finset.prod_eq_zero (i := (1, N - 1))
    · rw [CayleyDenominator.mem_pivs]
      simp only [List.length_cons, List.length_append, List.length_map, hlen]
      omega
    · rw [seg_soft_first _ _ _ hlen]
      have hk1 : atZero (kOf (SourceShiftSoft.shiftSeries p a (a (some x))⁻¹) 1) = 0 := by
        have h1 : (x : ℕ) + 1 = 1 := by omega
        rw [h1] at hk0
        exact hk0
      exact soft_mass_zero G _ _ (hardLabels (N + 2)) 1
        (soft_total p a hshift _ (hardLabels (N + 2)) 1 (List.Perm.refl _)) hk1 hPnull
  · have hmem : (x : ℕ) + 1 ∈ hardLabels (N + 2) := by
      simp only [hardLabels, List.mem_range'_1]
      omega
    have hElen : ((hardLabels (N + 2)).erase ((x : ℕ) + 1)).length = N - 2 := by
      have h1 := List.length_erase_of_mem hmem
      omega
    have hperm : (((hardLabels (N + 2)).erase ((x : ℕ) + 1)) ++ [(x : ℕ) + 1]).Perm
        (hardLabels (N + 2)) :=
      (List.perm_append_singleton _ _).trans (List.perm_cons_erase hmem).symm
    refine ⟨((hardLabels (N + 2)).erase ((x : ℕ) + 1)) ++ [(x : ℕ) + 1],
      List.mem_permutations'.mpr hperm, ?_⟩
    rw [diskWordS_dropLast]
    apply Finset.prod_eq_zero (i := (0, N - 1))
    · rw [CayleyDenominator.mem_pivs]
      simp only [List.length_cons, List.length_append, List.length_map, hElen]
      omega
    · rw [seg_soft_last _ _ _ _ (by omega) hElen]
      have hL : (1 :: hardLabels (N + 2)).Perm
          (((x : ℕ) + 1) :: 1 :: (hardLabels (N + 2)).erase ((x : ℕ) + 1)) :=
        ((List.perm_cons_erase hmem).cons 1).trans (List.Perm.swap _ _ _)
      exact soft_mass_zero G _ _ _ ((x : ℕ) + 1)
        (soft_total p a hshift _ _ _ hL) hk0 hPnull

/-- **J5e.** With `Dp ≠ 0`, every pion point with `a (some x) ≠ 0` is a root of `Dp`. -/
theorem pion_mem_roots (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (x : Fin N) (hx : a (some x) ≠ 0) :
    (a (some x))⁻¹ ∈ Dp.roots :=
  (Polynomial.mem_roots hD0).mpr
    (presentationPoly_eval_pion G p a Dp hN hNe hnull hshift hDp x hx)

/-- **J5f.** `GenericRootData` is false for every shift with a nonzero hard shift coefficient and
`Dp ≠ 0` (`N ≥ 4` even). -/
theorem not_genericRootData (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (chan : Finset K) (hN : 4 ≤ N) (hNe : Even N)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (x : Fin N) (hx : a (some x) ≠ 0) :
    ¬ GenericRootData G p a Dp chan :=
  not_genericRootData_of_pion_root G p a Dp chan (by omega) hnull x hx
    (pion_mem_roots G p a Dp hN hNe hnull hshift hDp hD0 x hx)

/-- **J5g.** For every 031 `ShiftWitness` (all shift coefficients nonzero) and every representative
`Dp ≠ 0` of its presentation denominator, `GenericRootData` is false (`N ≥ 4` even); the hypotheses
of `hrep_of_genericRootData_witness` are therefore never jointly satisfied. -/
theorem not_genericRootData_witness (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0) :
    ¬ GenericRootData G p s.a Dp s.chan :=
  not_genericRootData G p s.a Dp s.chan hN hNe hnull s.hshift hDp hD0 ⟨0, by omega⟩
    (s.ha0 (some ⟨0, by omega⟩))

end

end

end YMEYM.ShiftRootRegularity228
