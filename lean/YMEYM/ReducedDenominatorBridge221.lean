import YMEYM.HalfParentReducedDenominator212
import YMEYM.DiskPresentationDenominator143
import YMEYM.DiskFirstDifference

/-!
# Reduced-denominator divisibility and the exact `hrep` interface (component 221)

The 031 assembly needs, for the actual shifted disk source
`f := DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a`, a polynomial numerator over
the physical cyclic channel product `SourceDenominator.cden (CayleyDegree.metric G) (...)`
(the field `hrep` of `DiskShiftFamily.DiskShiftInputs`).  Component 143 gives a polynomial
numerator over the much larger *presentation* denominator `shiftPresentationDen G p a`.

This file proves the purely algebraic bridge between the two:

* `denom_dvd_of_mul_eq` (C1a): `f * D = N` with `D ≠ 0` forces `f.denom ∣ D`;
* `rootMultiplicity_denom_le_one_of_regular` (C1b): if `(z - b) f` expands as a power series at
  `z = b` (through the actual shift embedding `SourceShiftSoft.εr b`), the reduced denominator
  of `f` has a root of multiplicity at most one at `b`;
* `denom_dvd_prod_of_regular` (C1c): if `D` splits, `f` is regular at every root of `D` outside
  a finite set `Phys`, and has at most a simple pole at every root of `D` in `Phys`, then
  `f.denom ∣ ∏ b ∈ Phys, (X - C b)`;
* `exists_numerator_of_denom_dvd` (C1d): the numerator form over `C c * ∏ b ∈ Phys, (X - C b)`;

and states it for the actual object:

* `shiftPresentationDen_mem_range` (C2a): the 143 presentation denominator is a polynomial;
* `hrep_of_root_regularity` (C2b): the exact `hrep` shape from the root-regularity inputs;
* `hrep_of_root_regularity_witness` (C2c): the same with the 031 `ShiftWitness` data;
* `presentationPoly_ne_zero` (C2d): `Dp ≠ 0` from 143's kinematic column-word regularity;
* `hreg_at_half_parent_root` (C3): at a marked half-parent root carrying the 209 domain
  hypotheses, the `hreg` clause is one application of 209.

**Nothing here closes `hrep`.**  The inputs `hreg` (at half-parent roots and at non-cyclic hard
channel roots), `hsimple` (at physical roots) and the existence of a shift with a split, nonzero
presentation polynomial remain open obligations; see the README.  Theorem 1 of the paper is open.
-/

set_option autoImplicit false

namespace YMEYM.ReducedDenominatorBridge221

open scoped Polynomial
open ChiralSoftRegular

noncomputable section

/-! ### A. Pure algebra over a field -/

section

variable {K : Type*} [Field K]

/-- Constant coefficient of a polynomial recentred at `b`.  Local public copy of the
**private** `HalfParentReducedDenominator212.shifted_constantCoeff` (same statement and proof). -/
theorem shift_constantCoeff (q : K[X]) (b : K) :
    PowerSeries.constantCoeff
      ((q.comp (Polynomial.X + Polynomial.C b) : K[X]) : PowerSeries K) = q.eval b := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_comp]
  simp

/-- The reduced numerator does not vanish at a root of the reduced denominator
(coprimality of `RatFunc.num` and `RatFunc.denom`). -/
theorem num_eval_ne_zero_of_denom_eval_eq_zero (f : RatFunc K) (b : K)
    (hb : f.denom.eval b = 0) : f.num.eval b ≠ 0 := by
  have hcop := Polynomial.aeval_ne_zero_of_isCoprime f.isCoprime_num_denom b
  have hcop' : f.num.eval b ≠ 0 ∨ f.denom.eval b ≠ 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_at_apply] using hcop
  rcases hcop' with hn | hd
  · exact hn
  · exact absurd hb hd

/-- `f * algebraMap f.denom = algebraMap f.num` in `RatFunc K`. -/
theorem mul_denom_eq_num (f : RatFunc K) :
    f * algebraMap K[X] (RatFunc K) f.denom = algebraMap K[X] (RatFunc K) f.num :=
  (eq_div_iff (RatFunc.algebraMap_ne_zero f.denom_ne_zero)).mp (RatFunc.num_div_denom f).symm

/-- **C1a.** A polynomial multiple `f * D = N` (with `D ≠ 0`) forces the reduced denominator of
`f` to divide `D`. -/
theorem denom_dvd_of_mul_eq (f : RatFunc K) (D N : K[X]) (hD : D ≠ 0)
    (h : f * algebraMap K[X] (RatFunc K) D = algebraMap K[X] (RatFunc K) N) : f.denom ∣ D := by
  rw [RatFunc.denom_dvd hD]
  exact ⟨N, (eq_div_iff (RatFunc.algebraMap_ne_zero hD)).mpr h⟩

/-- **C1b (simple pole ⇒ multiplicity ≤ 1).**  If `(z - b) f` has a power-series expansion at
`z = b`, the reduced denominator of `f` vanishes to order at most one at `b`. -/
theorem rootMultiplicity_denom_le_one_of_regular (f : RatFunc K) (b : K)
    (h : ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (f * algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) =
        inclusion A) :
    f.denom.rootMultiplicity b ≤ 1 := by
  obtain ⟨A, hA⟩ := h
  by_contra hlt
  have h2 : 2 ≤ f.denom.rootMultiplicity b := by omega
  obtain ⟨g, hg⟩ := (Polynomial.le_rootMultiplicity_iff f.denom_ne_zero).mp h2
  have hfrac := mul_denom_eq_num f
  have hsplit : f * algebraMap K[X] (RatFunc K) f.denom =
      (f * algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) *
        algebraMap K[X] (RatFunc K) ((Polynomial.X - Polynomial.C b) * g) := by
    rw [hg]
    simp only [pow_two, map_mul]
    ring
  rw [hsplit] at hfrac
  have hseries := congrArg (SourceShiftSoft.εr b) hfrac
  rw [map_mul, hA, SourceShiftSoft.εr_algebraMap, SourceShiftSoft.εr_algebraMap] at hseries
  have hpoly : A *
      ((((Polynomial.X - Polynomial.C b) * g).comp (Polynomial.X + Polynomial.C b) : K[X]) :
        PowerSeries K) =
      ((f.num.comp (Polynomial.X + Polynomial.C b) : K[X]) : PowerSeries K) := by
    exact SourceShiftSoft.inclusion_injective (by simpa only [map_mul] using hseries)
  have heval := congrArg PowerSeries.constantCoeff hpoly
  rw [map_mul, shift_constantCoeff, shift_constantCoeff] at heval
  have hroot : f.denom.eval b = 0 := by
    rw [hg]
    simp
  apply num_eval_ne_zero_of_denom_eval_eq_zero f b hroot
  rw [← heval]
  simp

/-- **C1c (main algebraic theorem).**  Let `f * D = N` with `D` nonzero and split.  If `f` is
regular (has a power-series expansion) at every root of `D` outside `Phys`, and `(z - b) f` is
regular at every root `b` of `D` inside `Phys`, then the reduced denominator of `f` divides the
squarefree product `∏ b ∈ Phys, (X - C b)`. -/
theorem denom_dvd_prod_of_regular (f : RatFunc K) (D N : K[X]) (hD : D ≠ 0) (hDs : D.Splits)
    (h : f * algebraMap K[X] (RatFunc K) D = algebraMap K[X] (RatFunc K) N) (Phys : Finset K)
    (hreg : ∀ b ∈ D.roots, b ∉ Phys → ∃ A : PowerSeries K, SourceShiftSoft.εr b f = inclusion A)
    (hsimple : ∀ b ∈ D.roots, b ∈ Phys → ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (f * algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) =
        inclusion A) :
    f.denom ∣ ∏ b ∈ Phys, (Polynomial.X - Polynomial.C b) := by
  classical
  have hdvd : f.denom ∣ D := denom_dvd_of_mul_eq f D N hD h
  have hs : f.denom.Splits := hDs.of_dvd hD hdvd
  have hprod : f.denom = (f.denom.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    hs.eq_prod_roots_of_monic (RatFunc.monic_denom f)
  have hle : f.denom.roots ≤ Phys.val := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ f.denom.roots
    · have haD : a ∈ D.roots := Multiset.mem_of_le (Polynomial.roots.le_of_dvd hD hdvd) ha
      have hroot : f.denom.eval a = 0 := ((Polynomial.mem_roots f.denom_ne_zero).mp ha)
      have haP : a ∈ Phys := by
        by_contra hn
        exact HalfParentReducedDenominator212.reduced_denom_ne_zero_of_powerSeries f a
          (hreg a haD hn) hroot
      have hm := rootMultiplicity_denom_le_one_of_regular f a (hsimple a haD haP)
      rw [Polynomial.count_roots, Multiset.count_eq_one_of_mem Phys.nodup haP]
      exact hm
    · rw [Multiset.count_eq_zero.mpr ha]
      exact Nat.zero_le _
  rw [hprod, Finset.prod_eq_multiset_prod]
  exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)

set_option linter.unusedVariables false in
/-- **C1d (numerator form).**  If the reduced denominator divides `∏ b ∈ Phys, (X - C b)`, then
`f * (C c * ∏ b ∈ Phys, (X - C b))` is a polynomial.  The hypothesis `hc : c ≠ 0` is part of the
requested interface (it mirrors `ShiftWitness.hc0`) but is not used by the proof. -/
theorem exists_numerator_of_denom_dvd (f : RatFunc K) (c : K) (hc : c ≠ 0) (Phys : Finset K)
    (h : f.denom ∣ ∏ b ∈ Phys, (Polynomial.X - Polynomial.C b)) :
    ∃ num : K[X], algebraMap K[X] (RatFunc K) num =
      f * algebraMap K[X] (RatFunc K)
        (Polynomial.C c * ∏ b ∈ Phys, (Polynomial.X - Polynomial.C b)) := by
  have hQ : (∏ b ∈ Phys, (Polynomial.X - Polynomial.C b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ => Polynomial.X_sub_C_ne_zero b
  have hQ' : algebraMap K[X] (RatFunc K) (∏ b ∈ Phys, (Polynomial.X - Polynomial.C b)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hQ
  obtain ⟨q, hq⟩ := (RatFunc.denom_dvd hQ).mp h
  refine ⟨Polynomial.C c * q, ?_⟩
  rw [hq, map_mul, map_mul, div_mul_eq_mul_div, eq_div_iff hQ']
  ring

end

/-! ### B. The actual shifted disk source -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **C2a.**  The 143 presentation denominator of the actual shift is a polynomial in the shift
parameter.  The membership data replicate the `have`s inside
`DiskPresentationDenominator143.actual_shift_numerator_exists` (not importable). -/
theorem shiftPresentationDen_mem_range (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) :
    DiskPresentationDenominator143.shiftPresentationDen G p a ∈
      (algebraMap K[X] (RatFunc K)).range := by
  let Rg : Subring (RatFunc K) := (algebraMap K[X] (RatFunc K)).range
  have hQ : ∀ q : ℚ, algebraMap ℚ (RatFunc K) q ∈ Rg := by
    intro q
    change algebraMap ℚ (RatFunc K) q ∈ (algebraMap K[X] (RatFunc K)).range
    simpa using SourceShiftNumerator.ratFunc_C_mem (K₀ := K) (q : K)
  have hG : ∀ i j, (G.map RatFunc.C) i j ∈ Rg :=
    fun i j => SourceShiftNumerator.ratFunc_C_mem (G i j)
  let k := DiskShiftFamily.kOf (ChiralShift.shifted p a)
  let P := ChiralShift.shifted p a none
  have hk : ∀ i j, k i j ∈ Rg := by
    intro i j
    unfold k DiskShiftFamily.kOf
    split
    · exact SourceShiftNumerator.shifted_component_mem p a _ j
    · exact Rg.zero_mem
  have hP : ∀ j, P j ∈ Rg := fun j => SourceShiftNumerator.shifted_component_mem p a none j
  have hpair : ∀ r ∈ DiskKernelRows.columns (N + 2),
      ∀ x ∈ DiskSource.diskWord (RatFunc K) k P r,
      ∀ y ∈ DiskSource.diskWord (RatFunc K) k P r, CayleyDegree.metric G x y ∈ Rg := by
    intro r _ x hx y hy
    exact DiskPresentationDenominator143.pairing_mem_of_components Rg (G.map RatFunc.C) hG x y
      (DiskPresentationDenominator143.diskWord_component_mem Rg hQ k P hk hP r x hx)
      (DiskPresentationDenominator143.diskWord_component_mem Rg hQ k P hk hP r y hy)
  change ((DiskKernelRows.columns (N + 2)).map
    (DiskPresentationDenominator143.columnDen (CayleyDegree.metric G) k P)).prod ∈ Rg
  apply Rg.list_prod_mem
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact DiskPresentationDenominator143.columnDen_mem Rg (CayleyDegree.metric G) k P r
    (hpair r hr)

/-- **C2d (convenience).**  The hypothesis `hD0` of `hrep_of_root_regularity` follows from the
kinematic column-word regularity hypothesis of
`DiskPresentationDenominator143.actual_shift_quotient_exists` (channel norms of the shifted
momenta).  This does not address `Dp.Splits`, `hreg` or `hsimple`. -/
theorem presentationPoly_ne_zero (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X])
    (hDp : algebraMap K[X] (RatFunc K) Dp = DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hregw : ∀ r ∈ DiskKernelRows.columns (N + 2),
      DiskSource.RegularWord (CayleyDegree.metric G)
        (DiskSource.diskWord (RatFunc K) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
          (ChiralShift.shifted p a none) r).dropLast) :
    Dp ≠ 0 := by
  rintro rfl
  apply (DiskPresentationDenominator143.actual_shift_quotient_exists G p a hregw).1
  rw [← hDp, map_zero]

/-- **C2b (the exact `hrep` interface for the actual object).**  Given a polynomial `Dp`
representing the 143 presentation denominator, nonzero and split, the 031 channel polynomial data
`cpoly = C c * ∏ b ∈ chan, (X - C b)`, regularity of the actual shifted disk source at every root of
`Dp` outside `chan`, and at most simple poles at the roots of `Dp` in `chan`, the actual shifted
disk source has a polynomial numerator over the physical cyclic channel product `cden`.

This is the exact reduction of the `hrep` field of `DiskShiftFamily.DiskShiftInputs` to the
root-regularity inputs `hreg`, `hsimple`; it does **not** prove those inputs. -/
theorem hrep_of_root_regularity (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K)
    (Dp cpoly : K[X]) (c : K) (chan : Finset K)
    (hDp : algebraMap K[X] (RatFunc K) Dp = DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (hDs : Dp.Splits)
    (hcp : algebraMap K[X] (RatFunc K) cpoly = SourceDenominator.cden (CayleyDegree.metric G)
      ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0) (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hreg : ∀ b ∈ Dp.roots, b ∉ chan → ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) = inclusion A)
    (hsimple : ∀ b ∈ Dp.roots, b ∈ chan → ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) = inclusion A) :
    ∃ numDisk : K[X], algebraMap K[X] (RatFunc K) numDisk =
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)) := by
  obtain ⟨num, hnum⟩ := DiskPresentationDenominator143.actual_shift_numerator_exists G p a
  have hmul : DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
      algebraMap K[X] (RatFunc K) Dp = algebraMap K[X] (RatFunc K) num := by
    rw [hDp, hnum]
  have hdvd := denom_dvd_prod_of_regular _ Dp num hD0 hDs hmul chan hreg hsimple
  obtain ⟨numDisk, hnd⟩ := exists_numerator_of_denom_dvd _ c hc0 chan hdvd
  refine ⟨numDisk, ?_⟩
  rw [hnd, ← hsplit, hcp]

/-- **C2c (convenience).**  The same interface with the 031 conserved-shift witness supplying the
shift coefficients `a := s.a` and the channel data `cpoly`, `c`, `chan`, `hcp`, `hc0`, `hsplit`. -/
theorem hrep_of_root_regularity_witness (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (Dp : K[X])
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0) (hDs : Dp.Splits)
    (hreg : ∀ b ∈ Dp.roots, b ∉ s.chan → ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        inclusion A)
    (hsimple : ∀ b ∈ Dp.roots, b ∈ s.chan → ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a *
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) = inclusion A) :
    ∃ numDisk : K[X], algebraMap K[X] (RatFunc K) numDisk =
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p s.a)) :=
  hrep_of_root_regularity G p s.a Dp s.cpoly s.c s.chan hDp hD0 hDs s.hcp s.hc0 s.hsplit
    hreg hsimple

end

/-! ### C. One `hreg` clause from 209 (optional C3) -/

section

open DiskKernelRows DiskShiftFamily CayleyTrees CayleyPoleFactorization

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **C3.**  At a root `b` of `Dp` outside `chan` which is a marked half-parent root carrying the
exact domain hypotheses of `ActualShiftHalfParent209.actual_shift_half_parent_regular` (verbatim),
the `hreg` clause of `hrep_of_root_regularity` holds.  This is one application of 209; it says
nothing about which roots of `Dp` are of this form, nor about the other roots. -/
theorem hreg_at_half_parent_root (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (Dp : K[X]) (chan : Finset K) (b : K)
    (hn : Even (N + 2)) (hn4 : 4 ≤ N + 2) (I : List ℕ)
    (hI2 : 2 ≤ I.length) (hsub : I.Subperm (hardLabels (N + 2)))
    (hIodd : (I.length + 1) % 2 = 1)
    (hpos : ∀ beta ∈ columns (N + 2),
      (beta.drop (beta.length - I.length)).Perm I →
      PosGood G ((beta.drop (beta.length - I.length)).map
          (kOf (SourceShiftSoft.shiftSeries p a b)) ++
          [halfVec (SourceShiftSoft.shiftSeries p a b none)])
        (rotated ((kOf (SourceShiftSoft.shiftSeries p a b)) 1)
          ((beta.take (beta.length - I.length)).map
            (kOf (SourceShiftSoft.shiftSeries p a b)))
          ((beta.drop (beta.length - I.length)).map
            (kOf (SourceShiftSoft.shiftSeries p a b)) ++
            [halfVec (SourceShiftSoft.shiftSeries p a b none)]) []))
    (hother : ∀ beta ∈ columns (N + 2),
      ¬ (beta.drop (beta.length - I.length)).Perm I →
      ∀ T : List ℕ, T.IsInfix (1 :: beta ++ [(N + 2) - 1]) →
      3 ≤ T.length → T.length ≤ (1 :: beta ++ [(N + 2) - 1]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [(N + 2) - 1]) →
      prop (Matrix.toBilin' G)
        ((T.map (legS (kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2))).map atZero) ≠ 0)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ (N + 2) - 2 →
      Matrix.toBilin' G (atZero ((kOf (SourceShiftSoft.shiftSeries p a b)) i))
        (atZero ((kOf (SourceShiftSoft.shiftSeries p a b)) i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero (SourceShiftSoft.shiftSeries p a b none))
      (atZero (SourceShiftSoft.shiftSeries p a b none)) = 0)
    (hConserve : total (((1 :: hardLabels (N + 2)).map
      (kOf (SourceShiftSoft.shiftSeries p a b))).map atZero) +
      atZero (SourceShiftSoft.shiftSeries p a b none) = 0)
    (hright : DiskAmputatedSine085.ProperRegular
      (DiskSource.mandelstam (Matrix.toBilin' G)
        (fun i => atZero ((kOf (SourceShiftSoft.shiftSeries p a b)) i))
        (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2))
      (I ++ [(N + 2) - 1]))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G
      (I.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
        [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum
      (I.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
        [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum =
          PowerSeries.X * U) :
    b ∈ Dp.roots → b ∉ chan → ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a) = inclusion A :=
  fun _ _ => ActualShiftHalfParent209.actual_shift_half_parent_regular G p a b hn hn4 I hI2 hsub
    hIodd hpos hother hsymm hKnull hPnull hConserve hright U hU hcut

end

end
end YMEYM.ReducedDenominatorBridge221
