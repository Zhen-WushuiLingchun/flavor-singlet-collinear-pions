import YMEYM.ContactAssembly269
import YMEYM.FourDChart268

/-!
# Component 270: composition of the two end-game statements of 262 (C3 from 269, C4 from 268)

**Scope of what is proved here.**  This file composes three kernel-checked inputs,

* 262 `EndgameFrame262.theorem1_actual_of_open` (the reduction to the two named statements),
* 269 `ContactAssembly269.openPolynomialContact` (C3, `EndgameFrame262.OpenPolynomialContact`),
* 268 `FourDChart268.openFourDChart` (C4, `EndgameFrame262.OpenFourDChart`),

into the Lean statement 029 `DiskSource.Theorem1StatementOf B (fun n s => actualPeriod K n s)` with no remaining
hypothesis, for every characteristic-zero field `K`, every `K`-module `V` and every bilinear form `B`.  The
statement is *relative to the frozen Lean definitions* (029 `diskSource`, `mandelstam`, `RegularChannels`; 083
`actualPeriod`; `ChiralAction.treeSum`).

**What is NOT established here.**  Whether this Lean statement is Theorem 1 of the paper (`thm:generic-d`, pinned
v1.15) depends on definition audits that are not part of this file and remain open:

* 083 `actualPeriod` versus the paper's period matrix `P₂` for `n > 8` (the 083 family is the Lean continuation of
  the Berends–Giele recursion; its identification with the disk integral is a `SOURCE_CLAIM`);
* the normalization of `ChiralAction.treeSum` against the paper's local chiral source;
* the dictionary `bbar ↔ D_L`.

This is same-family (Claude) work, pending the Codex root review.  The docstrings of the frozen files 262 and 267
that call C3/C4 "NOT proved anywhere in this project" predate 268/269 and are left unchanged.

* A. `theorem1At_pair`, `theorem1At_all`, `theorem1StatementOf_actualPeriod`, and the unfolded form
  `diskSource_actualPeriod_eq_treeSum`.
* B. Non-vacuity of the hypothesis block: `exists_regular_configuration` (for every `h ≥ 2` there is a rational
  configuration satisfying symmetry, nullity, conservation and `RegularChannels` at `n = h + 2`), and
  `exists_instance` (the equality holds at such a configuration for every even `n ≥ 6`).  This shows that the
  hypotheses are satisfiable; it does not show that either side of the equality is non-zero.
-/

set_option autoImplicit false

namespace YMEYM.Theorem1Composition270

open MvPolynomial

/-! ## A. The composition -/

/-- Both universe instances of the 262 clause `Theorem1At (h + 2)` at every even `h ≥ 4` (262
`theorem1At_pair_of_open` with C3 from 269 and C4 from 268). -/
theorem theorem1At_pair.{u, v} (h : ℕ) (hh : 4 ≤ h) (he : Even h) :
    EndgameFrame262.Theorem1At.{0, 0} (h + 2) ∧ EndgameFrame262.Theorem1At.{u, v} (h + 2) :=
  EndgameFrame262.theorem1At_pair_of_open ContactAssembly269.openPolynomialContact.{u, v}
    FourDChart268.openFourDChart h hh he

/-- The 262 clause `Theorem1At n` at every even `n ≥ 6`. -/
theorem theorem1At_all.{u, v} (n : ℕ) (hn : 6 ≤ n) (hpar : n % 2 = 0) : EndgameFrame262.Theorem1At.{u, v} n :=
  EndgameFrame262.theorem1At_all_of_open ContactAssembly269.openPolynomialContact.{u, v}
    FourDChart268.openFourDChart n hn hpar

/-- **The 029 Lean statement `Theorem1StatementOf` for the 083 actual period, with no hypothesis** (relative to
the frozen Lean definitions; see the file header for what is not established: the correspondence of the frozen
definitions with the paper's objects is an open audit, and this is same-family work pending root review). -/
theorem theorem1StatementOf_actualPeriod.{u, v} {K : Type u} [Field K] [CharZero K] {V : Type v}
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) :
    DiskSource.Theorem1StatementOf B (fun n s => DiskActualPeriodSpecialization.actualPeriod K n s) :=
  EndgameFrame262.theorem1_actual_of_open ContactAssembly269.openPolynomialContact.{u, v}
    FourDChart268.openFourDChart B

/-- The same statement, unfolded: for every even `n ≥ 6`, a symmetric form, null hard legs `k 1, …, k (n - 2)`,
null parent `P`, momentum conservation and regular channels, the 029 disk source of the 083 actual period at the
equal-split Mandelstam table equals the local chiral tree sum. -/
theorem diskSource_actualPeriod_eq_treeSum.{u, v} {K : Type u} [Field K] [CharZero K] {V : Type v}
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (n : ℕ) (hn : 6 ≤ n) (hpar : n % 2 = 0)
    (k : ℕ → V) (P : V) (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0) (hreg : DiskSource.RegularChannels B k P n) :
    DiskSource.diskSource B k P n
        (DiskActualPeriodSpecialization.actualPeriod K n (DiskSource.mandelstam B k P n)) =
      ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1)) :=
  theorem1StatementOf_actualPeriod B n hn hpar k P hsymm hnull hP hcons hreg

/-! ## B. Non-vacuity of the hypothesis block -/

attribute [local instance] LinearDivisorCriterion255.optionOrder

/-- **The hypotheses are satisfiable at every level.**  For every `h ≥ 2` there is a rational configuration
(`V = Fin h → ℚ`, `B = Matrix.toBilin' (gOf y)` for a conserved table `y` off the zero set of the 266 denominator
polynomial, the 267 realization `realK`, `realP`) with a symmetric form, null hard legs, null parent, momentum
conservation and `RegularChannels` at `n = h + 2`.  Inputs: 269 `Dd_not_mem_rowIdeal`, 255 `mem_rowIdeal_iff`
(the row ideal is the vanishing ideal of the conserved tables), 267 `real_physTable`, 269 `regular_of_Dd`. -/
theorem exists_regular_configuration (h : ℕ) (hh : 2 ≤ h) :
    ∃ (B : LinearMap.BilinForm ℚ (Fin h → ℚ)) (k : ℕ → Fin h → ℚ) (P : Fin h → ℚ),
      (∀ v w, B v w = B w v) ∧ (∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0) ∧ B P P = 0 ∧
        (∑ i ∈ Finset.Icc 1 h, k i) + P = 0 ∧ DiskSource.RegularChannels B k P (h + 2) := by
  have hD := ContactAssembly269.Dd_not_mem_rowIdeal h hh
  have hex : ∃ y : LinearDivisorCriterion255.OPair h → ℚ,
      (∀ o, eval y (LinearDivisorCriterion255.row (K := ℚ) o) = 0) ∧
        eval y (DenominatorDictionary266.Dd h) ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hD ((LinearDivisorCriterion255.mem_rowIdeal_iff (K := ℚ) hh (DenominatorDictionary266.Dd h)).mpr hno)
  obtain ⟨y, hy, hDy⟩ := hex
  have hsymm : ∀ v w, Matrix.toBilin' (LinearDivisorCriterion255.gOf y) v w =
      Matrix.toBilin' (LinearDivisorCriterion255.gOf y) w v :=
    ContactDegree267.matrixBilin_symm _ (LinearDivisorCriterion255.gOf_symm y)
  have hnull : ∀ i, 1 ≤ i → i ≤ h →
      Matrix.toBilin' (LinearDivisorCriterion255.gOf y) (ContactDegree267.realK h i)
        (ContactDegree267.realK h i) = 0 := by
    intro i h1 h2
    rw [ContactDegree267.realK, dite_eq_left ⟨h1, h2⟩, Matrix.toBilin'_single]
    exact LinearDivisorCriterion255.gOf_diag y _
  have hPn : Matrix.toBilin' (LinearDivisorCriterion255.gOf y) (ContactDegree267.realP h)
      (ContactDegree267.realP h) = 0 := by
    have h1 := ContactDegree267.bilin_legOf_real (LinearDivisorCriterion255.gOf y) none none
    simp only [EndgameFrame262.legOf, LinearDivisorCriterion255.gExt] at h1
    rw [h1]
    exact LinearDivisorCriterion255.gOf_total y hy
  refine ⟨Matrix.toBilin' (LinearDivisorCriterion255.gOf y), ContactDegree267.realK h, ContactDegree267.realP h,
    hsymm, hnull, hPn, ContactDegree267.realK_cons h, ?_⟩
  refine ContactAssembly269.regular_of_Dd h (Fin h → ℚ) _ _ _ hsymm hnull hPn (ContactDegree267.realK_cons h) ?_
  have htab := ContactDegree267.real_physTable y hy
  rw [htab]
  exact fun h0 => hDy ((ContactAssembly269.aeval_eq_eval_any _ _).symm.trans h0)

/-- **A configuration at which the statement is not vacuous**, for every even `n ≥ 6`: all hypotheses of
`diskSource_actualPeriod_eq_treeSum` hold over `ℚ`, hence so does the equality.  (Satisfiability of the
hypotheses only; no claim that the common value is non-zero.) -/
theorem exists_instance (n : ℕ) (hn : 6 ≤ n) (hpar : n % 2 = 0) :
    ∃ (B : LinearMap.BilinForm ℚ (Fin (n - 2) → ℚ)) (k : ℕ → Fin (n - 2) → ℚ) (P : Fin (n - 2) → ℚ),
      (∀ v w, B v w = B w v) ∧ (∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0) ∧ B P P = 0 ∧
        (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0 ∧ DiskSource.RegularChannels B k P n ∧
        DiskSource.diskSource B k P n
            (DiskActualPeriodSpecialization.actualPeriod ℚ n (DiskSource.mandelstam B k P n)) =
          ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1)) := by
  obtain ⟨B, k, P, hsymm, hnull, hP, hcons, hreg⟩ := exists_regular_configuration (n - 2) (by omega)
  have hreg' : DiskSource.RegularChannels B k P n := by
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at hreg
  exact ⟨B, k, P, hsymm, hnull, hP, hcons, hreg',
    diskSource_actualPeriod_eq_treeSum B n hn hpar k P hsymm hnull hP hcons hreg'⟩

end YMEYM.Theorem1Composition270
