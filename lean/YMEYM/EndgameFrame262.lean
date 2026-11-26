import YMEYM.GramPhysicalInjection
import YMEYM.DiskActualPeriodSpecialization
import YMEYM.DiskPeriodRegular
import YMEYM.DiskSource
import YMEYM.NullShiftDomain
import YMEYM.DiskFirstDifference
import YMEYM.SoftUniqueness
import YMEYM.SourceSoftSeries
import YMEYM.ShiftPionLabelOne227
import YMEYM.SingletCubicZero235

/-!
# Component 262 (task BC): the end-game frame of Theorem 1

**Theorem 1 of the paper (`thm:generic-d`) is OPEN.  Nothing in this file proves it.**

This module proves the *unconditional* links of the end-game chain

  four-dimensional uniqueness  →  degree-four contact term  →  arbitrary-dimension lift

and closes the chain up to exactly two named open statements, `OpenPolynomialContact` (C3) and
`OpenFourDChart` (C4), which appear only as explicit hypotheses of the reduction theorems
`theorem1At_all_of_open` and `theorem1_actual_of_open`.  These reduction theorems are **not** a proof of
Theorem 1.

* BC1 (C0): `MQ`, `legOf`, `physTable`, `Theorem1At` (the body of 029 `DiskSource.Theorem1StatementOf` at one
  `n`, with the 083 actual period, nothing added), `ContactRep`; unfolding lemmas.
* BC2 (C1): `theorem1At_six` from 083 `actual_period_six` and 030 `regularDiskSix_eq_treeSum`.
* BC3 (C6): `rowIdeal_descent` (ℚ-descent of membership in the 009 row ideal) and
  `aeval_physTable_eq_zero_of_row` (a row-ideal element vanishes on every physical table).
* BC4 (C5 + C4.6): `FourDChart`, `contact_lift` (014 `four_dimensional_contact` in its 4.35 build of component
  251, plus BC3), `contact_lift_eval`, and the chart dictionary `aeval_raw_eq_physTable`.
* BC5 (C7/C8): `OpenPolynomialContact`, `OpenFourDChart` (OPEN), and the reduction theorems.
* BC6: non-vacuity lemmas `fourDChart_zero`, `not_fourDChart_one`, `chart_nonempty`.
* BC7 (C4.3): `shift_softcount_vanishing` — on one configuration with one 031 `ShiftWitness`, a degree-four contact
  representative vanishes on the physical table, given the shifted regularity and the disk soft zeros (node F at
  labels `≠ ⟨0, _⟩` is OPEN); `shift_softcount_vanishing_of_nodes` composes it with 227 and 235;
  `shift_softcount_pointwise` is the resulting (conditional) pointwise clause.  No residue, root separation or closure
  clause is used.
-/

set_option autoImplicit false

namespace YMEYM.EndgameFrame262

open MvPolynomial

noncomputable section

attribute [local instance] ConstrainedGramActual.optionLinearOrder

/-! ## BC1 (C0): definitions -/

/-- The rational Mandelstam ring of `h` retained (hard) legs `some i` and the eliminated parent leg `none`:
one variable per unordered pair of the `h + 1` labels (009 `ConstrainedGramActual.Mandelstam` over `ℚ`). -/
abbrev MQ (h : ℕ) : Type := ConstrainedGramActual.Mandelstam (K := ℚ) (ι := Fin h)

/-- The legs of a 029 configuration `(k, P)` at `n = h + 2`, relabelled for 009: `none ↦ P` (the parent),
`some i ↦ k (i + 1)` (the hard leg `i + 1`). -/
def legOf {V : Type*} (k : ℕ → V) (P : V) (h : ℕ) : Option (Fin h) → V
  | none => P
  | some i => k ((i : ℕ) + 1)

/-- The physical Mandelstam table of a leg assignment: `s_e = 2 B(leg a, leg b)` for the pair `e = (a, b)`
(the 009 normalization `physicalMatrix = 2 * componentBilin`). -/
def physTable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) {h : ℕ} (leg : Option (Fin h) → V) :
    ConstrainedGramActual.StrictPair (Option (Fin h)) → K :=
  fun e => 2 * B (leg e.1.1) (leg e.1.2)

/-- **The `n`-th clause of Theorem 1 for the actual period.**  Literally the body of 029
`DiskSource.Theorem1StatementOf B (fun n s => DiskActualPeriodSpecialization.actualPeriod K n s)` at one `n`
(beta-reduced), quantified over every characteristic-zero field `K : Type u`, every `V : Type v` and every
bilinear form.  No hypothesis is added.  This is a *statement*; it is proved here only for `n = 6`. -/
def Theorem1At.{u, v} (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V),
    (∀ v w, B v w = B w v) →
    (∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0) → B P P = 0 →
    (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0 →
    DiskSource.RegularChannels B k P n →
    DiskSource.diskSource B k P n
        (DiskActualPeriodSpecialization.actualPeriod K n (DiskSource.mandelstam B k P n)) =
      ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1))

/-- **Contact representation at level `h`** (`n = h + 2`).  Under exactly the hypotheses of `Theorem1At (h + 2)`
(written with `h` for `h + 2 - 2`), the difference disk source minus local chiral source is the evaluation of the
fixed rational Mandelstam polynomial `pc` on the physical table of the configuration.  A statement, never assumed
at level `h` in this file except through the named open statement `OpenPolynomialContact`. -/
def ContactRep.{u, v} (h : ℕ) (pc : MQ h) : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V),
    (∀ v w, B v w = B w v) →
    (∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0) → B P P = 0 →
    (∑ i ∈ Finset.Icc 1 h, k i) + P = 0 →
    DiskSource.RegularChannels B k P (h + 2) →
    DiskSource.diskSource B k P (h + 2)
        (DiskActualPeriodSpecialization.actualPeriod K (h + 2)
          (DiskSource.mandelstam B k P (h + 2))) -
      ChiralAction.treeSum B P ((List.range h).map fun i => k (i + 1)) =
    MvPolynomial.aeval (physTable B (legOf k P h)) pc

/-- `Theorem1At` at every even `n ≥ 6` is the 029 statement for the actual period (pure unfolding). -/
theorem theorem1StatementOf_of_theorem1At.{u, v}
    (H : ∀ n, 6 ≤ n → n % 2 = 0 → Theorem1At.{u, v} n)
    {K : Type u} [Field K] [CharZero K] {V : Type v} [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) :
    DiskSource.Theorem1StatementOf B
      (fun n s => DiskActualPeriodSpecialization.actualPeriod K n s) :=
  fun n hn hpar k P hsymm hnull hP hcons hreg => H n hn hpar K V B k P hsymm hnull hP hcons hreg

/-- `Theorem1At (h + 2)` is exactly the contact representation by the zero polynomial. -/
theorem theorem1At_iff_contactRep_zero.{u, v} (h : ℕ) :
    Theorem1At.{u, v} (h + 2) ↔ ContactRep.{u, v} h 0 := by
  have hh : h + 2 - 2 = h := Nat.add_sub_cancel h 2
  constructor
  · intro H K _ _ V _ _ B k P hs hn hP hc hr
    rw [map_zero, sub_eq_zero]
    have := H K V B k P hs (by rw [hh]; exact hn) hP (by rw [hh]; exact hc) hr
    rw [hh] at this
    exact this
  · intro H K _ _ V _ _ B k P hs hn hP hc hr
    rw [hh] at hn hc
    have := H K V B k P hs hn hP hc hr
    rw [map_zero, sub_eq_zero] at this
    rw [hh]
    exact this

/-! ## BC2 (C1): the six-point clause -/

/-- **`Theorem1At 6`** (the `n = 6` clause, from the frozen 083/030 results). -/
theorem theorem1At_six.{u, v} : Theorem1At.{u, v} 6 := by
  intro K _ _ V _ _ B k P hsymm hnull hP hcons hreg
  rw [DiskActualPeriodSpecialization.actual_period_six]
  exact DiskPeriodRegular.regularDiskSix_eq_treeSum B k P hsymm hnull hP hcons hreg

/-! ## BC3 (C6): descent to `ℚ` and evaluation on physical tables -/

section

variable {σ : Type*} {K : Type*} [Field K] [CharZero K]

/-- A `ℚ`-linear retraction of `ℚ → K` exists (left inverse of `Algebra.linearMap ℚ K`). -/
theorem exists_ratRetraction (K : Type*) [Field K] [CharZero K] :
    ∃ l : K →ₗ[ℚ] ℚ, ∀ q : ℚ, l (algebraMap ℚ K q) = q := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ K)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ K).injective)
  exact ⟨g, fun q => by simpa using LinearMap.congr_fun hg q⟩

/-- Coefficientwise application of a `ℚ`-linear functional `l : K → ℚ`. -/
def coeffRetract (l : K →ₗ[ℚ] ℚ) (p : MvPolynomial σ K) : MvPolynomial σ ℚ :=
  ∑ m ∈ p.support, monomial m (l (p.coeff m))

theorem coeff_coeffRetract (l : K →ₗ[ℚ] ℚ) (p : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (coeffRetract l p).coeff m = l (p.coeff m) := by
  classical
  rw [coeffRetract, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm, map_zero]

theorem coeffRetract_zero (l : K →ₗ[ℚ] ℚ) : coeffRetract l (0 : MvPolynomial σ K) = 0 := by
  refine MvPolynomial.ext _ _ fun m => ?_
  simp [coeff_coeffRetract]

theorem coeffRetract_add (l : K →ₗ[ℚ] ℚ) (p q : MvPolynomial σ K) :
    coeffRetract l (p + q) = coeffRetract l p + coeffRetract l q := by
  refine MvPolynomial.ext _ _ fun m => ?_
  simp [coeff_coeffRetract]

theorem coeffRetract_map (l : K →ₗ[ℚ] ℚ) (hl : ∀ q : ℚ, l (algebraMap ℚ K q) = q)
    (q : MvPolynomial σ ℚ) : coeffRetract l (map (algebraMap ℚ K) q) = q := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_coeffRetract, coeff_map, hl]

theorem coeffRetract_mul_map (l : K →ₗ[ℚ] ℚ) (p : MvPolynomial σ K) (q : MvPolynomial σ ℚ) :
    coeffRetract l (p * map (algebraMap ℚ K) q) = coeffRetract l p * q := by
  classical
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_coeffRetract, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_coeffRetract, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- **Descent of ideal membership along `ℚ → K`** (a field of characteristic zero): if the image of `p` lies in
the ideal generated by the images of `S`, then `p` lies in the ideal generated by `S`. -/
theorem mem_span_of_map_mem_span (K : Type*) [Field K] [CharZero K]
    (S : Set (MvPolynomial σ ℚ)) (p : MvPolynomial σ ℚ)
    (hp : map (algebraMap ℚ K) p ∈ Ideal.span (map (algebraMap ℚ K) '' S)) :
    p ∈ Ideal.span S := by
  obtain ⟨l, hl⟩ := exists_ratRetraction K
  have key : ∀ x ∈ Ideal.span (map (algebraMap ℚ K) '' S), ∀ c : MvPolynomial σ K,
      coeffRetract l (c * x) ∈ Ideal.span S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      intro c
      rw [coeffRetract_mul_map]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hg)
    | zero =>
      intro c
      rw [mul_zero, coeffRetract_zero]
      exact Ideal.zero_mem _
    | add x y _ _ hx hy =>
      intro c
      rw [mul_add, coeffRetract_add]
      exact Ideal.add_mem _ (hx c) (hy c)
    | smul a x _ hx =>
      intro c
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (c * a)
  have h1 := key _ hp 1
  rwa [one_mul, coeffRetract_map l hl] at h1

end

section

variable {ν : Type*} [LinearOrder ν]

theorem map_offEntry (K : Type*) [Field K] [CharZero K] (i j : ν) :
    map (algebraMap ℚ K) (ConstrainedGramActual.offEntry (K := ℚ) i j) =
      ConstrainedGramActual.offEntry (K := K) i j := by
  unfold ConstrainedGramActual.offEntry
  split_ifs <;> simp

theorem map_row [Fintype ν] (K : Type*) [Field K] [CharZero K] (i : ν) :
    map (algebraMap ℚ K) (ConstrainedGramActual.row (K := ℚ) i) =
      ConstrainedGramActual.row (K := K) i := by
  simp only [ConstrainedGramActual.row, map_sum, map_offEntry]

end

/-- **C6a: descent of the row ideal.**  Membership of the base change of a rational Mandelstam polynomial in the
009 conservation-row ideal over any characteristic-zero field implies membership over `ℚ`.  No hypothesis on `h`. -/
theorem rowIdeal_descent (h : ℕ) (K : Type*) [Field K] [CharZero K] (pc : MQ h)
    (hK : Ideal.Quotient.mk (ConstrainedGramActual.rowIdeal (K := K) (ν := Option (Fin h)))
      (MvPolynomial.map (algebraMap ℚ K) pc) = 0) :
    Ideal.Quotient.mk (ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h))) pc = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem] at hK ⊢
  apply mem_span_of_map_mem_span K _ pc
  have himg : map (algebraMap ℚ K) '' Set.range (ConstrainedGramActual.row (K := ℚ) (ν := Option (Fin h))) =
      Set.range (ConstrainedGramActual.row (K := K) (ν := Option (Fin h))) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    exact map_row K i
  rw [himg]
  exact hK

/-- **C6b: evaluation.**  A rational Mandelstam polynomial in the row ideal vanishes on the physical table of
every symmetric, null, conserved leg assignment, in every characteristic-zero field and every `V` (degenerate `B`
and any dimension included). -/
theorem aeval_physTable_eq_zero_of_row (h : ℕ) {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (pc : MQ h)
    (hpc : Ideal.Quotient.mk (ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h))) pc = 0)
    (B : LinearMap.BilinForm K V) (leg : Option (Fin h) → V)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ o, B (leg o) (leg o) = 0)
    (hcons : ∑ o, leg o = 0) :
    MvPolynomial.aeval (physTable B leg) pc = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem] at hpc
  have hle : ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h)) ≤
      RingHom.ker (MvPolynomial.aeval (R := ℚ) (physTable B leg)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hrow := ConstrainedGramActual.offEval_row (K := ℚ)
      (fun a b : Option (Fin h) => 2 * B (leg a) (leg b))
      (fun a b => by show 2 * B (leg a) (leg b) = 2 * B (leg b) (leg a); rw [hsymm])
      (fun a => by
        show ∑ j, 2 * B (leg a) (leg j) = 0
        rw [← Finset.mul_sum, ← map_sum (B (leg a)), hcons, map_zero, mul_zero])
      i
    simp only [hnull, mul_zero, neg_zero] at hrow
    exact hrow
  exact hle hpc

/-! ## BC4 (C5 + C4.6): the contact lift through the migrated 014 theorem -/

/-- The algebraically closed coefficient field of the four-dimensional step. -/
abbrev Kbar : Type := AlgebraicClosure ℚ

/-- **The four-dimensional chart predicate** (C4's conclusion): some component polynomial `g` outside the 009
shell ideal of the four-dimensional split metric `NullShiftDomain.gram` such that the base change of `pc` pulled back
by the actual 009 map `raw` vanishes at every shell point where `g` does not vanish. -/
def FourDChart (h : ℕ) (pc : MQ h) : Prop :=
  ∃ g : ConstrainedGramActual.Component (K := Kbar) (ι := Fin h) (σ := Fin 4),
    g ∉ ConstrainedGramActual.shellIdeal (NullShiftDomain.gram (K := Kbar)) ∧
      ∀ x : Fin h × Fin 4 → Kbar,
        x ∈ MvPolynomial.zeroLocus Kbar
            (ConstrainedGramActual.shellIdeal (ι := Fin h) (NullShiftDomain.gram (K := Kbar))) →
          MvPolynomial.aeval x g ≠ 0 →
            MvPolynomial.aeval x (ConstrainedGramActual.raw (ι := Fin h)
              (NullShiftDomain.gram (K := Kbar)) (MvPolynomial.map (algebraMap ℚ Kbar) pc)) = 0

theorem gram_symm {K : Type*} [Field K] (x y : Fin 4 → K) :
    Matrix.toBilin' (NullShiftDomain.gram (K := K)) x y =
      Matrix.toBilin' (NullShiftDomain.gram (K := K)) y x := by
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply',
    ← NullShiftDomain.B_eq_dotProduct_gram_mulVec, ← NullShiftDomain.B_eq_dotProduct_gram_mulVec,
    NullShiftDomain.B_comm]

theorem gram_separatingLeft {K : Type*} [Field K] :
    (Matrix.toBilin' (NullShiftDomain.gram (K := K))).SeparatingLeft := by
  intro x hx
  apply NullShiftDomain.B_nondegenerate
  intro w
  rw [NullShiftDomain.B_eq_dotProduct_gram_mulVec, ← Matrix.toBilin'_apply']
  exact hx w

theorem totalDegree_map_rat_le {σ : Type*} (K : Type*) [Field K] [CharZero K]
    (p : MvPolynomial σ ℚ) : (map (algebraMap ℚ K) p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset _ _)

/-- **C5 (contact lift).**  A rational Mandelstam polynomial of degree at most four whose base change satisfies the
four-dimensional chart predicate lies in the rational row ideal (014 `four_dimensional_contact` over
`AlgebraicClosure ℚ`, then `rowIdeal_descent`). -/
theorem contact_lift (h : ℕ) (hh : 3 ≤ h) (pc : MQ h) (hdeg : pc.totalDegree ≤ 4)
    (hc : FourDChart h pc) :
    Ideal.Quotient.mk (ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h))) pc = 0 := by
  obtain ⟨g, hg, hv⟩ := hc
  refine rowIdeal_descent h Kbar pc ?_
  exact GramPhysicalInjection.four_dimensional_contact (K := Kbar) (ι := Fin h)
    NullShiftDomain.gram gram_symm gram_separatingLeft (by rw [Fintype.card_fin]; omega) hg
    (MvPolynomial.map (algebraMap ℚ Kbar) pc) ((totalDegree_map_rat_le Kbar pc).trans hdeg) hv

/-- **C5 evaluated.**  Under the chart predicate, `pc` vanishes on every symmetric, null, conserved configuration in
every characteristic-zero field and every `V`. -/
theorem contact_lift_eval (h : ℕ) (hh : 3 ≤ h) (pc : MQ h) (hdeg : pc.totalDegree ≤ 4)
    (hc : FourDChart h pc) {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (leg : Option (Fin h) → V)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ o, B (leg o) (leg o) = 0)
    (hcons : ∑ o, leg o = 0) :
    MvPolynomial.aeval (physTable B leg) pc = 0 :=
  aeval_physTable_eq_zero_of_row h pc (contact_lift h hh pc hdeg hc) B leg hsymm hnull hcons

/-- The explicit legs of a component point `x`: `some i ↦ (x (i, μ))_μ`, `none ↦ −∑ hard` (the 009 `momentum`). -/
def chartLeg {K σ : Type*} [Field K] {h : ℕ} (x : Fin h × σ → K) : Option (Fin h) → σ → K
  | none => -∑ i, fun μ => x (i, μ)
  | some i => fun μ => x (i, μ)

theorem aeval_momentum_eq_chartLeg {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    [DecidableEq σ] {h : ℕ} (x : Fin h × σ → K) (o : Option (Fin h)) :
    (fun a => MvPolynomial.aeval x (ConstrainedGramActual.momentum (K := K) (ι := Fin h) (σ := σ) o a)) =
      chartLeg x o := by
  funext a
  cases o with
  | none => simp [ConstrainedGramActual.hard, chartLeg, Finset.sum_apply]
  | some i => simp [ConstrainedGramActual.momentum, ConstrainedGramActual.hard, chartLeg]

/-- **C4.6 (chart dictionary).**  At every component point `x` (on the shell locus or not), the actual 009 pullback
of the base change of `pc` evaluates to `pc` on the physical table of the explicit legs `chartLeg x`. -/
theorem aeval_raw_eq_physTable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]
    {h : ℕ} (G : Matrix σ σ K) (x : Fin h × σ → K) (pc : MQ h) :
    MvPolynomial.aeval x (ConstrainedGramActual.raw G (MvPolynomial.map (algebraMap ℚ K) pc)) =
      MvPolynomial.aeval (physTable (Matrix.toBilin' G) (chartLeg x)) pc := by
  induction pc using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p e hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]
    congr 1
    rw [ConstrainedGramActual.aeval_raw_X, aeval_momentum_eq_chartLeg, aeval_momentum_eq_chartLeg]
    rfl

/-! ## BC5 (C7/C8): the two open statements and the reduction -/

/-- **OPEN (C3).**  Polynomiality of the contact term: at every even level `h ≥ 6`, *given* the lower-level
clauses (`4 ≤ h' < h`, even; at both universe instances used below), the difference disk source minus local chiral
source is represented, for all configurations and both universe instances, by one rational Mandelstam polynomial of
total degree at most four.  Paper: pole cancellation of `A_disk − A_χ` by induction on the cuts (`eq:gd-sewing`,
`eq:gd-boundary-cut`, Section `sec:main-proof`).  NOT proved anywhere in this project. -/
def OpenPolynomialContact.{u, v} : Prop :=
  ∀ h, 6 ≤ h → Even h →
    (∀ h', 4 ≤ h' → h' < h → Even h' →
      Theorem1At.{0, 0} (h' + 2) ∧ Theorem1At.{u, v} (h' + 2)) →
    ∃ pc : MQ h, pc.totalDegree ≤ 4 ∧ ContactRep.{0, 0} h pc ∧ ContactRep.{u, v} h pc

/-- **OPEN (C4).**  Four-dimensional uniqueness on a Zariski chart: every degree-at-most-four contact
representative (in the universe-`0` instance) satisfies the four-dimensional chart predicate.  Paper:
four-dimensional soft/shift uniqueness on a Zariski-dense chart of the shell variety (Section `sec:main-proof`,
equal-split softness).  NOT proved anywhere in this project. -/
def OpenFourDChart : Prop :=
  ∀ h, 6 ≤ h → Even h → ∀ pc : MQ h, pc.totalDegree ≤ 4 → ContactRep.{0, 0} h pc →
    FourDChart h pc

theorem legOf_null {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0) (hP : B P P = 0) :
    ∀ o, B (legOf k P h o) (legOf k P h o) = 0
  | none => hP
  | some i => hnull _ (by omega) (by have := i.isLt; omega)

theorem sum_fin_eq_sum_Icc {V : Type*} [AddCommMonoid V] (k : ℕ → V) (h : ℕ) :
    ∑ i : Fin h, k ((i : ℕ) + 1) = ∑ i ∈ Finset.Icc 1 h, k i := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_Icc_succ_top (by omega), ← ih]
    simp

theorem sum_legOf {V : Type*} [AddCommGroup V] (k : ℕ → V) (P : V) (h : ℕ) :
    ∑ o, legOf k P h o = (∑ i ∈ Finset.Icc 1 h, k i) + P := by
  rw [Fintype.sum_option]
  simp only [legOf]
  rw [sum_fin_eq_sum_Icc, add_comm]

theorem legOf_sum {V : Type*} [AddCommGroup V] (k : ℕ → V) (P : V) (h : ℕ)
    (hcons : (∑ i ∈ Finset.Icc 1 h, k i) + P = 0) : ∑ o, legOf k P h o = 0 := by
  rw [sum_legOf]
  exact hcons

/-- A contact representative in the row ideal gives the clause of Theorem 1 at that level. -/
theorem theorem1At_of_contactRep_row.{u, v} {h : ℕ} {pc : MQ h} (hrep : ContactRep.{u, v} h pc)
    (hrow : Ideal.Quotient.mk (ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h))) pc = 0) :
    Theorem1At.{u, v} (h + 2) := by
  intro K _ _ V _ _ B k P hsymm hnull hP hcons hreg
  rw [Nat.add_sub_cancel] at hnull hcons ⊢
  have hr := hrep K V B k P hsymm hnull hP hcons hreg
  rw [aeval_physTable_eq_zero_of_row h pc hrow B (legOf k P h) hsymm
    (legOf_null B k P h hnull hP) (legOf_sum k P h hcons), sub_eq_zero] at hr
  exact hr

/-- The induction of the frame, carrying both universe instances (the open C4 statement consumes the
universe-`0` contact representation).  **Reduction only: Theorem 1 stays OPEN.** -/
theorem theorem1At_pair_of_open.{u, v} (h3 : OpenPolynomialContact.{u, v}) (h4 : OpenFourDChart) :
    ∀ h, 4 ≤ h → Even h → Theorem1At.{0, 0} (h + 2) ∧ Theorem1At.{u, v} (h + 2) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro h4le heven
    by_cases h6 : h < 6
    · have h4eq : h = 4 := by
        obtain ⟨r, hr⟩ := heven
        omega
      subst h4eq
      exact ⟨theorem1At_six.{0, 0}, theorem1At_six.{u, v}⟩
    · have h6' : 6 ≤ h := by omega
      obtain ⟨pc, hdeg, hrep0, hrep⟩ :=
        h3 h h6' heven fun h' h'4 h'lt h'e => ih h' h'lt h'4 h'e
      have hrow := contact_lift h (by omega) pc hdeg (h4 h h6' heven pc hdeg hrep0)
      exact ⟨theorem1At_of_contactRep_row hrep0 hrow, theorem1At_of_contactRep_row hrep hrow⟩

/-- **Reduction of Theorem 1 (clausewise) to the two named open statements.**  THIS IS A REDUCTION, NOT A PROOF
OF THEOREM 1: `h3` (C3, polynomiality of the contact term) and `h4` (C4, four-dimensional chart vanishing) are OPEN.
Everything else in the chain (C0, C1, C5, C6, C7, C8) is proved. -/
theorem theorem1At_all_of_open.{u, v} (h3 : OpenPolynomialContact.{u, v}) (h4 : OpenFourDChart) :
    ∀ n, 6 ≤ n → n % 2 = 0 → Theorem1At.{u, v} n := by
  intro n hn hpar
  have he : Even (n - 2) := Nat.even_iff.mpr (by omega)
  have H := (theorem1At_pair_of_open h3 h4 (n - 2) (by omega) he).2
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at H

/-- **Reduction of Theorem 1 (029 form, actual period) to the two named open statements.**  THIS IS A
REDUCTION, NOT A PROOF OF THEOREM 1: `h3` and `h4` are OPEN. -/
theorem theorem1_actual_of_open.{u, v} (h3 : OpenPolynomialContact.{u, v}) (h4 : OpenFourDChart)
    {K : Type u} [Field K] [CharZero K] {V : Type v} [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) :
    DiskSource.Theorem1StatementOf B
      (fun n s => DiskActualPeriodSpecialization.actualPeriod K n s) :=
  theorem1StatementOf_of_theorem1At (theorem1At_all_of_open h3 h4) B

/-! ## BC6: non-vacuity of the chart predicate -/

/-- The chart predicate is not trivially false: it holds for the zero polynomial (`g = 1`; `1 ∉ shellIdeal` because
the four-dimensional shell ideal is prime, 004 `FixedSumThirdLegCoordinates.actual_ideal_isPrime`). -/
theorem fourDChart_zero (h : ℕ) (hh : 3 ≤ h) : FourDChart h 0 := by
  refine ⟨1, ?_, fun x _ _ => by simp⟩
  have hprime := FixedSumThirdLegCoordinates.actual_ideal_isPrime (K := Kbar) (ι := Fin h)
    NullShiftDomain.gram gram_symm gram_separatingLeft (by simp) (by rw [Fintype.card_fin]; omega)
    (0 : Fin 4 → Kbar)
  exact (Ideal.ne_top_iff_one _).mp hprime.ne_top

/-- The chart predicate is not trivially true: it fails for the constant `1` (by the proved contact lift and the
evaluation at the zero configuration). -/
theorem not_fourDChart_one (h : ℕ) (hh : 3 ≤ h) : ¬ FourDChart h 1 := by
  intro hc
  have hrow := contact_lift h hh 1 (by simp) hc
  have h0 := aeval_physTable_eq_zero_of_row h (1 : MQ h) hrow (K := ℚ) (V := ℚ)
    (0 : LinearMap.BilinForm ℚ ℚ) (fun _ => 0) (fun _ _ => rfl) (fun _ => by simp) (by simp)
  simp at h0

/-- A polynomial outside the shell ideal has a nonempty chart (009 `generic_vanishing_mem_shell` with `f = 1`). -/
theorem chart_nonempty (h : ℕ) (hh : 3 ≤ h)
    {g : ConstrainedGramActual.Component (K := Kbar) (ι := Fin h) (σ := Fin 4)}
    (hg : g ∉ ConstrainedGramActual.shellIdeal (NullShiftDomain.gram (K := Kbar))) :
    ∃ x ∈ MvPolynomial.zeroLocus Kbar
        (ConstrainedGramActual.shellIdeal (ι := Fin h) (NullShiftDomain.gram (K := Kbar))),
      MvPolynomial.aeval x g ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_and, ne_eq, not_not] at hne
  apply hg
  have h1 := ConstrainedGramActual.generic_vanishing_mem_shell (K := Kbar) (ι := Fin h)
    NullShiftDomain.gram gram_symm gram_separatingLeft (by simp) (by rw [Fintype.card_fin]; omega)
    hg (1 : ConstrainedGramActual.Mandelstam (K := Kbar) (ι := Fin h))
    (fun x hx hgx => absurd (hne x hx) hgx)
  rw [map_one] at h1
  rw [(Ideal.eq_top_iff_one _).mpr h1]
  exact Submodule.mem_top


/-! ## BC7 (C4.3): the soft-count lemma on one conserved shift

Everything below is about ONE four-dimensional (or any) configuration `p` carrying ONE 031 `ShiftWitness`.  The
disk soft zeros `hpion`, `hsing` are hypotheses (node F at labels `≠ ⟨0, _⟩` is OPEN; label `⟨0, _⟩` is 227; `hsing` is
235 `hsing_of_witness` under its node-I conditions).  No residue, root separation or closure clause is used. -/

section

/-- Ring homomorphisms commute with rational `aeval` (any two ring homomorphisms out of `ℚ` agree). -/
theorem aeval_ringHom_comp {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →+* B) (g : σ → A) (p : MvPolynomial σ ℚ) :
    MvPolynomial.aeval (fun i => φ (g i)) p = φ (MvPolynomial.aeval g p) := by
  rw [MvPolynomial.map_aeval, RingHom.ext_rat (φ.comp (algebraMap ℚ A)) (algebraMap ℚ B),
    MvPolynomial.aeval_eq_eval₂Hom]

/-- Degree count: `aeval` of a rational polynomial of total degree `D` at polynomials of degree `≤ d` has degree
`≤ d · D`. -/
theorem natDegree_aeval_le {σ K : Type*} [Field K] [CharZero K] (q : σ → Polynomial K) (d : ℕ)
    (hq : ∀ e, (q e).natDegree ≤ d) (p : MvPolynomial σ ℚ) :
    (MvPolynomial.aeval q p).natDegree ≤ d * p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun v hv => ?_
  rw [MvPolynomial.aeval_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (algebraMap ℚ (Polynomial K) (p.coeff v)).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]
    exact Polynomial.natDegree_C _
  rw [h1, zero_add]
  unfold Finsupp.prod
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h2 : ∑ i ∈ v.support, (q i ^ v i).natDegree ≤ ∑ i ∈ v.support, v i * d :=
    Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hq i))
  refine h2.trans ?_
  rw [← Finset.sum_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (MvPolynomial.le_totalDegree hv)

/-- A zero of order `m` of the expansion at `z = r + X` of a polynomial is a root of order `m`. -/
theorem dvd_of_epsr_eq {K : Type*} [Field K] (r : K) (q : Polynomial K) (m : ℕ)
    (A : PowerSeries K)
    (h : SourceShiftSoft.εr r (algebraMap (Polynomial K) (RatFunc K) q) =
      ChiralSoftRegular.inclusion (PowerSeries.X ^ m * A)) :
    (Polynomial.X - Polynomial.C r) ^ m ∣ q := by
  rw [SourceShiftSoft.εr_algebraMap] at h
  have hc := SourceShiftSoft.inclusion_injective h
  have hdvd : (Polynomial.X : Polynomial K) ^ m ∣ q.comp (Polynomial.X + Polynomial.C r) := by
    refine Polynomial.X_pow_dvd_iff.mpr fun d hd => ?_
    have h0 := congrArg (PowerSeries.coeff d) hc
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), Polynomial.coeff_coe] at h0
    exact h0
  have himg := map_dvd (Polynomial.compRingHom (Polynomial.X - Polynomial.C r)) hdvd
  rw [map_pow] at himg
  simpa only [Polynomial.coe_compRingHom_apply, Polynomial.X_comp,
    SourceShiftSoft.comp_add_comp_sub] using himg

/-- The shifted metric is symmetric when `G` is. -/
theorem metric_symm {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x) (v w : ι → RatFunc K) :
    CayleyDegree.metric G v w = CayleyDegree.metric G w v := by
  have hmat : ∀ a b, G a b = G b a := by
    intro a b
    simpa using hG (Pi.single a 1) (Pi.single b 1)
  simp only [CayleyDegree.metric, Matrix.toBilin'_apply, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hmat b a]
  ring

/-- The pairing of two shifted momenta: `B(p_o, p_o') (1 − z a_o) (1 − z a_o')`. -/
theorem metric_shifted {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Type*} (G : Matrix ι ι K) (p : I → ι → K) (a : I → K) (o o' : I) :
    CayleyDegree.metric G (ChiralShift.shifted p a o) (ChiralShift.shifted p a o') =
      RatFunc.C (Matrix.toBilin' G (p o) (p o')) * (1 - RatFunc.X * RatFunc.C (a o)) *
        (1 - RatFunc.X * RatFunc.C (a o')) := by
  simp only [ChiralShift.shifted, AffineChannel.momentum, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, AffineChannel.metric_constant, map_neg, LinearMap.neg_apply,
    map_mul]
  ring

/-- The shifted physical table as polynomials in the shift parameter (auxiliary). -/
def shiftTable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) :
    ConstrainedGramActual.StrictPair (Option (Fin N)) → Polynomial K := fun e =>
  Polynomial.C (2 * Matrix.toBilin' G (p e.1.1) (p e.1.2)) *
    (1 - Polynomial.C (a e.1.1) * Polynomial.X) * (1 - Polynomial.C (a e.1.2) * Polynomial.X)

theorem natDegree_shiftTable_le {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (e : ConstrainedGramActual.StrictPair (Option (Fin N))) :
    (shiftTable G p a e).natDegree ≤ 2 := by
  unfold shiftTable
  compute_degree

/-- The shifted physical table is the image of `shiftTable`, so `pc` evaluated on it is the image of one
polynomial of the shift parameter. -/
theorem aeval_physTable_shifted {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] [CharZero K] {N : ℕ} (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (pc : MQ N) :
    MvPolynomial.aeval (physTable (CayleyDegree.metric G) (ChiralShift.shifted p a)) pc =
      algebraMap (Polynomial K) (RatFunc K) (MvPolynomial.aeval (shiftTable G p a) pc) := by
  have hfun : physTable (CayleyDegree.metric G) (ChiralShift.shifted p a) =
      fun e => algebraMap (Polynomial K) (RatFunc K) (shiftTable G p a e) := by
    funext e
    simp only [physTable, shiftTable, metric_shifted, map_mul, map_sub, map_one,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_ofNat]
    ring
  rw [hfun]
  exact aeval_ringHom_comp _ _ _

/-- At `z = 0` the shifted table is the undeformed physical table. -/
theorem aeval_shiftTable_eval_zero {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] [CharZero K] {N : ℕ}
    (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (pc : MQ N) :
    (MvPolynomial.aeval (shiftTable G p a) pc).eval 0 =
      MvPolynomial.aeval (physTable (Matrix.toBilin' G) p) pc := by
  have h := aeval_ringHom_comp (Polynomial.evalRingHom (0 : K)) (shiftTable G p a) pc
  rw [Polynomial.coe_evalRingHom] at h
  have hfun : (fun e => Polynomial.eval 0 (shiftTable G p a e)) = physTable (Matrix.toBilin' G) p := by
    funext e
    simp [shiftTable, physTable]
  rw [← h, hfun]

/-- The legs of `kOf q` relabelled back are `q`. -/
theorem legOf_kOf {K : Type*} [Zero K] {ι : Type*} {N : ℕ} (q : Option (Fin N) → ι → K) :
    legOf (DiskShiftFamily.kOf q) (q none) N = q := by
  funext o
  cases o with
  | none => rfl
  | some i =>
    have hk : DiskShiftFamily.kOf q ((i : ℕ) + 1) = q (some ⟨(i : ℕ) + 1 - 1, by omega⟩) :=
      dite_eq_left ⟨by omega, by omega⟩
    simp only [legOf, hk]
    congr 2

/-- Conservation of the shifted momenta, from the witness field `hshift` at `z = 0` and `z = 1`. -/
theorem shifted_sum_zero {K : Type*} [Field K] {ι : Type*} {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) :
    ∑ o, ChiralShift.shifted p a o = 0 := by
  funext j
  have h0 : ∑ o, p o j = 0 := by
    have := congrFun (hshift 0) j
    simpa [Finset.sum_apply] using this
  have h1 : ∑ o, a o * p o j = 0 := by
    have := congrFun (hshift 1) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, sub_mul,
      Finset.sum_sub_distrib, h0, zero_sub, neg_eq_zero, Pi.zero_apply] at this
    exact this
  rw [Finset.sum_apply, Pi.zero_apply]
  have hsh : ∀ o, ChiralShift.shifted p a o j =
      RatFunc.C (p o j) - RatFunc.X * RatFunc.C (a o * p o j) := by
    intro o
    simp only [ChiralShift.shifted, AffineChannel.momentum, AffineChannel.constant, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.neg_apply, map_neg]
    ring
  simp only [hsh, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← map_sum, ← map_sum, h0, h1, map_zero, mul_zero, sub_zero]

/-- **Tree pion zero** on the shift (028/002): the expansion of the local source at a pion point has a zero. -/
theorem tree_pion_zero {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] [CharZero K] {N : ℕ}
    (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (s : DiskFirstDifference.ShiftWitness G p)
    (i : Fin N) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a (some i))⁻¹
          (SourceShiftNumerator.Az p s.a G none (DiskShiftFamily.hardWord N)) =
        ChiralSoftRegular.inclusion (PowerSeries.X * A) := by
  have hi0 : (some i : Option (Fin N)) ∈ DiskShiftFamily.hardWord N :=
    DiskShiftFamily.mem_hardWord.mpr (Option.some_ne_none i)
  obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem hi0
  have hklen : k < ((DiskShiftFamily.hardWord N).map
      (SourceShiftSoft.shiftSeries p s.a (s.a (some i))⁻¹)).length := by simpa using hk
  have hsoft : ChiralSoftRegular.atZero ((DiskShiftFamily.hardWord N).map
      (SourceShiftSoft.shiftSeries p s.a (s.a (some i))⁻¹))[k] = 0 := by
    rw [List.getElem_map, hwk, SourceShiftSoft.atZero_shiftSeries, inv_mul_cancel₀ (s.ha0 _),
      sub_self, zero_smul]
  obtain ⟨A, hA⟩ := SourceSoftSeries.treeSum_soft_order_one G
    (SourceShiftSoft.shiftSeries p s.a (s.a (some i))⁻¹ none) _ k hklen hsoft
    (SourceShiftSoft.null_atZero_shiftSeries G p s.a _ _ fun o _ => hnull o) (s.hrp (some i) hi0)
  exact ⟨A, by rw [SourceShiftNumerator.Az, SourceShiftSoft.εr_Az]; exact hA⟩

/-- **Tree singlet zero** on the shift (base `singlet_soft_order_four`): order four at the singlet point. -/
theorem tree_singlet_zero {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a none)⁻¹
          (SourceShiftNumerator.Az p s.a G none (DiskShiftFamily.hardWord N)) =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 4 * A) := by
  obtain ⟨A, hA⟩ := ChiralSoftRegular.singlet_soft_order_four G
    (fun j => PowerSeries.C (-(s.a none * p none j)))
    ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p s.a (s.a none)⁻¹)) s.hrφ
  rw [← SourceShiftSoft.lift_shiftSeries_singlet p s.a none (s.ha0 none)] at hA
  exact ⟨A, by rw [SourceShiftNumerator.Az, SourceShiftSoft.εr_Az]; exact hA⟩

/-- Dictionary (031/083, definitional): the shifted disk source is the 029 source of the shifted configuration with
the actual period. -/
theorem diskAz_eq_diskSource_actual {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] [CharZero K] {N : ℕ}
    (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) :
    DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a =
      DiskSource.diskSource (CayleyDegree.metric G) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
        (ChiralShift.shifted p a none) (N + 2)
        (DiskActualPeriodSpecialization.actualPeriod (RatFunc K) (N + 2)
          (DiskSource.mandelstam (CayleyDegree.metric G)
            (DiskShiftFamily.kOf (ChiralShift.shifted p a)) (ChiralShift.shifted p a none) (N + 2))) :=
  rfl

/-- Dictionary (031/083, definitional): the undeformed disk source is the 029 source with the actual period. -/
theorem diskAt_eq_diskSource_actual {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] [CharZero K] {N : ℕ}
    (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) :
    DiskShiftFamily.diskAt DiskActualPeriodFamily.family G p =
      DiskSource.diskSource (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2)
        (DiskActualPeriodSpecialization.actualPeriod K (N + 2)
          (DiskSource.mandelstam (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))) :=
  rfl

/-- Dictionary (028, definitional up to the 031 relabelling): the shifted local source is the 029 tree side. -/
theorem Az_eq_treeSum_range {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) :
    SourceShiftNumerator.Az p a G none (DiskShiftFamily.hardWord N) =
      ChiralAction.treeSum (CayleyDegree.metric G) (ChiralShift.shifted p a none)
        ((List.range N).map fun i => DiskShiftFamily.kOf (ChiralShift.shifted p a) (i + 1)) := by
  rw [DiskShiftFamily.range_map_kOf]
  rfl

/-- The contact representation, instantiated on the conserved shift over `RatFunc K`: the shifted difference
disk source minus local source is the image of ONE polynomial of the shift parameter. -/
theorem shift_difference_eq {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (G : Matrix ι ι K) (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    {N : ℕ} (p : Option (Fin N) → ι → K) (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (a : Option (Fin N) → K) (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (pc : MQ N) (hrep : ContactRep.{0, 0} N pc)
    (hregz : DiskSource.RegularChannels (CayleyDegree.metric G)
      (DiskShiftFamily.kOf (ChiralShift.shifted p a)) (ChiralShift.shifted p a none) (N + 2)) :
    DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a -
        SourceShiftNumerator.Az p a G none (DiskShiftFamily.hardWord N) =
      algebraMap (Polynomial K) (RatFunc K) (MvPolynomial.aeval (shiftTable G p a) pc) := by
  have hnullS : ∀ o, CayleyDegree.metric G (ChiralShift.shifted p a o)
      (ChiralShift.shifted p a o) = 0 := by
    intro o
    rw [metric_shifted, hnull o, map_zero, zero_mul, zero_mul]
  have hk : ∀ i, 1 ≤ i → i ≤ N →
      CayleyDegree.metric G (DiskShiftFamily.kOf (ChiralShift.shifted p a) i)
        (DiskShiftFamily.kOf (ChiralShift.shifted p a) i) = 0 := by
    intro i h1 h2
    have hki : DiskShiftFamily.kOf (ChiralShift.shifted p a) i =
        ChiralShift.shifted p a (some ⟨i - 1, by omega⟩) := dite_eq_left ⟨h1, h2⟩
    rw [hki]
    exact hnullS _
  have hcons : (∑ i ∈ Finset.Icc 1 N, DiskShiftFamily.kOf (ChiralShift.shifted p a) i) +
      ChiralShift.shifted p a none = 0 := by
    rw [← sum_legOf, legOf_kOf]
    exact shifted_sum_zero p a hshift
  have hrz := hrep (RatFunc K) (ι → RatFunc K) (CayleyDegree.metric G)
    (DiskShiftFamily.kOf (ChiralShift.shifted p a)) (ChiralShift.shifted p a none)
    (metric_symm G hG) hk (hnullS none) hcons hregz
  rw [legOf_kOf, aeval_physTable_shifted] at hrz
  rw [← hrz, diskAz_eq_diskSource_actual, Az_eq_treeSum_range]

/-- **C4.3 — the soft-count lemma.**  On one configuration `p` carrying one 031 `ShiftWitness` `s`, a
degree-at-most-four contact representative `pc` (universe-`0` instance of `ContactRep`) vanishes on the physical
table of `p`, given the shifted regularity `hregz` and the disk soft zeros `hpion` (all pion labels; OPEN at labels
`≠ ⟨0, _⟩`, node F) and `hsing` (235 under its node-I conditions).  Route: the contact representation at
`K := RatFunc K` makes `diskAz − Az` the image of one polynomial of degree `≤ 8` in the shift parameter; it has a
zero at every pion point and a triple zero at the singlet point (tree side: 002/base soft theorems); 028/base
`SoftUniqueness.eq_zero_of_pion_singlet` kills it; evaluate at `z = 0`.  No residue, no root separation, no closure
clause.  Not a statement about Theorem 1 by itself. -/
theorem shift_softcount_vanishing {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (G : Matrix ι ι K) (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    {N : ℕ} (hN : 6 ≤ N) (p : Option (Fin N) → ι → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (s : DiskFirstDifference.ShiftWitness G p) (pc : MQ N) (hdeg : pc.totalDegree ≤ 4)
    (hrep : ContactRep.{0, 0} N pc)
    (hregz : DiskSource.RegularChannels (CayleyDegree.metric G)
      (DiskShiftFamily.kOf (ChiralShift.shifted p s.a)) (ChiralShift.shifted p s.a none) (N + 2))
    (hpion : ∀ i : Fin N, ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        ChiralSoftRegular.inclusion (PowerSeries.X * A))
    (hsing : ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a none)⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 3 * A)) :
    MvPolynomial.aeval (physTable (Matrix.toBilin' G) p) pc = 0 := by
  have hdiff := shift_difference_eq G hG p hnull s.a s.hshift pc hrep hregz
  have hpoly_pion : ∀ i : Fin N, Polynomial.X - Polynomial.C (s.a (some i))⁻¹ ∣
      MvPolynomial.aeval (shiftTable G p s.a) pc := by
    intro i
    obtain ⟨A, hA⟩ := hpion i
    obtain ⟨A', hA'⟩ := tree_pion_zero G p hnull s i
    have h := congrArg (SourceShiftSoft.εr (s.a (some i))⁻¹) hdiff
    rw [map_sub, hA, hA', ← map_sub, ← mul_sub] at h
    have hd := dvd_of_epsr_eq _ _ 1 (A - A') (by rw [pow_one]; exact h.symm)
    rwa [pow_one] at hd
  have hpoly_sing : (Polynomial.X - Polynomial.C (s.a none)⁻¹) ^ 3 ∣
      MvPolynomial.aeval (shiftTable G p s.a) pc := by
    obtain ⟨A, hA⟩ := hsing
    obtain ⟨A', hA'⟩ := tree_singlet_zero G p s
    have h := congrArg (SourceShiftSoft.εr (s.a none)⁻¹) hdiff
    rw [map_sub, hA, hA', ← map_sub] at h
    have h' : PowerSeries.X ^ 3 * A - PowerSeries.X ^ 4 * A' =
        PowerSeries.X ^ 3 * (A - PowerSeries.X * A') := by ring
    rw [h'] at h
    exact dvd_of_epsr_eq _ _ 3 _ h.symm
  have hzero : MvPolynomial.aeval (shiftTable G p s.a) pc = 0 := by
    refine SoftUniqueness.eq_zero_of_pion_singlet hN (a := fun i : Fin N => (s.a (some i))⁻¹)
      ?_ ?_ hpoly_pion hpoly_sing ?_
    · intro i j hij
      exact Option.some_injective _ (s.hainj (inv_inj.mp hij))
    · intro k hk
      exact Option.some_ne_none k (s.hainj (inv_inj.mp hk))
    · exact (natDegree_aeval_le _ 2 (natDegree_shiftTable_le G p s.a) pc).trans (by omega)
  rw [← aeval_shiftTable_eval_zero G p s.a pc, hzero, Polynomial.eval_zero]

/-- **C4.3 composed with the frozen soft theorems.**  The pion zero at the label `⟨0, _⟩` is supplied by 227
(`hpion_expansions_of_other_labels`, under its genericity conditions `hne`, `hother`), the singlet triple zero by 235
(`hsing_of_witness`, under the node-I fields `Dp`, `hDp`, `hD0` and `SingletMixedGeneric`).  The only disk-side
dynamical input left is `hrest`: **node F at the labels `≠ ⟨0, _⟩`, OPEN**. -/
theorem shift_softcount_vanishing_of_nodes {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (G : Matrix ι ι K) (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    {N : ℕ} (hN : 6 ≤ N) (he : Even N) (p : Option (Fin N) → ι → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (s : DiskFirstDifference.ShiftWitness G p) (pc : MQ N) (hdeg : pc.totalDegree ≤ 4)
    (hrep : ContactRep.{0, 0} N pc)
    (hregz : DiskSource.RegularChannels (CayleyDegree.metric G)
      (DiskShiftFamily.kOf (ChiralShift.shifted p s.a)) (ChiralShift.shifted p s.a none) (N + 2))
    (hne : ChiralSoftRegular.metric G
        (ChiralSoftRegular.lift (DiskShiftFamily.kOf
          (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹) 1))
        (ChiralSoftRegular.lift
          (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹ none)) ≠ 0)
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
    (Dp : Polynomial K)
    (hDp : algebraMap (Polynomial K) (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0) (hmix : SingletCubicZero235.SingletMixedGeneric G p s.a) :
    MvPolynomial.aeval (physTable (Matrix.toBilin' G) p) pc = 0 :=
  shift_softcount_vanishing G hG hN p hnull s pc hdeg hrep hregz
    (ShiftPionLabelOne227.hpion_expansions_of_other_labels G p s.a (by omega) he hG hnull
      s.hshift (s.ha0 _) hne hother hrest)
    (SingletCubicZero235.hsing_of_witness G p s Dp (by omega) he hG hnull hDp hD0 hmix)

/-- **Pointwise consequence (conditional).**  Under the hypotheses of `shift_softcount_vanishing` and the undeformed
regularity `hreg0`, the actual disk source of `p` equals its local chiral source.  This is the clause of Theorem 1 at
ONE configuration, conditional on the contact representation `hrep` (C3 output) and the soft inputs `hpion`, `hsing`
(node F at labels `≠ ⟨0, _⟩` OPEN). -/
theorem shift_softcount_pointwise {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (G : Matrix ι ι K) (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    {N : ℕ} (hN : 6 ≤ N) (p : Option (Fin N) → ι → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (s : DiskFirstDifference.ShiftWitness G p) (pc : MQ N) (hdeg : pc.totalDegree ≤ 4)
    (hrep : ContactRep.{0, 0} N pc)
    (hregz : DiskSource.RegularChannels (CayleyDegree.metric G)
      (DiskShiftFamily.kOf (ChiralShift.shifted p s.a)) (ChiralShift.shifted p s.a none) (N + 2))
    (hpion : ∀ i : Fin N, ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        ChiralSoftRegular.inclusion (PowerSeries.X * A))
    (hsing : ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a none)⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 3 * A))
    (hreg0 : DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none)
      (N + 2)) :
    DiskShiftFamily.diskAt DiskActualPeriodFamily.family G p =
      ChiralAction.treeSum (Matrix.toBilin' G) (p none) ((DiskShiftFamily.hardWord N).map p) := by
  have hv := shift_softcount_vanishing G hG hN p hnull s pc hdeg hrep hregz hpion hsing
  have hk : ∀ i, 1 ≤ i → i ≤ N →
      Matrix.toBilin' G (DiskShiftFamily.kOf p i) (DiskShiftFamily.kOf p i) = 0 := by
    intro i h1 h2
    have hki : DiskShiftFamily.kOf p i = p (some ⟨i - 1, by omega⟩) := dite_eq_left ⟨h1, h2⟩
    rw [hki]
    exact hnull _
  have hcons : (∑ i ∈ Finset.Icc 1 N, DiskShiftFamily.kOf p i) + p none = 0 := by
    rw [← sum_legOf, legOf_kOf]
    have := s.hshift 0
    simpa using this
  have hr := hrep K (ι → K) (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) hG hk
    (hnull none) hcons hreg0
  rw [legOf_kOf, hv, sub_eq_zero, DiskShiftFamily.range_map_kOf] at hr
  rw [diskAt_eq_diskSource_actual]
  exact hr

end

end

end YMEYM.EndgameFrame262
