import YMEYM.ContactLines269
import YMEYM.ContactDegree267

/-!
# Component 269 (task BL): the C3 assembly — `OpenPolynomialContact` of 262 as a theorem

**Theorem 1 of the paper (`thm:generic-d`) is OPEN.  Nothing in this file proves it.**  The strongest statement
here, `theorem1_actual_of_fourDChart`, is a REDUCTION of Theorem 1 (029 form, actual period) to the single named
open statement 262 `OpenFourDChart` (C4, four-dimensional chart vanishing), which is NOT proved anywhere in this
project.

* BL3 `criterion_of_IH`: under the strict lower induction hypothesis (262 form, `.{0, 0}`), the 263 numerator
  `Nd h` is congruent to `Dd h * Q` modulo the 009 row ideal, for the 266 denominator polynomial `Dd h` (255
  `prod_criterion_mod_rowIdeal` over `ℚ` with the 266 channels, the 264 inputs and the line hypothesis BL2 of
  helper 2 at every conserved point of every admissible divisor off the explicit polynomial `gChan c`).
* BL4 `contactRep_of_IH`: the contact representation `ContactRep h Q` in both universe instances (263
  `delta_mul_den_eq`, 266 `den_eq_aeval_Dd`, 262 `aeval_physTable_eq_zero_of_row`, 263 `den_ne_zero`).
* BL5 `openPolynomialContact`: 262 `OpenPolynomialContact.{u, v}` with no hypothesis, through 267
  `contactRep_degree_four` with `D := Dd h` (`Dd_not_mem_rowIdeal`, `regular_of_Dd`); and the corollary
  `theorem1_actual_of_fourDChart` through 262 `theorem1_actual_of_open` — a reduction to `OpenFourDChart` only.
-/

set_option autoImplicit false

namespace YMEYM.ContactAssembly269

open MvPolynomial

noncomputable section

/-! ## BL3: the divisor criterion -/

section

attribute [local instance] LinearDivisorCriterion255.optionOrder

open LinearDivisorCriterion255 (OPair row)

/-- `hℓW` for the 266 channel family (264 `admissible_ne_on_conserved` through `chanToForm`). -/
theorem chan_ne_on_conserved {h : ℕ} (c : DenominatorDictionary266.Chan h)
    (hc : c ∈ DenominatorDictionary266.chanSet h) :
    ∃ d₀ : OPair h → ℚ, (∀ o, eval d₀ (row (K := ℚ) o) = 0) ∧
      aeval d₀ (DenominatorDictionary266.chanForm c : MvPolynomial (OPair h) ℚ) ≠ 0 := by
  have hadm : (chanToForm c).Admissible :=
    (admissible_chanToForm_iff c).mpr ((DenominatorDictionary266.mem_chanSet_iff c).mp hc)
  obtain ⟨d₀, hd₀, hne⟩ := ChannelForms264.admissible_ne_on_conserved (K := ℚ) (chanToForm c) hadm
  rw [poly_chanToForm] at hne
  exact ⟨d₀, hd₀, hne⟩

/-- `hprop` for the 266 channel family (264 `admissible_nonproportional` through `chanToForm`). -/
theorem chan_nonproportional {h : ℕ} (c : DenominatorDictionary266.Chan h)
    (hc : c ∈ DenominatorDictionary266.chanSet h) (c' : DenominatorDictionary266.Chan h)
    (hc' : c' ∈ DenominatorDictionary266.chanSet h) (hne : c ≠ c') (a : ℚ) :
    ∃ y : OPair h → ℚ, (∀ o, eval y (row (K := ℚ) o) = 0) ∧
      aeval y (DenominatorDictionary266.chanForm c : MvPolynomial (OPair h) ℚ) ≠
        a * aeval y (DenominatorDictionary266.chanForm c' : MvPolynomial (OPair h) ℚ) := by
  have hadm : (chanToForm c).Admissible :=
    (admissible_chanToForm_iff c).mpr ((DenominatorDictionary266.mem_chanSet_iff c).mp hc)
  have hadm' : (chanToForm c').Admissible :=
    (admissible_chanToForm_iff c').mpr ((DenominatorDictionary266.mem_chanSet_iff c').mp hc')
  obtain ⟨y, hy, hne'⟩ := ChannelForms264.admissible_nonproportional (K := ℚ) (chanToForm c)
    (chanToForm c') hadm hadm' (fun h0 => hne (chanToForm_injective h0)) a
  rw [poly_chanToForm, poly_chanToForm] at hne'
  exact ⟨y, hy, hne'⟩

end

section

attribute [local instance] ConstrainedGramActual.optionLinearOrder

/-- **BL3 (the criterion).**  Under the strict lower induction hypothesis in the literal 262 form (universe
instance `.{0, 0}`, used only in the cyclic hard class of BL2), the 263 numerator is congruent modulo the 009 row
ideal to the 266 denominator polynomial times some rational Mandelstam polynomial `Q`.  (255
`prod_criterion_mod_rowIdeal` at `K = ℚ`, `s = chanSet h`, `ℓ = chanForm`, `g = gChan`, `mult = chanMult h`,
`N = Nd h`; 266 `Dd_eq_prod_pow`; the 255 and 009 row ideals are `rfl`-equal, O1Bridge.) -/
theorem criterion_of_IH {h : ℕ} (h6 : 6 ≤ h) (he : Even h)
    (IH : ∀ h', 4 ≤ h' → h' < h → Even h' → EndgameFrame262.Theorem1At.{0, 0} (h' + 2)) :
    ∃ Q : EndgameFrame262.MQ h, UniformNumerator263.Nd h - DenominatorDictionary266.Dd h * Q ∈
      ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h)) := by
  obtain ⟨Q, hQ⟩ := LinearDivisorCriterion255.prod_criterion_mod_rowIdeal (K := ℚ) (h := h) (by omega)
    (DenominatorDictionary266.chanSet h) DenominatorDictionary266.chanForm gChan
    (DenominatorDictionary266.chanMult h) (UniformNumerator263.Nd h)
    (fun c _ => (DenominatorDictionary266.lin_chanForm c).1)
    (fun c _ => (DenominatorDictionary266.lin_chanForm c).2)
    chan_ne_on_conserved chan_nonproportional (fun c hc => exists_generic_point c hc)
    (line_hyp h6 he IH)
  refine ⟨Q, ?_⟩
  rw [DenominatorDictionary266.Dd_eq_prod_pow]
  exact hQ

/-! ## BL4: the contact representation -/

/-- A representative of `Nd h` modulo `Dd h` and the row ideal is a contact representative, in every universe
instance (per configuration: 263 `delta_mul_den_eq`, 266 `den_eq_aeval_Dd`, 262 `aeval_physTable_eq_zero_of_row`,
263 `den_ne_zero`, cancellation).  `delta` of 263 is literally the left side of 262 `ContactRep`. -/
theorem contactRep_of_mem.{u, v} (h : ℕ) (hh : 1 ≤ h) (Q : EndgameFrame262.MQ h)
    (hQ : UniformNumerator263.Nd h - DenominatorDictionary266.Dd h * Q ∈
      ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h))) :
    EndgameFrame262.ContactRep.{u, v} h Q := by
  intro K _ _ V _ _ B k P hsymm hnull hP hcons hreg
  have h1 := UniformNumerator263.delta_mul_den_eq h hh B k P hsymm hnull hP hreg
  have h2 : UniformNumerator263.den B k P h =
      aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (DenominatorDictionary266.Dd h) :=
    DenominatorDictionary266.den_eq_aeval_Dd B k P h hsymm hnull hP hcons
  have h3 := UniformNumerator263.den_ne_zero h B k P hreg
  have h4 := EndgameFrame262.aeval_physTable_eq_zero_of_row h
    (UniformNumerator263.Nd h - DenominatorDictionary266.Dd h * Q)
    (by rw [Ideal.Quotient.eq_zero_iff_mem]; exact hQ) B (EndgameFrame262.legOf k P h) hsymm
    (EndgameFrame262.legOf_null B k P h hnull hP) (EndgameFrame262.legOf_sum k P h hcons)
  rw [map_sub, map_mul, sub_eq_zero] at h4
  show UniformNumerator263.delta B k P h =
    aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) Q
  apply mul_right_cancel₀ h3
  rw [h1, h4, h2, mul_comm]

/-- **BL4 (the contact representation).**  The hypothesis is literally the premise of 262
`OpenPolynomialContact`; only its `.{0, 0}` half is used. -/
theorem contactRep_of_IH.{u, v} (h : ℕ) (h6 : 6 ≤ h) (he : Even h)
    (IH : ∀ h', 4 ≤ h' → h' < h → Even h' →
      EndgameFrame262.Theorem1At.{0, 0} (h' + 2) ∧ EndgameFrame262.Theorem1At.{u, v} (h' + 2)) :
    ∃ Q : EndgameFrame262.MQ h,
      EndgameFrame262.ContactRep.{0, 0} h Q ∧ EndgameFrame262.ContactRep.{u, v} h Q := by
  obtain ⟨Q, hQ⟩ := criterion_of_IH h6 he (fun h' h4 hlt hev => (IH h' h4 hlt hev).1)
  exact ⟨Q, contactRep_of_mem.{0, 0} h (by omega) Q hQ, contactRep_of_mem.{u, v} h (by omega) Q hQ⟩

/-! ## BL5: the inputs of 267 and `OpenPolynomialContact` -/

/-- An admissible channel form is not in the 009 row ideal (264 `admissible_chan_nonzero`). -/
theorem chanForm_not_mem_rowIdeal {h : ℕ} (c : DenominatorDictionary266.Chan h)
    (hc : c ∈ DenominatorDictionary266.chanSet h) :
    DenominatorDictionary266.chanForm c ∉ ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h)) := by
  have hadm := (DenominatorDictionary266.mem_chanSet_iff c).mp hc
  cases c with
  | hard T => exact ChannelForms264.admissible_chan_nonzero (.hard T) hadm
  | mixed J => exact ChannelForms264.admissible_chan_nonzero (.mixed J) hadm

/-- **`hD` of 267** for `D := Dd h`: the 266 denominator polynomial is not in the (prime) 009 row ideal (266
`Dd_eq_prod_pow`, O1Bridge `rowIdeal_isPrime_009`, `chanForm_not_mem_rowIdeal`). -/
theorem Dd_not_mem_rowIdeal (h : ℕ) (hh : 2 ≤ h) :
    DenominatorDictionary266.Dd h ∉ ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h)) := by
  have hprime : (ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h))).IsPrime :=
    RootWave5Contact20261001.rowIdeal_isPrime_009 ℚ h hh
  rw [DenominatorDictionary266.Dd_eq_prod_pow]
  intro hmem
  obtain ⟨c, hc, hcm⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hprime)).mp hmem
  exact chanForm_not_mem_rowIdeal c hc (hprime.mem_of_pow_mem _ hcm)

/-- **`hreg` of 267** for `D := Dd h`: at a symmetric, null, conserved rational configuration, `Dd h ≠ 0` on the
physical table forces `RegularChannels` (266 `regularChannels_iff_den_ne_zero`, `den_eq_aeval_Dd`). -/
theorem regular_of_Dd (h : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V) (k : ℕ → V) (P : V),
      (∀ v w, B v w = B w v) → (∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0) → B P P = 0 →
      (∑ i ∈ Finset.Icc 1 h, k i) + P = 0 →
      MvPolynomial.aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h))
          (DenominatorDictionary266.Dd h) ≠ 0 →
      DiskSource.RegularChannels B k P (h + 2) := by
  intro V _ _ B k P hsymm hnull hP hcons hD
  rw [DenominatorDictionary266.regularChannels_iff_den_ne_zero B k P h hsymm hnull hP hcons,
    DenominatorDictionary266.den_eq_aeval_Dd B k P h hsymm hnull hP hcons, aeval_eq_eval_any]
  rw [aeval_eq_eval_any] at hD
  exact hD

/-- **BL5: the 262 Lean statement `OpenPolynomialContact` (C3) holds** (no hypothesis; relative to the frozen
inputs 210–267 as kernel-checked, not a paper statement): at every even
level `h ≥ 6`, given the strict lower-level clauses of Theorem 1, the difference disk source minus local chiral
source has a rational Mandelstam contact representative of total degree at most four, in both universe instances
(BL4 and 267 `contactRep_degree_four` with `D := Dd h`).  This does NOT prove Theorem 1: Theorem 1 is reduced by
262 to this statement AND the open statement `OpenFourDChart` (C4), which remains OPEN. -/
theorem openPolynomialContact.{u, v} : EndgameFrame262.OpenPolynomialContact.{u, v} := by
  intro h h6 he IH
  obtain ⟨Q, hQ0, hQ⟩ := contactRep_of_IH.{u, v} h h6 he IH
  exact ContactDegree267.contactRep_degree_four.{u, v} h (by omega) Q (DenominatorDictionary266.Dd h)
    (Dd_not_mem_rowIdeal h (by omega)) (regular_of_Dd h) hQ0 hQ

/-- **REDUCTION of Theorem 1 (029 form, actual period) to the single open statement `OpenFourDChart` (C4).**
THIS IS NOT A PROOF OF THEOREM 1: the premise `h4 : OpenFourDChart` (four-dimensional chart vanishing) is OPEN
and is not proved anywhere in this project.  (262 `theorem1_actual_of_open` with `openPolynomialContact`.) -/
theorem theorem1_actual_of_fourDChart.{u, v} (h4 : EndgameFrame262.OpenFourDChart)
    {K : Type u} [Field K] [CharZero K] {V : Type v} [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) :
    DiskSource.Theorem1StatementOf B (fun n s => DiskActualPeriodSpecialization.actualPeriod K n s) :=
  EndgameFrame262.theorem1_actual_of_open openPolynomialContact.{u, v} h4 B

end

end

end YMEYM.ContactAssembly269
