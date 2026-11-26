import YMEYM.ContactBridges269

/-!
# Component 269 (task BL), helper 2: the line hypothesis at every point of every admissible divisor

**Theorem 1 of the paper (`thm:generic-d`) is OPEN.  Nothing in this file proves it.**

BL2 of the task packet, at `K = ℚ`, `n = h + 2`, `h` even, `6 ≤ h`.  For every admissible channel `c ∈ chanSet h`
(266) with the explicit exceptional polynomial `gChan c` (264 products), every conserved table `x` on the divisor
`chanForm c = 0` with `gChan c (x) ≠ 0` and every conserved direction `d` with `chanForm c (d) ≠ 0`:

  `X ^ chanMult h c ∣ aeval (pathTable (gOf x) (gOf d)) (Nd h)`.

The four classes (`chanSet_classes`):

* (a) hard `T`, `|T|` odd, `3 ≤ |T|`, `|T| + 3 ≤ h`, label set a cyclic interval (`IsCycInterval h T`):
  265 `source_sub_tree_regular_cyclic` — the ONLY place where the strict lower induction hypothesis is used;
* (b) hard `T`, same sizes, not a cyclic interval: 265 `source_sub_tree_regular_noncyclic`;
* (c) hard `T`, `|T| + 1 = h` (soft boundary): 265 `source_sub_tree_regular_soft_boundary`;
* (d) mixed `J` admissible: 220 `actual_source_half_parent_regular_of_generic` + 265 `treeAlong_specializes`.

The genericity predicates of the realized endpoint come from 264 `endpoint_generic_of_*` (explicit polynomial
factors of `gChan c`); every other admissible channel form is a factor of `gChan c` as well
(`others_ne_zero_of_gChan`).  No sample path, no "generic path" hypothesis.
-/

set_option autoImplicit false

namespace YMEYM.ContactAssembly269

open MvPolynomial
open ChiralSoftRegular AffineFixedGramCut210 FixedMetricSeriesGram208

noncomputable section

/-! ## A. The 266 channels as 264 letters -/

/-- The obvious bijection from the 266 channel type to the 264 letter type (same constructors). -/
def chanToForm {h : ℕ} : DenominatorDictionary266.Chan h → ChannelForms264.Form h
  | .hard T => .hard T
  | .mixed J => .mixed J

/-- The 264 polynomial of the letter of a channel is the 266 channel form (definitional). -/
theorem poly_chanToForm {h : ℕ} (c : DenominatorDictionary266.Chan h) :
    (chanToForm c).poly (K := ℚ) = DenominatorDictionary266.chanForm c := by
  cases c <;> rfl

/-- Admissibility is the same predicate on both sides (definitional). -/
theorem admissible_chanToForm_iff {h : ℕ} (c : DenominatorDictionary266.Chan h) :
    (chanToForm c).Admissible ↔ c.Admissible := by
  cases c <;> exact Iff.rfl

theorem chanToForm_injective {h : ℕ} : Function.Injective (chanToForm (h := h)) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [chanToForm]

/-! ## B. Label sets and the set-level cyclic intervals -/

/-- **The set-level cyclic interval predicate** (packet BL2 (a)): the label set of `T` is the label set of a proper
cyclic segment `cseg (stdWord (h + 2)) c₀`, `c₀ ∈ civs h`. -/
def IsCycInterval (h : ℕ) (T : Finset (Fin h)) : Prop :=
  ∃ c₀ ∈ SourceDenominator.civs h,
    (SourceDenominator.cseg (DiskSource.stdWord (h + 2)) c₀).toFinset = ChannelForms264.labSet T

theorem card_labSet {h : ℕ} (T : Finset (Fin h)) : (ChannelForms264.labSet T).card = T.card :=
  Finset.card_image_of_injOn (ChannelForms264.succ_injOn T)

theorem mem_labSet {h : ℕ} {T : Finset (Fin h)} {i : ℕ} :
    i ∈ ChannelForms264.labSet T ↔ ∃ j ∈ T, (j : ℕ) + 1 = i := by
  simp only [ChannelForms264.labSet, Finset.mem_image]

theorem labSet_bounds {h : ℕ} {T : Finset (Fin h)} {i : ℕ} (hi : i ∈ ChannelForms264.labSet T) :
    1 ≤ i ∧ i ≤ h := by
  obtain ⟨j, -, rfl⟩ := mem_labSet.mp hi
  have := j.isLt
  omega

/-- The duplicate-free label list `(labSet T).toList` and its facts. -/
theorem labList_facts {h : ℕ} (T : Finset (Fin h)) :
    (ChannelForms264.labSet T).toList.Nodup ∧
      (ChannelForms264.labSet T).toList.toFinset = ChannelForms264.labSet T ∧
      (ChannelForms264.labSet T).toList.length = T.card ∧
      ∀ i ∈ (ChannelForms264.labSet T).toList, 1 ≤ i ∧ i ≤ h + 2 - 2 := by
  refine ⟨Finset.nodup_toList _, Finset.toList_toFinset _, ?_, fun i hi => ?_⟩
  · rw [Finset.length_toList, card_labSet]
  · exact labSet_bounds (Finset.mem_toList.mp hi)

/-- **`¬ CyclicBlock` from the set level** (packet BL2 (b)): a duplicate-free list with the label set of a hard set
`T` of size `3 ≤ |T| ≤ h − 3`, odd, which is not a cyclic interval, is not a 232 cyclic block (whatever `c`). -/
theorem not_cyclicBlock_of_not_isCycInterval {h : ℕ} (T : Finset (Fin h)) (hodd : T.card % 2 = 1)
    (h3 : 3 ≤ T.card) (hT : T.card + 3 ≤ h) (hnc : ¬ IsCycInterval h T) (L : List ℕ) (hLnd : L.Nodup)
    (hL : L.toFinset = ChannelForms264.labSet T) :
    ¬ HardRowIdentities232.CyclicBlock (h + 2) L := by
  rintro ⟨c, hperm⟩
  apply hnc
  have hlenL : L.length = T.card := by
    rw [← List.toFinset_card_of_nodup hLnd, hL, card_labSet]
  have hw : (DiskSource.stdWord (h + 2)).length = h := HardCutRowReduction234.length_stdWord (h + 2)
  have hlen := hperm.length_eq
  have hc2 : c.2 = T.card := by
    simp only [SourceDenominator.cseg, List.length_take, List.length_rotate, hw] at hlen
    omega
  refine ⟨(c.1 % h, c.2), ?_, ?_⟩
  · rw [SourceDenominator.mem_civs]
    exact ⟨Nat.mod_lt _ (by omega), by omega, by omega, by omega⟩
  · have hrot := List.rotate_mod (DiskSource.stdWord (h + 2)) c.1
    rw [hw] at hrot
    have hseg : SourceDenominator.cseg (DiskSource.stdWord (h + 2)) (c.1 % h, c.2) =
        SourceDenominator.cseg (DiskSource.stdWord (h + 2)) c := by
      simp only [SourceDenominator.cseg]
      rw [hrot]
    rw [hseg, List.toFinset_eq_of_perm _ _ hperm, hL]

/-! ## C. The explicit exceptional polynomial and the class split -/

section

attribute [local instance] LinearDivisorCriterion255.optionOrder

open LinearDivisorCriterion255 (OPair gOf row pathTable hardForm mixedForm)

/-- **The exceptional polynomial `g c`** (explicit; 264 products of channel forms): soft boundary hard channels use
264 `gSoftBoundary`, the other hard channels 264 `gHardCut`, mixed channels 264 `gMixedCut`.  Every other admissible
channel form is one of its factors (`others_ne_zero_of_gChan`). -/
def gChan {h : ℕ} : DenominatorDictionary266.Chan h → MvPolynomial (OPair h) ℚ
  | .hard T => if T.card + 1 = h then ChannelForms264.gSoftBoundary T else ChannelForms264.gHardCut T
  | .mixed J => ChannelForms264.gMixedCut J

theorem gChan_soft {h : ℕ} {T : Finset (Fin h)} (hs : T.card + 1 = h) :
    gChan (.hard T) = ChannelForms264.gSoftBoundary (K := ℚ) T := by
  simp only [gChan, hs, ite_true]

theorem gChan_hard {h : ℕ} {T : Finset (Fin h)} (hs : ¬ T.card + 1 = h) :
    gChan (.hard T) = ChannelForms264.gHardCut (K := ℚ) T := by
  simp only [gChan, hs, ite_false]

theorem gChan_mixed {h : ℕ} (J : Finset (Fin h)) :
    gChan (.mixed J) = ChannelForms264.gMixedCut (K := ℚ) J := rfl

/-- **Exhaustion** (packet BL2: the classes (a)–(d) exhaust `chanSet h`, through 266 `mem_chanSet_iff`). -/
theorem chanSet_classes {h : ℕ} (he : Even h) (c : DenominatorDictionary266.Chan h)
    (hc : c ∈ DenominatorDictionary266.chanSet h) :
    (∃ T, c = .hard T ∧ T.card % 2 = 1 ∧ 3 ≤ T.card ∧ T.card + 3 ≤ h ∧ IsCycInterval h T) ∨
    (∃ T, c = .hard T ∧ T.card % 2 = 1 ∧ 3 ≤ T.card ∧ T.card + 3 ≤ h ∧ ¬ IsCycInterval h T) ∨
    (∃ T, c = .hard T ∧ T.card % 2 = 1 ∧ 3 ≤ T.card ∧ T.card + 1 = h) ∨
    (∃ J, c = .mixed J ∧ J.card % 2 = 0 ∧ 2 ≤ J.card ∧ J.card + 2 ≤ h ∧ ∀ i ∈ J, (i : ℕ) ≠ 0) := by
  have hadm := (DenominatorDictionary266.mem_chanSet_iff c).mp hc
  cases c with
  | hard T =>
    obtain ⟨hodd, h3, h1⟩ := hadm
    by_cases hs : T.card + 1 = h
    · exact Or.inr (Or.inr (Or.inl ⟨T, rfl, hodd, h3, hs⟩))
    · have hT : T.card + 3 ≤ h := by
        obtain ⟨r, hr⟩ := he
        omega
      by_cases hcy : IsCycInterval h T
      · exact Or.inl ⟨T, rfl, hodd, h3, hT, hcy⟩
      · exact Or.inr (Or.inl ⟨T, rfl, hodd, h3, hT, hcy⟩)
  | mixed J => exact Or.inr (Or.inr (Or.inr ⟨J, rfl, hadm⟩))

/-! ## D. `hoth`: every other admissible channel form is a factor of `gChan c` -/

theorem mixed_compl_nonempty {h : ℕ} {J : Finset (Fin h)} (hJ : J.card + 2 ≤ h) : Jᶜ.Nonempty := by
  apply Finset.card_pos.mp
  rw [Finset.card_compl, Fintype.card_fin]
  omega

/-- **`hoth` of 266 `Dd_along_path` from `gChan c (x) ≠ 0`** (the non-vanishing bookkeeping of the packet). -/
theorem others_ne_zero_of_gChan {h : ℕ} (x : OPair h → ℚ) (c : DenominatorDictionary266.Chan h)
    (hc : c ∈ DenominatorDictionary266.chanSet h) (hg : eval x (gChan c) ≠ 0) :
    ∀ c' ∈ DenominatorDictionary266.chanSet h, c' ≠ c →
      eval x (DenominatorDictionary266.chanForm c') ≠ 0 := by
  intro c' hc' hne
  have hadm' := (DenominatorDictionary266.mem_chanSet_iff c').mp hc'
  cases c with
  | hard T =>
    by_cases hs : T.card + 1 = h
    · rw [gChan_soft hs] at hg
      cases c' with
      | hard T' =>
        obtain ⟨-, h3, h1⟩ := hadm'
        have hTT : T' ≠ T := fun he => hne (by rw [he])
        exact ChannelForms264.hard_factor_ne_zero x _ _ hg
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTT, by omega, h1⟩)
      | mixed J' =>
        obtain ⟨-, h2, h1, -⟩ := hadm'
        exact ChannelForms264.mixed_factor_ne_zero x _ _ hg
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩)
    · rw [gChan_hard hs] at hg
      cases c' with
      | hard T' =>
        obtain ⟨-, h3, h1⟩ := hadm'
        have hTT : T' ≠ T := fun he => hne (by rw [he])
        exact ChannelForms264.hard_factor_ne_zero x _ _ hg
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTT, by omega, h1⟩)
      | mixed J' =>
        obtain ⟨-, h2, h1, -⟩ := hadm'
        exact ChannelForms264.mixed_factor_ne_zero x _ _ hg
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega),
            mixed_compl_nonempty h1⟩)
  | mixed J =>
    rw [gChan_mixed] at hg
    have hadm := (DenominatorDictionary266.mem_chanSet_iff _).mp hc
    obtain ⟨-, hJ2, hJ1, hJ0⟩ := hadm
    cases c' with
    | hard T' =>
      obtain ⟨-, h3, h1⟩ := hadm'
      exact ChannelForms264.hard_factor_ne_zero x _ _ hg
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h1⟩)
    | mixed J' =>
      obtain ⟨-, h2, h1, h0'⟩ := hadm'
      have hJJ : J' ≠ J := fun he => hne (by rw [he])
      have hpos : 0 < h := by omega
      have hJc : J' ≠ Jᶜ := by
        intro he
        have hz : (⟨0, hpos⟩ : Fin h) ∉ J := fun hz => hJ0 _ hz rfl
        have hz' : (⟨0, hpos⟩ : Fin h) ∈ J' := by
          rw [he, Finset.mem_compl]
          exact hz
        exact h0' _ hz' rfl
      exact ChannelForms264.mixed_factor_ne_zero x _ _ hg
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega),
          mixed_compl_nonempty h1, hJJ, hJc⟩)

/-! ## E. BL2: regularity of `sourceAlong − treeAlong` along the realized path, class by class -/

variable {h : ℕ}

/-- **BL2 (a): hard cyclic interval.**  Uses the strict lower induction hypothesis (262 form, universe instance
`.{0, 0}`), through 265 `source_sub_tree_regular_cyclic`. -/
theorem diff_regular_cyclic (he : Even h) (x d : OPair h → ℚ)
    (hx : ∀ o, eval x (row (K := ℚ) o) = 0) (hd : ∀ o, eval d (row (K := ℚ) o) = 0)
    (T : Finset (Fin h)) (hcyc : IsCycInterval h T)
    (hxT : eval x (hardForm (K := ℚ) T) = 0) (hdT : eval d (hardForm (K := ℚ) T) ≠ 0)
    (hg : eval x (ChannelForms264.gHardCut (K := ℚ) T) ≠ 0)
    (IH : ∀ h', 4 ≤ h' → h' < h → Even h' → EndgameFrame262.Theorem1At.{0, 0} (h' + 2)) :
    ∃ A : PowerSeries ℚ,
      ActualSourceCutSpecialization203.sourceAlong (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
          (parent (gOf x) (gOf d)) (h + 2) -
        LowerCyclicIH265.treeAlong (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
          (parent (gOf x) (gOf d)) (h + 2) = inclusion A := by
  obtain ⟨c₀, hc₀, hset⟩ := hcyc
  obtain ⟨hgen1, hgen2⟩ := ChannelForms264.endpoint_generic_of_gHardCut x d hx hd T hg
  obtain ⟨hc0, hodd, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc₀
  obtain ⟨-, hnd, -, -⟩ := HardCutRowReduction234.cseg_facts (h + 2) c₀ (by omega) (by omega)
  have hcut := hardCut_shape x d _ hnd T hset hxT
  have hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' (fixedMetric (K := ℚ)))
      (fun i => atZero (ChannelForms264.qOf x d i)) (h + 2)
      (SourceDenominator.cseg (DiskSource.stdWord (h + 2)) c₀).toFinset := by
    rw [hset]
    exact hgen1
  exact LowerCyclicIH265.source_sub_tree_regular_cyclic (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
    (parent (gOf x) (gOf d)) (h + 2) c₀ (he.add even_two) hc₀ realized_hsymm (realized_hKnull x d)
    (realized_hP x d hx hd) hhard hgen2 (realized_hcons x d)
    (PowerSeries.C (eval d (hardForm (K := ℚ) T))) (by rw [PowerSeries.constantCoeff_C]; exact hdT) hcut
    IH

/-- **BL2 (b): hard, not a cyclic interval** (265 `source_sub_tree_regular_noncyclic`; no induction
hypothesis). -/
theorem diff_regular_noncyclic (h6 : 6 ≤ h) (he : Even h) (x d : OPair h → ℚ)
    (hx : ∀ o, eval x (row (K := ℚ) o) = 0) (hd : ∀ o, eval d (row (K := ℚ) o) = 0)
    (T : Finset (Fin h)) (hodd : T.card % 2 = 1) (h3 : 3 ≤ T.card) (hTs : T.card + 3 ≤ h)
    (hncyc : ¬ IsCycInterval h T)
    (hxT : eval x (hardForm (K := ℚ) T) = 0) (hdT : eval d (hardForm (K := ℚ) T) ≠ 0)
    (hg : eval x (ChannelForms264.gHardCut (K := ℚ) T) ≠ 0) :
    ∃ A : PowerSeries ℚ,
      ActualSourceCutSpecialization203.sourceAlong (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
          (parent (gOf x) (gOf d)) (h + 2) -
        LowerCyclicIH265.treeAlong (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
          (parent (gOf x) (gOf d)) (h + 2) = inclusion A := by
  obtain ⟨hgen1, hgen2⟩ := ChannelForms264.endpoint_generic_of_gHardCut x d hx hd T hg
  obtain ⟨hLnd, hLT, hLlen, hLb⟩ := labList_facts T
  have hcut := hardCut_shape x d _ hLnd T hLT hxT
  have hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' (fixedMetric (K := ℚ)))
      (fun i => atZero (ChannelForms264.qOf x d i)) (h + 2)
      (ChannelForms264.labSet T).toList.toFinset := by
    rw [hLT]
    exact hgen1
  exact LowerCyclicIH265.source_sub_tree_regular_noncyclic (fixedMetric (K := ℚ))
    (ChannelForms264.qOf x d) (parent (gOf x) (gOf d)) (h + 2) _ (he.add even_two) (by omega) hLnd hLb
    (by rw [hLlen]; exact h3) (by rw [hLlen]; exact hodd) realized_hsymm (realized_hKnull x d) hhard hgen2
    (PowerSeries.C (eval d (hardForm (K := ℚ) T))) (by rw [PowerSeries.constantCoeff_C]; exact hdT) hcut
    (not_cyclicBlock_of_not_isCycInterval T hodd h3 hTs hncyc _ hLnd hLT)

/-- **BL2 (c): soft boundary `|T| = h − 1`** (265 `source_sub_tree_regular_soft_boundary`; no induction
hypothesis). -/
theorem diff_regular_soft (h6 : 6 ≤ h) (he : Even h) (x d : OPair h → ℚ)
    (hx : ∀ o, eval x (row (K := ℚ) o) = 0) (hd : ∀ o, eval d (row (K := ℚ) o) = 0)
    (T : Finset (Fin h)) (hTs : T.card + 1 = h)
    (hxT : eval x (hardForm (K := ℚ) T) = 0) (hdT : eval d (hardForm (K := ℚ) T) ≠ 0)
    (hg : eval x (ChannelForms264.gSoftBoundary (K := ℚ) T) ≠ 0) :
    ∃ A : PowerSeries ℚ,
      ActualSourceCutSpecialization203.sourceAlong (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
          (parent (gOf x) (gOf d)) (h + 2) -
        LowerCyclicIH265.treeAlong (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
          (parent (gOf x) (gOf d)) (h + 2) = inclusion A := by
  obtain ⟨hgen1, hgen2⟩ := ChannelForms264.endpoint_generic_of_gSoftBoundary x d hx hd T hg
  obtain ⟨hLnd, hLT, hLlen, hLb⟩ := labList_facts T
  have hcut := hardCut_shape x d _ hLnd T hLT hxT
  have hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' (fixedMetric (K := ℚ)))
      (fun i => atZero (ChannelForms264.qOf x d i)) (h + 2)
      (ChannelForms264.labSet T).toList.toFinset := by
    rw [hLT]
    exact hgen1
  exact LowerCyclicIH265.source_sub_tree_regular_soft_boundary (fixedMetric (K := ℚ))
    (ChannelForms264.qOf x d) (parent (gOf x) (gOf d)) (h + 2) (he.add even_two) (by omega) _ hLnd hLb
    (by rw [hLlen]; omega) (realized_hKnull x d) (realized_hP x d hx hd)
    (realized_hConserve x d (by omega)) hhard hgen2
    (PowerSeries.C (eval d (hardForm (K := ℚ) T))) (by rw [PowerSeries.constantCoeff_C]; exact hdT) hcut

/-- **BL2 (d): mixed (half-parent) channel** (220 `actual_source_half_parent_regular_of_generic` for the source,
265 `treeAlong_specializes` for the tree; the cyclic-interval masses `hcyc` follow from 220 `HardGeneric` through
223 `HardGenericExcept … ∅` and 265 `cycMass_of_hardGenericExcept_empty`; no induction hypothesis). -/
theorem diff_regular_mixed (h6 : 6 ≤ h) (he : Even h) (x d : OPair h → ℚ)
    (hx : ∀ o, eval x (row (K := ℚ) o) = 0) (hd : ∀ o, eval d (row (K := ℚ) o) = 0)
    (J : Finset (Fin h)) (hJe : J.card % 2 = 0) (hJ2 : 2 ≤ J.card) (hJ0 : ∀ i ∈ J, (i : ℕ) ≠ 0)
    (hxJ : eval x (mixedForm (K := ℚ) J) = 0) (hdJ : eval d (mixedForm (K := ℚ) J) ≠ 0)
    (hg : eval x (ChannelForms264.gMixedCut (K := ℚ) J) ≠ 0) :
    ∃ A : PowerSeries ℚ,
      ActualSourceCutSpecialization203.sourceAlong (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
          (parent (gOf x) (gOf d)) (h + 2) -
        LowerCyclicIH265.treeAlong (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
          (parent (gOf x) (gOf d)) (h + 2) = inclusion A := by
  obtain ⟨hHG, hMG⟩ := ChannelForms264.endpoint_generic_of_gMixedCut x d hx hd J hg
  obtain ⟨hInd, hIJ, hIlen, -⟩ := labList_facts J
  have hsub : (ChannelForms264.labSet J).toList.Subperm (DiskKernelRows.hardLabels (h + 2)) := by
    refine hInd.subperm fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := mem_labSet.mp (Finset.mem_toList.mp hi)
    rw [DenominatorDictionary266.mem_hardLabels]
    have := hJ0 j hj
    have := j.isLt
    omega
  have hmixed : PositionalDenominatorDictionary220.MixedGeneric (Matrix.toBilin' (fixedMetric (K := ℚ)))
      (fun i => atZero (ChannelForms264.qOf x d i)) (atZero (parent (gOf x) (gOf d))) (h + 2)
      (ChannelForms264.labSet J).toList.toFinset := by
    rw [hIJ]
    exact hMG
  obtain ⟨A₁, hA₁⟩ := PositionalDenominatorDictionary220.actual_source_half_parent_regular_of_generic
    (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d) (parent (gOf x) (gOf d)) (h + 2) (he.add even_two)
    (by omega) _ (by rw [hIlen]; exact hJ2) hsub (by rw [hIlen]; omega) realized_hsymm
    (realized_hKnull x d) (realized_hP x d hx hd) (realized_hConserve x d (by omega)) hHG hmixed
    (PowerSeries.C (eval d (mixedForm (K := ℚ) J))) (by rw [PowerSeries.constantCoeff_C]; exact hdJ)
    (mixedCut_shape x d hx hd _ hInd J hIJ hxJ)
  have hexc : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' (fixedMetric (K := ℚ)))
      (fun i => atZero (ChannelForms264.qOf x d i)) (h + 2) ∅ :=
    fun T' hs h2 hlt _ => hHG T' hs h2 hlt
  obtain ⟨A₂, hA₂, -⟩ := LowerCyclicIH265.treeAlong_specializes (fixedMetric (K := ℚ))
    (ChannelForms264.qOf x d) (parent (gOf x) (gOf d)) (h + 2)
    (LowerCyclicIH265.cycMass_of_hardGenericExcept_empty (fixedMetric (K := ℚ))
      (ChannelForms264.qOf x d) (parent (gOf x) (gOf d)) (h + 2) hexc)
  exact ⟨A₁ - A₂, by rw [hA₁, ← hA₂, map_sub]⟩

/-! ## F. BL2: the line hypothesis -/

/-- **BL2 (packet form, every conserved direction).**  For every admissible channel `c`, every conserved table `x`
on its divisor with `gChan c (x) ≠ 0` and every conserved direction `d` transverse to it, `X ^ chanMult h c` divides
the 255 path value of the 263 numerator.  The strict lower induction hypothesis (262 form, `.{0, 0}`) is used only
in class (a). -/
theorem line_dvd (h6 : 6 ≤ h) (he : Even h)
    (IH : ∀ h', 4 ≤ h' → h' < h → Even h' → EndgameFrame262.Theorem1At.{0, 0} (h' + 2))
    (c : DenominatorDictionary266.Chan h) (hc : c ∈ DenominatorDictionary266.chanSet h)
    (x d : OPair h → ℚ) (hx : ∀ o, eval x (row (K := ℚ) o) = 0)
    (hxc : eval x (DenominatorDictionary266.chanForm c) = 0) (hg : eval x (gChan c) ≠ 0)
    (hd : ∀ o, eval d (row (K := ℚ) o) = 0) (hdc : eval d (DenominatorDictionary266.chanForm c) ≠ 0) :
    PowerSeries.X ^ DenominatorDictionary266.chanMult h c ∣
      aeval (pathTable (gOf x) (gOf d)) (UniformNumerator263.Nd h) := by
  obtain ⟨A, hA⟩ : ∃ A : PowerSeries ℚ,
      ActualSourceCutSpecialization203.sourceAlong (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
          (parent (gOf x) (gOf d)) (h + 2) -
        LowerCyclicIH265.treeAlong (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
          (parent (gOf x) (gOf d)) (h + 2) = inclusion A := by
    have hadm := (DenominatorDictionary266.mem_chanSet_iff c).mp hc
    cases c with
    | hard T =>
      obtain ⟨hodd, h3, h1⟩ := hadm
      by_cases hs : T.card + 1 = h
      · rw [gChan_soft hs] at hg
        exact diff_regular_soft h6 he x d hx hd T hs hxc hdc hg
      · rw [gChan_hard hs] at hg
        have hTs : T.card + 3 ≤ h := by
          obtain ⟨r, hr⟩ := he
          omega
        by_cases hcy : IsCycInterval h T
        · exact diff_regular_cyclic he x d hx hd T hcy hxc hdc hg IH
        · exact diff_regular_noncyclic h6 he x d hx hd T hodd h3 hTs hcy hxc hdc hg
    | mixed J =>
      obtain ⟨hJe, hJ2, -, hJ0⟩ := hadm
      rw [gChan_mixed] at hg
      exact diff_regular_mixed h6 he x d hx hd J hJe hJ2 hJ0 hxc hdc hg
  exact pow_dvd_of_diff (by omega) x d hx hd c hc hxc hdc (others_ne_zero_of_gChan x c hc hg) A hA

/-- **BL2 in the literal `hyp`-field form of 255 `prod_criterion_mod_rowIdeal`** (`K = ℚ`, `s = chanSet h`,
`ℓ = chanForm`, `g = gChan`, `mult = chanMult h`, `N = Nd h`); the direction `d` is any conserved table with
`ℓ(d) ≠ 0` (264 `admissible_ne_on_conserved`). -/
theorem line_hyp (h6 : 6 ≤ h) (he : Even h)
    (IH : ∀ h', 4 ≤ h' → h' < h → Even h' → EndgameFrame262.Theorem1At.{0, 0} (h' + 2)) :
    ∀ c ∈ DenominatorDictionary266.chanSet h, ∀ x : OPair h → ℚ, (∀ o, eval x (row (K := ℚ) o) = 0) →
      aeval x (DenominatorDictionary266.chanForm c : MvPolynomial (OPair h) ℚ) = 0 →
      aeval x (gChan c) ≠ 0 →
      ∃ d : OPair h → ℚ, (∀ o, eval d (row (K := ℚ) o) = 0) ∧
        aeval d (DenominatorDictionary266.chanForm c : MvPolynomial (OPair h) ℚ) ≠ 0 ∧
        PowerSeries.X ^ DenominatorDictionary266.chanMult h c ∣
          aeval (pathTable (gOf x) (gOf d)) (UniformNumerator263.Nd h) := by
  intro c hc x hx hxc hg
  have hadm : (chanToForm c).Admissible :=
    (admissible_chanToForm_iff c).mpr ((DenominatorDictionary266.mem_chanSet_iff c).mp hc)
  obtain ⟨d, hd, hdc⟩ := ChannelForms264.admissible_ne_on_conserved (K := ℚ) (chanToForm c) hadm
  rw [poly_chanToForm] at hdc
  refine ⟨d, hd, hdc, ?_⟩
  exact line_dvd h6 he IH c hc x d hx ((aeval_eq_eval_any _ _).symm.trans hxc)
    (fun h0 => hg ((aeval_eq_eval_any _ _).trans h0)) hd
    (fun h0 => hdc ((aeval_eq_eval_any _ _).trans h0))

/-- **`hgW` of 255 `prod_criterion_mod_rowIdeal`** for `gChan` (264 generic points). -/
theorem exists_generic_point (c : DenominatorDictionary266.Chan h)
    (hc : c ∈ DenominatorDictionary266.chanSet h) :
    ∃ x₀ : OPair h → ℚ, (∀ o, eval x₀ (row (K := ℚ) o) = 0) ∧
      aeval x₀ (DenominatorDictionary266.chanForm c : MvPolynomial (OPair h) ℚ) = 0 ∧
      aeval x₀ (gChan c) ≠ 0 := by
  have hadm := (DenominatorDictionary266.mem_chanSet_iff c).mp hc
  cases c with
  | hard T =>
    obtain ⟨hodd, h3, h1⟩ := hadm
    by_cases hs : T.card + 1 = h
    · rw [gChan_soft hs]
      exact ChannelForms264.softBoundary_generic_point T (by omega) hs
    · rw [gChan_hard hs]
      have hTs : T.card + 2 ≤ h := by omega
      exact ChannelForms264.hardCut_generic_point T (by omega) hTs
  | mixed J =>
    obtain ⟨-, hJ2, hJ1, -⟩ := hadm
    rw [gChan_mixed]
    exact ChannelForms264.mixedCut_generic_point J hJ2 hJ1

end

end

end YMEYM.ContactAssembly269
