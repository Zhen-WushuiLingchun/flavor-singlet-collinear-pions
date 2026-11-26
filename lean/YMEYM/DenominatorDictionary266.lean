import YMEYM.O1Bridge
import YMEYM.DiskPresentationDenominator143
import YMEYM.SourceDenominator

/-!
# Component 266 (task BI): the denominator dictionary

**Theorem 1 of the paper (`thm:generic-d`) is OPEN.  Nothing in this file proves it or any paper statement.**

Author-side development, not accepted; Claude same-family review pending.

This module writes the literal cleared denominator of the C route,
`presentationDen B k P (h + 2) * cden B ((List.range h).map fun i => k (i + 1))`
(143 `DiskPresentationDenominator143.presentationDen`, 027 `SourceDenominator.cden`), at **every** configuration
satisfying the kinematic hypotheses of 262 `ContactRep` (symmetric `B`, null hard legs, null parent, conservation),
as the evaluation on the 262 physical table `physTable B (legOf k P h)` (normalization `2B`, full parent) of one
explicit, configuration-independent rational polynomial `Dd h : MQ h`, a product of channel forms:

* BI1: the mass of a block of hard letters is the 255 `hardForm`, the mass of a block `k_J + ½P` is the 255
  `mixedForm` (factor `½` of the half-parent letters carried explicitly);
* BI2 / BI3: every factor of every 143 column denominator (026 `pden` of the amputated disk word) and every factor of
  027 `cden` is an admissible channel form (`Chan.Admissible`, the 255 BE4 design);
* BI4: `presentationDen * cden = aeval (physTable …) (Dd h)`, `Dd h = ∏ c ∈ chanSet h, chanForm c ^ chanMult h c`,
  and coverage: `chanSet h` is exactly the set of admissible channels;
* BI5: `RegularChannels B k P (h + 2)` is equivalent to the non-vanishing of every channel form of `chanSet h` on the
  physical table (both directions, every `h`), and the right (tree) family of `RegularChannels` is implied by the left
  (disk) family without any kinematic hypothesis;
* BI6: the order of `Dd h` along an affine line of tables.

New objects (all configuration independent): `Chan`, `Chan.Admissible`, `chanForm`, `Dd`, `chanSet` (the packet's
`S`), `chanMult` (the packet's `mult`) and the bookkeeping maps `shiftEmb`, `blockSet`, `colChan`, `cycSet`,
`chanMultiset`.  `Chan` is kept minimal (the parallel task BG may define the same type; the coordinator reconciles).
-/

set_option autoImplicit false

namespace YMEYM.DenominatorDictionary266

open MvPolynomial CayleyTrees

noncomputable section

attribute [local instance] ConstrainedGramActual.optionLinearOrder

/-! ## A. Channels and their forms (255 README BE4 design) -/

/-- A channel: a hard set `T` (mass `s_T = B(k_T, k_T)`) or a mixed set `J` (mass `B(k_J + ½P, k_J + ½P)`).
`Fin h` index `i` is the hard label `i + 1`. -/
inductive Chan (h : ℕ) where
  | hard (T : Finset (Fin h))
  | mixed (J : Finset (Fin h))
  deriving DecidableEq

/-- Admissibility, verbatim the 255 BE4 design: hard `T` odd with `3 ≤ |T| ≤ h − 1`; mixed `J` even with
`2 ≤ |J| ≤ h − 2` on the side without label 1. -/
def Chan.Admissible {h : ℕ} : Chan h → Prop
  | .hard T => T.card % 2 = 1 ∧ 3 ≤ T.card ∧ T.card + 1 ≤ h
  | .mixed J => J.card % 2 = 0 ∧ 2 ≤ J.card ∧ J.card + 2 ≤ h ∧ ∀ i ∈ J, (i : ℕ) ≠ 0

/-- The channel forms over the 009 `offEntry` (255 BE4 design; the recursive call of the design is inlined, since
`chanForm (.hard J)` is not a structural subterm of `.mixed J`).  `rfl`-equal to the 255 `hardForm`/`mixedForm` at
`K = ℚ` (`chanForm_hard`, `chanForm_mixed`). -/
def chanForm {h : ℕ} : Chan h → EndgameFrame262.MQ h
  | .hard T => ∑ i ∈ T, ∑ j ∈ T,
      C (1 / 2 : ℚ) * ConstrainedGramActual.offEntry (K := ℚ) (some i) (some j)
  | .mixed J => C (1 / 2 : ℚ) *
      ((∑ i ∈ J, ∑ j ∈ J, C (1 / 2 : ℚ) * ConstrainedGramActual.offEntry (K := ℚ) (some i) (some j)) +
        ∑ i ∈ Jᶜ, ∑ j ∈ Jᶜ, C (1 / 2 : ℚ) * ConstrainedGramActual.offEntry (K := ℚ) (some i) (some j))

theorem chanForm_hard {h : ℕ} (T : Finset (Fin h)) :
    chanForm (.hard T) = LinearDivisorCriterion255.hardForm (K := ℚ) T := rfl

theorem chanForm_mixed {h : ℕ} (J : Finset (Fin h)) :
    chanForm (.mixed J) = LinearDivisorCriterion255.mixedForm (K := ℚ) J := rfl

/-! ## B. Label sets of lists of labels -/

/-- The embedding `i ↦ ↑i + c` of `Fin h` into `ℕ` (`c = 1`: hard label of the index `i`). -/
def shiftEmb (h c : ℕ) : Fin h ↪ ℕ :=
  ⟨fun i => (i : ℕ) + c, fun _ _ hab => Fin.ext (Nat.add_right_cancel hab)⟩

theorem map_filter_emb {h : ℕ} (e : Fin h ↪ ℕ) (L : List ℕ) (hb : ∀ x ∈ L, ∃ i, e i = x) :
    (Finset.univ.filter fun i => e i ∈ L).map e = L.toFinset := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    obtain ⟨i, rfl⟩ := hb x hx
    exact ⟨i, hx, rfl⟩

theorem card_filter_emb {h : ℕ} (e : Fin h ↪ ℕ) (L : List ℕ) (hL : L.Nodup)
    (hb : ∀ x ∈ L, ∃ i, e i = x) :
    (Finset.univ.filter fun i => e i ∈ L).card = L.length := by
  rw [← Finset.card_map e, map_filter_emb e L hb, List.toFinset_card_of_nodup hL]

theorem sum_filter_emb {V : Type*} [AddCommMonoid V] {h : ℕ} (e : Fin h ↪ ℕ) (L : List ℕ)
    (hL : L.Nodup) (hb : ∀ x ∈ L, ∃ i, e i = x) (f : ℕ → V) :
    (L.map f).sum = ∑ i ∈ Finset.univ.filter (fun i => e i ∈ L), f (e i) := by
  rw [← List.sum_toFinset f hL, ← map_filter_emb e L hb, Finset.sum_map]

theorem exists_shift {h x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ h) : ∃ i, shiftEmb h 1 i = x :=
  ⟨⟨x - 1, by omega⟩, by show x - 1 + 1 = x; omega⟩

theorem exists_val {h x : ℕ} (h2 : x < h) : ∃ i, Fin.valEmbedding (n := h) i = x :=
  ⟨⟨x, h2⟩, rfl⟩

/-- `∑_{i=1}^{h} f i = ∑_{i : Fin h} f (i + 1)`. -/
theorem sum_Icc_eq_sum_fin {V : Type*} [AddCommMonoid V] (h : ℕ) (f : ℕ → V) :
    ∑ i ∈ Finset.Icc 1 h, f i = ∑ i : Fin h, f ((i : ℕ) + 1) := by
  have hm : (Finset.univ : Finset (Fin h)).map (shiftEmb h 1) = Finset.Icc 1 h := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨i, rfl⟩
      have := i.isLt
      show 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ h
      omega
    · rintro ⟨h1, h2⟩
      exact exists_shift h1 h2
  rw [← hm, Finset.sum_map]
  rfl

/-! ## C. BI1: block masses as channel-form evaluations -/

section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem algebraMap_half : algebraMap ℚ K (1 / 2) = 1 / 2 := by
  simp

/-- The hard–hard entries of the physical table (only symmetry and null hard legs). -/
theorem aeval_offEntry_some (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (i j : Fin h) :
    aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h))
        (ConstrainedGramActual.offEntry (K := ℚ) (some i) (some j)) =
      2 * B (k ((i : ℕ) + 1)) (k ((j : ℕ) + 1)) := by
  unfold ConstrainedGramActual.offEntry
  rcases lt_trichotomy (some i : Option (Fin h)) (some j) with hlt | heq | hgt
  · rw [dite_eq_left hlt, aeval_X]
    rfl
  · have hij : i = j := Option.some_injective _ heq
    subst hij
    have := i.isLt
    rw [dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _), map_zero,
      hnull _ (by omega) (by omega), mul_zero]
  · rw [dite_eq_right (not_lt_of_gt hgt), dite_eq_left hgt, aeval_X]
    show 2 * B (k ((j : ℕ) + 1)) (k ((i : ℕ) + 1)) = _
    rw [hsymm]

/-- **BI1(a), chanForm form.** -/
theorem hardMass_eq_chanForm (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (T : Finset (Fin h)) :
    B (∑ i ∈ T, k ((i : ℕ) + 1)) (∑ i ∈ T, k ((i : ℕ) + 1)) =
      aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (chanForm (.hard T)) := by
  rw [LinearMap.map_sum₂]
  simp only [chanForm, map_sum, map_mul, aeval_C, algebraMap_half,
    aeval_offEntry_some B k P h hsymm hnull]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **BI1(a)** (packet form, the 255 `hardForm` at `K = ℚ` read in `MQ h`): only symmetry and null hard legs. -/
theorem hardMass_eq (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (T : Finset (Fin h)) :
    B (∑ i ∈ T, k ((i : ℕ) + 1)) (∑ i ∈ T, k ((i : ℕ) + 1)) =
      aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h))
        (LinearDivisorCriterion255.hardForm (K := ℚ) T : EndgameFrame262.MQ h) :=
  hardMass_eq_chanForm B k P h hsymm hnull T

/-- **BI1(b), chanForm form.** The half-parent letter is `(1/2) • P` (029 equal split); the full parent `P` enters
`physTable` only through the conservation `P = −∑ k` and `B P P = 0`. -/
theorem mixedMass_eq_chanForm (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (hcons : (∑ i ∈ Finset.Icc 1 h, k i) + P = 0) (J : Finset (Fin h)) :
    B (∑ i ∈ J, k ((i : ℕ) + 1) + (1 / 2 : K) • P) (∑ i ∈ J, k ((i : ℕ) + 1) + (1 / 2 : K) • P) =
      aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (chanForm (.mixed J)) := by
  have hm : aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (chanForm (.mixed J)) =
      1 / 2 * (aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (chanForm (.hard J)) +
        aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (chanForm (.hard Jᶜ))) := by
    simp only [chanForm, map_mul, map_add, aeval_C, algebraMap_half]
  rw [hm, ← hardMass_eq_chanForm B k P h hsymm hnull J, ← hardMass_eq_chanForm B k P h hsymm hnull Jᶜ]
  have hsum : (∑ i ∈ Finset.Icc 1 h, k i) =
      (∑ i ∈ J, k ((i : ℕ) + 1)) + ∑ i ∈ Jᶜ, k ((i : ℕ) + 1) := by
    rw [sum_Icc_eq_sum_fin]
    exact (Finset.sum_add_sum_compl J _).symm
  rw [hsum] at hcons
  have hPab : P = -((∑ i ∈ J, k ((i : ℕ) + 1)) + ∑ i ∈ Jᶜ, k ((i : ℕ) + 1)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hcons
  rw [hPab] at hP ⊢
  simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul] at hP ⊢
  linear_combination (-1 / 4 : K) * hP

/-- **BI1(b)** (packet form, the 255 `mixedForm` at `K = ℚ` read in `MQ h`). -/
theorem mixedMass_eq (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (hcons : (∑ i ∈ Finset.Icc 1 h, k i) + P = 0) (J : Finset (Fin h)) :
    B (∑ i ∈ J, k ((i : ℕ) + 1) + (1 / 2 : K) • P) (∑ i ∈ J, k ((i : ℕ) + 1) + (1 / 2 : K) • P) =
      aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h))
        (LinearDivisorCriterion255.mixedForm (K := ℚ) J : EndgameFrame262.MQ h) :=
  mixedMass_eq_chanForm B k P h hsymm hnull hP hcons J

end

/-! ## D. BI2: the factors of the 143 column denominators -/

/-- The label set (as `Fin h` indices, label `i + 1`) of the positional block `q` of the label word `1 :: r`;
the half-parent letter carries no label. -/
def blockSet (h : ℕ) (r : List ℕ) (q : ℕ × ℕ) : Finset (Fin h) :=
  Finset.univ.filter fun i : Fin h => (i : ℕ) + 1 ∈ CayleyDenominator.seg (1 :: r) q

/-- The channel of the positional block `q` of the amputated disk word `[k 1] ++ r.map k ++ [½P]`: hard when the
block ends before the half-parent letter (`q.1 + q.2 ≤ h`), mixed when it contains it. -/
def colChan (h : ℕ) (r : List ℕ) (q : ℕ × ℕ) : Chan h :=
  if q.1 + q.2 ≤ h then .hard (blockSet h r q) else .mixed (blockSet h r q)

theorem perm_of_mem_columns {h : ℕ} {r : List ℕ} (hr : r ∈ DiskKernelRows.columns (h + 2)) :
    r.Perm (DiskKernelRows.hardLabels (h + 2)) :=
  List.mem_permutations'.mp hr

theorem mem_hardLabels {h x : ℕ} : x ∈ DiskKernelRows.hardLabels (h + 2) ↔ 2 ≤ x ∧ x ≤ h := by
  rw [DiskKernelRows.hardLabels, List.mem_range'_1]
  omega

theorem length_hardLabels (h : ℕ) : (DiskKernelRows.hardLabels (h + 2)).length = h - 1 := by
  rw [DiskKernelRows.hardLabels, List.length_range']
  omega

theorem nodup_hardLabels (h : ℕ) : (DiskKernelRows.hardLabels (h + 2)).Nodup :=
  List.nodup_range'

theorem column_nodup {h : ℕ} {r : List ℕ} (hr : r ∈ DiskKernelRows.columns (h + 2)) :
    (1 :: r).Nodup := by
  rw [List.nodup_cons]
  refine ⟨fun h1 => ?_, (perm_of_mem_columns hr).nodup_iff.mpr (nodup_hardLabels h)⟩
  have := mem_hardLabels.mp ((perm_of_mem_columns hr).subset h1)
  omega

theorem column_bounds {h : ℕ} (hh : 1 ≤ h) {r : List ℕ} (hr : r ∈ DiskKernelRows.columns (h + 2)) :
    ∀ x ∈ 1 :: r, 1 ≤ x ∧ x ≤ h := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · have := mem_hardLabels.mp ((perm_of_mem_columns hr).subset hx)
    omega

theorem column_length_sub {h : ℕ} {r : List ℕ} (hr : r ∈ DiskKernelRows.columns (h + 2)) :
    (1 :: r).length = h - 1 + 1 := by
  rw [List.length_cons, (perm_of_mem_columns hr).length_eq, length_hardLabels]

theorem column_length {h : ℕ} (hh : 1 ≤ h) {r : List ℕ} (hr : r ∈ DiskKernelRows.columns (h + 2)) :
    (1 :: r).length = h := by
  rw [column_length_sub hr]
  omega

theorem seg_nodup {L : List ℕ} (hL : L.Nodup) (q : ℕ × ℕ) : (CayleyDenominator.seg L q).Nodup :=
  hL.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

theorem exists_shift_of_mem_seg {h : ℕ} (hh : 1 ≤ h) {r : List ℕ}
    (hr : r ∈ DiskKernelRows.columns (h + 2)) (q : ℕ × ℕ) :
    ∀ x ∈ CayleyDenominator.seg (1 :: r) q, ∃ i, shiftEmb h 1 i = x := fun x hx =>
  exists_shift (column_bounds hh hr x (CayleyDenominator.mem_of_mem_seg hx)).1
    (column_bounds hh hr x (CayleyDenominator.mem_of_mem_seg hx)).2

/-- The sum of the hard letters of a block is the sum over its label set. -/
theorem block_sum {V : Type*} [AddCommMonoid V] (k : ℕ → V) {h : ℕ} (hh : 1 ≤ h) {r : List ℕ}
    (hr : r ∈ DiskKernelRows.columns (h + 2)) (q : ℕ × ℕ) :
    ((CayleyDenominator.seg (1 :: r) q).map k).sum = ∑ i ∈ blockSet h r q, k ((i : ℕ) + 1) :=
  sum_filter_emb (shiftEmb h 1) _ (seg_nodup (column_nodup hr) q)
    (exists_shift_of_mem_seg hh hr q) k

theorem card_blockSet {h : ℕ} (hh : 1 ≤ h) {r : List ℕ} (hr : r ∈ DiskKernelRows.columns (h + 2))
    (q : ℕ × ℕ) : (blockSet h r q).card = (CayleyDenominator.seg (1 :: r) q).length :=
  card_filter_emb (shiftEmb h 1) _ (seg_nodup (column_nodup hr) q) (exists_shift_of_mem_seg hh hr q)

theorem seg_map {α β : Type*} (f : α → β) (L : List α) (q : ℕ × ℕ) :
    CayleyDenominator.seg (L.map f) q = (CayleyDenominator.seg L q).map f := by
  simp only [CayleyDenominator.seg, List.map_take, List.map_drop]

theorem seg_word_hard {α β : Type*} (k : α → β) (x : β) (L : List α) (q : ℕ × ℕ)
    (hq : q.1 + q.2 ≤ L.length) :
    CayleyDenominator.seg (L.map k ++ [x]) q = (CayleyDenominator.seg L q).map k := by
  rw [CayleyDenominator.seg_append_left _ _ q (by rw [List.length_map]; exact hq), seg_map]

theorem seg_word_mixed {α β : Type*} (k : α → β) (x : β) (L : List α) (q : ℕ × ℕ)
    (h1 : L.length < q.1 + q.2) (h2 : q.1 ≤ L.length) :
    CayleyDenominator.seg (L.map k ++ [x]) q = (CayleyDenominator.seg L q).map k ++ [x] := by
  unfold CayleyDenominator.seg
  rw [List.drop_append_of_le_length (by rw [List.length_map]; exact h2), List.take_append,
    List.take_of_length_le (l := [x])
      (by simp only [List.length_drop, List.length_map, List.length_singleton]; omega),
    List.map_take, List.map_drop]

section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

omit [CharZero K] in
theorem dropLast_diskWord (k : ℕ → V) (P : V) (r : List ℕ) :
    (DiskSource.diskWord K k P r).dropLast = (1 :: r).map k ++ [(1 / 2 : K) • P] := by
  unfold DiskSource.diskWord
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp

omit [CharZero K] in
theorem word_length (k : ℕ → V) (P : V) {h : ℕ} {r : List ℕ}
    (hr : r ∈ DiskKernelRows.columns (h + 2)) :
    (DiskSource.diskWord K k P r).dropLast.length = h - 1 + 2 := by
  rw [dropLast_diskWord, List.length_append, List.length_map, column_length_sub hr,
    List.length_singleton]

/-- **BI2 (factor form).**  The factor `prop B (seg w q)` of the 026 `pden` of the amputated disk word
`w = (diskWord K k P r).dropLast` is the evaluation of the channel form of `colChan h r q`. -/
theorem colFactor_eq (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (hcons : (∑ i ∈ Finset.Icc 1 h, k i) + P = 0)
    {r : List ℕ} (hr : r ∈ DiskKernelRows.columns (h + 2)) {q : ℕ × ℕ}
    (hq : q ∈ CayleyDenominator.pivs (h + 1)) :
    prop B (CayleyDenominator.seg (DiskSource.diskWord K k P r).dropLast q) =
      aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h))
        (chanForm (colChan h r q)) := by
  obtain ⟨hq1, -, hq3, hq2⟩ := CayleyDenominator.mem_pivs.mp hq
  have hh : 1 ≤ h := by omega
  have hlen := column_length hh hr
  rw [dropLast_diskWord]
  unfold colChan
  split_ifs with hc
  · rw [seg_word_hard k _ (1 :: r) q (by omega)]
    unfold CayleyTrees.prop CayleyTrees.total
    rw [block_sum k hh hr q]
    exact hardMass_eq_chanForm B k P h hsymm hnull _
  · rw [seg_word_mixed k _ (1 :: r) q (by omega) (by omega)]
    unfold CayleyTrees.prop CayleyTrees.total
    rw [List.sum_append, List.sum_singleton, block_sum k hh hr q]
    exact mixedMass_eq_chanForm B k P h hsymm hnull hP hcons _

omit [CharZero K] in
theorem pivs_word_length (k : ℕ → V) (P : V) {h : ℕ} {r : List ℕ}
    (hr : r ∈ DiskKernelRows.columns (h + 2)) :
    CayleyDenominator.pivs (DiskSource.diskWord K k P r).dropLast.length =
      CayleyDenominator.pivs (h + 1) := by
  rw [word_length k P hr]
  ext q
  simp only [CayleyDenominator.mem_pivs]
  omega

/-- **BI2 (column form).**  The 143 column denominator is the evaluation of the product of its channel forms. -/
theorem columnDen_eq (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (hcons : (∑ i ∈ Finset.Icc 1 h, k i) + P = 0)
    {r : List ℕ} (hr : r ∈ DiskKernelRows.columns (h + 2)) :
    DiskPresentationDenominator143.columnDen B k P r =
      aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h))
        (∏ q ∈ CayleyDenominator.pivs (h + 1), chanForm (colChan h r q)) := by
  rw [map_prod]
  unfold DiskPresentationDenominator143.columnDen
  rw [CayleyDenominator.pden_eq, pivs_word_length k P hr]
  exact Finset.prod_congr rfl fun q hq => colFactor_eq B k P h hsymm hnull hP hcons hr hq

theorem presentationDen_eq (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (hcons : (∑ i ∈ Finset.Icc 1 h, k i) + P = 0) :
    DiskPresentationDenominator143.presentationDen B k P (h + 2) =
      aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h))
        (((DiskKernelRows.columns (h + 2)).map fun r =>
          ∏ q ∈ CayleyDenominator.pivs (h + 1), chanForm (colChan h r q)).prod) := by
  rw [map_list_prod, List.map_map]
  unfold DiskPresentationDenominator143.presentationDen
  congr 1
  exact List.map_congr_left fun r hr => columnDen_eq B k P h hsymm hnull hP hcons hr

end

/-! ## E. BI3: the factors of the 027 tree denominator -/

/-- The index set of the cyclic positional interval `q` of the hard word (index `i` = hard label `i + 1`). -/
def cycSet (h : ℕ) (q : ℕ × ℕ) : Finset (Fin h) :=
  Finset.univ.filter fun i : Fin h => (i : ℕ) ∈ SourceDenominator.cseg (List.range h) q

theorem cseg_map {α β : Type*} (f : α → β) (L : List α) (q : ℕ × ℕ) :
    SourceDenominator.cseg (L.map f) q = (SourceDenominator.cseg L q).map f := by
  simp only [SourceDenominator.cseg, List.map_take, List.map_rotate]

theorem cseg_range_nodup (h : ℕ) (q : ℕ × ℕ) : (SourceDenominator.cseg (List.range h) q).Nodup :=
  (List.nodup_rotate.mpr List.nodup_range).sublist (List.take_sublist _ _)

theorem cseg_range_lt {h : ℕ} {q : ℕ × ℕ} {x : ℕ}
    (hx : x ∈ SourceDenominator.cseg (List.range h) q) : x < h :=
  List.mem_range.mp (SourceDenominator.mem_of_mem_cseg hx)

theorem cseg_range_length {h : ℕ} {q : ℕ × ℕ} (hq : q.2 ≤ h) :
    (SourceDenominator.cseg (List.range h) q).length = q.2 := by
  simp only [SourceDenominator.cseg, List.length_take, List.length_rotate, List.length_range]
  omega

theorem cyc_sum {V : Type*} [AddCommMonoid V] (k : ℕ → V) (h : ℕ) (q : ℕ × ℕ) :
    (SourceDenominator.cseg ((List.range h).map fun i => k (i + 1)) q).sum =
      ∑ i ∈ cycSet h q, k ((i : ℕ) + 1) := by
  rw [cseg_map]
  exact sum_filter_emb Fin.valEmbedding _ (cseg_range_nodup h q)
    (fun x hx => exists_val (cseg_range_lt hx)) _

theorem card_cycSet {h : ℕ} {q : ℕ × ℕ} (hq : q.2 ≤ h) : (cycSet h q).card = q.2 := by
  rw [← cseg_range_length hq]
  exact card_filter_emb Fin.valEmbedding _ (cseg_range_nodup h q)
    (fun x hx => exists_val (cseg_range_lt hx))

section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **BI3 (factor form).**  Every cyclic interval propagator of the hard word is the hard channel form of its
index set (any `q`; only symmetry and null hard legs). -/
theorem cycFactor_eq (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (q : ℕ × ℕ) :
    prop B (SourceDenominator.cseg ((List.range h).map fun i => k (i + 1)) q) =
      aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h))
        (chanForm (.hard (cycSet h q))) := by
  unfold CayleyTrees.prop CayleyTrees.total
  rw [cyc_sum]
  exact hardMass_eq_chanForm B k P h hsymm hnull _

/-- **BI3 (product form).** -/
theorem cden_eq (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0) :
    SourceDenominator.cden B ((List.range h).map fun i => k (i + 1)) =
      aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h))
        (∏ q ∈ SourceDenominator.civs h, chanForm (.hard (cycSet h q))) := by
  rw [map_prod]
  unfold SourceDenominator.cden
  rw [List.length_map, List.length_range]
  exact Finset.prod_congr rfl fun q _ => cycFactor_eq B k P h hsymm hnull q

end

/-! ## F. BI4: the product dictionary and its regrouping -/

/-- **The explicit denominator polynomial** (rational coefficients, configuration independent): the product over
the 143 columns and their proper odd positional blocks, times the product over the 027 cyclic intervals. -/
def Dd (h : ℕ) : EndgameFrame262.MQ h :=
  ((DiskKernelRows.columns (h + 2)).map fun r =>
      ∏ q ∈ CayleyDenominator.pivs (h + 1), chanForm (colChan h r q)).prod *
    ∏ q ∈ SourceDenominator.civs h, chanForm (.hard (cycSet h q))

/-- The multiset of all factor channels (one entry per positional factor of `presentationDen · cden`). -/
def chanMultiset (h : ℕ) : Multiset (Chan h) :=
  (DiskKernelRows.columns (h + 2) : Multiset (List ℕ)).bind
      (fun r => (CayleyDenominator.pivs (h + 1)).val.map (colChan h r)) +
    (SourceDenominator.civs h).val.map (fun q => Chan.hard (cycSet h q))

/-- The packet's `S`: the channels that occur. -/
def chanSet (h : ℕ) : Finset (Chan h) := (chanMultiset h).toFinset

/-- The packet's `mult`: the number of positional factors with the given channel. -/
def chanMult (h : ℕ) (c : Chan h) : ℕ := (chanMultiset h).count c

theorem Dd_eq_multiset_prod (h : ℕ) : Dd h = ((chanMultiset h).map chanForm).prod := by
  rw [Dd, chanMultiset, Multiset.map_add, Multiset.prod_add, Multiset.map_bind, Multiset.prod_bind]
  congr 1
  · rw [Multiset.map_coe, Multiset.prod_coe]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  · rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl

/-- **BI4 (regrouped form).** -/
theorem Dd_eq_prod_pow (h : ℕ) : Dd h = ∏ c ∈ chanSet h, chanForm c ^ chanMult h c := by
  rw [Dd_eq_multiset_prod, Finset.prod_multiset_map_count]
  rfl

theorem mem_chanMultiset {h : ℕ} {c : Chan h} :
    c ∈ chanMultiset h ↔
      (∃ r ∈ DiskKernelRows.columns (h + 2), ∃ q ∈ CayleyDenominator.pivs (h + 1), colChan h r q = c) ∨
        ∃ q ∈ SourceDenominator.civs h, Chan.hard (cycSet h q) = c := by
  simp only [chanMultiset, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_coe, Multiset.mem_map,
    Finset.mem_val]

theorem one_le_chanMult {h : ℕ} {c : Chan h} (hc : c ∈ chanSet h) : 1 ≤ chanMult h c :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hc)

section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **BI4.**  The literal cleared denominator `presentationDen · cden` is the evaluation of the one explicit
polynomial `Dd h` on the 262 physical table, at every configuration with the kinematic hypotheses of 262
`ContactRep` (no regularity hypothesis). -/
theorem den_eq_aeval_Dd (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (hcons : (∑ i ∈ Finset.Icc 1 h, k i) + P = 0) :
    DiskPresentationDenominator143.presentationDen B k P (h + 2) *
        SourceDenominator.cden B ((List.range h).map fun i => k (i + 1)) =
      aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (Dd h) := by
  rw [Dd, map_mul, presentationDen_eq B k P h hsymm hnull hP hcons, cden_eq B k P h hsymm hnull]

theorem aeval_Dd_eq_prod (h : ℕ) (x : ConstrainedGramActual.StrictPair (Option (Fin h)) → K) :
    aeval x (Dd h) = ∏ c ∈ chanSet h, aeval x (chanForm c) ^ chanMult h c := by
  rw [Dd_eq_prod_pow, map_prod]
  simp only [map_pow]

theorem aeval_Dd_ne_zero_iff (h : ℕ) (x : ConstrainedGramActual.StrictPair (Option (Fin h)) → K) :
    aeval x (Dd h) ≠ 0 ↔ ∀ c ∈ chanSet h, aeval x (chanForm c) ≠ 0 := by
  rw [aeval_Dd_eq_prod, Finset.prod_ne_zero_iff]
  refine forall₂_congr fun c hc => ?_
  exact pow_ne_zero_iff (Nat.pos_iff_ne_zero.mp (one_le_chanMult hc))

end

/-! ## G. Admissibility of every factor channel, and coverage of all admissible channels -/

theorem one_not_mem_seg {h : ℕ} {r : List ℕ} (hr : r ∈ DiskKernelRows.columns (h + 2))
    {q : ℕ × ℕ} (hq : 1 ≤ q.1) : 1 ∉ CayleyDenominator.seg (1 :: r) q := by
  intro hmem
  obtain ⟨m, hm⟩ : ∃ m, q.1 = m + 1 := ⟨q.1 - 1, by omega⟩
  have h1 : 1 ∈ (1 :: r).drop q.1 := List.mem_of_mem_take hmem
  rw [hm, List.drop_succ_cons] at h1
  exact (List.nodup_cons.mp (column_nodup hr)).1 (List.mem_of_mem_drop h1)

/-- **BI2 (admissibility).**  Hard blocks: `|T| = q.2` odd, `3 ≤ |T| ≤ h − 1`; mixed blocks: `|J| = q.2 − 1` even,
`2 ≤ |J| ≤ h − 2`, and label 1 is not in `J` (a mixed block starts at position `q.1 = h + 1 − q.2 ≥ 2`). -/
theorem colChan_admissible {h : ℕ} {r : List ℕ} (hr : r ∈ DiskKernelRows.columns (h + 2))
    {q : ℕ × ℕ} (hq : q ∈ CayleyDenominator.pivs (h + 1)) : (colChan h r q).Admissible := by
  obtain ⟨hq1, hodd, hq3, hq2⟩ := CayleyDenominator.mem_pivs.mp hq
  have hh : 1 ≤ h := by omega
  have hlen := column_length hh hr
  have hcard := card_blockSet hh hr q
  have hsl : (CayleyDenominator.seg (1 :: r) q).length = min q.2 (h - q.1) := by
    simp only [CayleyDenominator.seg, List.length_take, List.length_drop, hlen]
  unfold colChan
  split_ifs with hc
  · simp only [Chan.Admissible]
    omega
  · simp only [Chan.Admissible]
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro i hi hi0
    have hmem : (i : ℕ) + 1 ∈ CayleyDenominator.seg (1 :: r) q := by
      simpa [blockSet] using hi
    rw [hi0, zero_add] at hmem
    exact one_not_mem_seg hr (q := q) (by omega) hmem

/-- **BI3 (admissibility).**  `|T_q| = q.2` odd, `3 ≤ |T_q| ≤ h − 3`. -/
theorem cycChan_admissible {h : ℕ} {q : ℕ × ℕ} (hq : q ∈ SourceDenominator.civs h) :
    (Chan.hard (cycSet h q)).Admissible ∧ (cycSet h q).card + 3 ≤ h := by
  obtain ⟨-, hodd, hq3, hq2⟩ := SourceDenominator.mem_civs.mp hq
  have hc : (cycSet h q).card = q.2 := card_cycSet (by omega)
  simp only [Chan.Admissible]
  omega

theorem admissible_of_mem_chanSet {h : ℕ} {c : Chan h} (hc : c ∈ chanSet h) : c.Admissible := by
  rcases mem_chanMultiset.mp (Multiset.mem_toFinset.mp hc) with ⟨r, hr, q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact colChan_admissible hr hq
  · exact (cycChan_admissible hq).1

/-- Membership of a shifted index in the filter of the hard labels by a label set. -/
theorem mem_filter_labels {h : ℕ} (X : Finset (Fin h)) (i : Fin h) :
    (i : ℕ) + 1 ∈ (DiskKernelRows.hardLabels (h + 2)).filter
        (fun x => decide (x ∈ X.map (shiftEmb h 1))) ↔ i ∈ X ∧ (i : ℕ) ≠ 0 := by
  simp only [List.mem_filter, mem_hardLabels, decide_eq_true_eq, Finset.mem_map]
  have := i.isLt
  constructor
  · rintro ⟨⟨h2, -⟩, j, hj, hji⟩
    have hji' : (j : ℕ) + 1 = (i : ℕ) + 1 := hji
    have hij : j = i := Fin.ext (by omega)
    subst hij
    exact ⟨hj, by omega⟩
  · rintro ⟨hi, hi0⟩
    exact ⟨⟨by omega, by omega⟩, i, hi, rfl⟩

theorem length_filter_labels {h : ℕ} (X : Finset (Fin h)) :
    ((DiskKernelRows.hardLabels (h + 2)).filter
        (fun x => decide (x ∈ X.map (shiftEmb h 1)))).length =
      (X.filter fun i : Fin h => (i : ℕ) ≠ 0).card := by
  rw [← card_filter_emb (shiftEmb h 1) _ ((nodup_hardLabels h).filter _)]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_filter_labels X i
  · intro x hx
    have := mem_hardLabels.mp (List.mem_of_mem_filter hx)
    exact exists_shift (by omega) this.2

/-- Coverage, mixed channels: the column `(labels ∉ J) ++ (labels of J)` has `J` as its last proper block. -/
theorem exists_col_mixed {h : ℕ} {J : Finset (Fin h)} (hJ : (Chan.mixed J).Admissible) :
    ∃ r ∈ DiskKernelRows.columns (h + 2), ∃ q ∈ CayleyDenominator.pivs (h + 1),
      colChan h r q = .mixed J := by
  simp only [Chan.Admissible] at hJ
  obtain ⟨hpar, h2, hle, h0⟩ := hJ
  have hperm := List.filter_append_perm (fun x => decide (x ∈ J.map (shiftEmb h 1)))
    (DiskKernelRows.hardLabels (h + 2))
  have hA := length_filter_labels J
  rw [Finset.filter_true_of_mem fun i hi => h0 i hi] at hA
  have hAB := hperm.length_eq
  rw [List.length_append, length_hardLabels] at hAB
  refine ⟨_ ++ _, List.mem_permutations'.mpr (List.perm_append_comm.trans hperm),
    (h - J.card, J.card + 1), ?_, ?_⟩
  · rw [CayleyDenominator.mem_pivs]
    dsimp only
    omega
  · have hseg : CayleyDenominator.seg (1 :: ((DiskKernelRows.hardLabels (h + 2)).filter
          (fun x => !decide (x ∈ J.map (shiftEmb h 1))) ++
          (DiskKernelRows.hardLabels (h + 2)).filter
            (fun x => decide (x ∈ J.map (shiftEmb h 1))))) (h - J.card, J.card + 1) =
        (DiskKernelRows.hardLabels (h + 2)).filter
          (fun x => decide (x ∈ J.map (shiftEmb h 1))) := by
      unfold CayleyDenominator.seg
      dsimp only
      rw [← List.cons_append, List.drop_left' (by rw [List.length_cons]; omega),
        List.take_of_length_le (by omega)]
    unfold colChan
    dsimp only
    rw [ite_eq_right (by omega)]
    congr 1
    ext i
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hseg, mem_filter_labels]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', h0 i h'⟩⟩

/-- Coverage, hard channels: the column `(labels of T, label 1 removed) ++ (other labels)`; the block starts at
position `0` if `0 ∈ T` and at position `1` otherwise. -/
theorem exists_col_hard {h : ℕ} {T : Finset (Fin h)} (hT : (Chan.hard T).Admissible) :
    ∃ r ∈ DiskKernelRows.columns (h + 2), ∃ q ∈ CayleyDenominator.pivs (h + 1),
      colChan h r q = .hard T := by
  simp only [Chan.Admissible] at hT
  obtain ⟨hpar, h3, hle⟩ := hT
  have hperm := List.filter_append_perm (fun x => decide (x ∈ T.map (shiftEmb h 1)))
    (DiskKernelRows.hardLabels (h + 2))
  have hA := length_filter_labels T
  have hAB := hperm.length_eq
  rw [List.length_append, length_hardLabels] at hAB
  by_cases h0 : ∃ i ∈ T, (i : ℕ) = 0
  · obtain ⟨i₀, hi₀, hi₀0⟩ := h0
    have herase : T.filter (fun i : Fin h => (i : ℕ) ≠ 0) = T.erase i₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hi, hne⟩
        exact ⟨fun h' => hne (h' ▸ hi₀0), hi⟩
      · rintro ⟨hne, hi⟩
        exact ⟨hi, fun h' => hne (Fin.ext (h'.trans hi₀0.symm))⟩
    rw [herase, Finset.card_erase_of_mem hi₀] at hA
    refine ⟨_ ++ _, List.mem_permutations'.mpr hperm, (0, T.card), ?_, ?_⟩
    · rw [CayleyDenominator.mem_pivs]
      dsimp only
      omega
    · have hseg : CayleyDenominator.seg (1 :: ((DiskKernelRows.hardLabels (h + 2)).filter
            (fun x => decide (x ∈ T.map (shiftEmb h 1))) ++
            (DiskKernelRows.hardLabels (h + 2)).filter
              (fun x => !decide (x ∈ T.map (shiftEmb h 1))))) (0, T.card) =
          1 :: (DiskKernelRows.hardLabels (h + 2)).filter
            (fun x => decide (x ∈ T.map (shiftEmb h 1))) := by
        unfold CayleyDenominator.seg
        dsimp only
        obtain ⟨t, ht⟩ : ∃ t, T.card = t + 1 := ⟨T.card - 1, by omega⟩
        rw [List.drop_zero, ht, List.take_succ_cons, List.take_left' (by omega)]
      unfold colChan
      dsimp only
      rw [ite_eq_left (by omega)]
      congr 1
      ext i
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hseg, List.mem_cons, mem_filter_labels]
      constructor
      · rintro (h1 | ⟨hi, -⟩)
        · have hii : i = i₀ := Fin.ext (by omega)
          rw [hii]
          exact hi₀
        · exact hi
      · intro hi
        by_cases hi0 : (i : ℕ) = 0
        · left
          omega
        · right
          exact ⟨hi, hi0⟩
  · simp only [not_exists, not_and] at h0
    rw [Finset.filter_true_of_mem fun i hi => h0 i hi] at hA
    refine ⟨_ ++ _, List.mem_permutations'.mpr hperm, (1, T.card), ?_, ?_⟩
    · rw [CayleyDenominator.mem_pivs]
      dsimp only
      omega
    · have hseg : CayleyDenominator.seg (1 :: ((DiskKernelRows.hardLabels (h + 2)).filter
            (fun x => decide (x ∈ T.map (shiftEmb h 1))) ++
            (DiskKernelRows.hardLabels (h + 2)).filter
              (fun x => !decide (x ∈ T.map (shiftEmb h 1))))) (1, T.card) =
          (DiskKernelRows.hardLabels (h + 2)).filter
            (fun x => decide (x ∈ T.map (shiftEmb h 1))) := by
        unfold CayleyDenominator.seg
        dsimp only
        rw [List.drop_one, List.tail_cons, List.take_left' hA]
      unfold colChan
      dsimp only
      rw [ite_eq_left (by omega)]
      congr 1
      ext i
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hseg, mem_filter_labels]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', h0 i h'⟩⟩

theorem exists_col_of_admissible {h : ℕ} {c : Chan h} (hc : c.Admissible) :
    ∃ r ∈ DiskKernelRows.columns (h + 2), ∃ q ∈ CayleyDenominator.pivs (h + 1), colChan h r q = c := by
  cases c with
  | hard T => exact exists_col_hard hc
  | mixed J => exact exists_col_mixed hc

/-- **BI4 (coverage).**  The channels that occur are exactly the admissible ones (every `h`). -/
theorem mem_chanSet_iff {h : ℕ} (c : Chan h) : c ∈ chanSet h ↔ c.Admissible := by
  constructor
  · exact admissible_of_mem_chanSet
  · intro hc
    obtain ⟨r, hr, q, hq, rfl⟩ := exists_col_of_admissible hc
    exact Multiset.mem_toFinset.mpr (mem_chanMultiset.mpr (Or.inl ⟨r, hr, q, hq, rfl⟩))

/-- Every cyclic (tree) channel already occurs among the column (disk) channels. -/
theorem cyc_mem_col {h : ℕ} {q : ℕ × ℕ} (hq : q ∈ SourceDenominator.civs h) :
    ∃ r ∈ DiskKernelRows.columns (h + 2), ∃ q' ∈ CayleyDenominator.pivs (h + 1),
      colChan h r q' = .hard (cycSet h q) :=
  exists_col_of_admissible (cycChan_admissible hq).1

theorem hardWord_eq {V : Type*} (k : ℕ → V) (h : ℕ) :
    DiskSource.hardWord k (h + 2) = (List.range h).map fun i => k (i + 1) := by
  simp only [DiskSource.hardWord, Nat.add_sub_cancel]

/-! ## H. BI5: `RegularChannels` is the non-vanishing of the channel forms -/

section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The left (disk) family of `RegularChannels` is the non-vanishing of the channel forms of `chanSet h`. -/
theorem left_iff (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (hcons : (∑ i ∈ Finset.Icc 1 h, k i) + P = 0) :
    (∀ r ∈ DiskKernelRows.columns (h + 2),
        DiskSource.RegularWord B (DiskSource.diskWord K k P r).dropLast) ↔
      ∀ c ∈ chanSet h,
        aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (chanForm c) ≠ 0 := by
  constructor
  · intro hleft c hc
    obtain ⟨r, hr, q, hq, rfl⟩ := exists_col_of_admissible (admissible_of_mem_chanSet hc)
    rw [← colFactor_eq B k P h hsymm hnull hP hcons hr hq]
    obtain ⟨hq1, hodd, hq3, hq2⟩ := CayleyDenominator.mem_pivs.mp hq
    have hlen := word_length (K := K) k P hr
    exact hleft r hr q.1 q.2 hq3 (by omega) hodd (by omega)
  · intro hall r hr i l h3 hl hodd hil
    have hlen := word_length (K := K) k P hr
    have hq : (i, l) ∈ CayleyDenominator.pivs (h + 1) := by
      rw [CayleyDenominator.mem_pivs]
      dsimp only
      omega
    have hne := hall _ (Multiset.mem_toFinset.mpr
      (mem_chanMultiset.mpr (Or.inl ⟨r, hr, (i, l), hq, rfl⟩)))
    rw [← colFactor_eq B k P h hsymm hnull hP hcons hr hq] at hne
    exact hne

omit [CharZero K] in
/-- **The right (tree) family of `RegularChannels` follows from the left (disk) family**, with no kinematic
hypothesis: every right block is a hard block of label set an admissible hard channel, which already occurs as a
block of some basis column, with the same momentum sum. -/
theorem regularChannels_right_of_left (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hleft : ∀ r ∈ DiskKernelRows.columns (h + 2),
      DiskSource.RegularWord B (DiskSource.diskWord K k P r).dropLast) :
    ∀ j < h + 2 - 2, DiskSource.RegularWord B ((DiskSource.hardWord k (h + 2)).rotate j) := by
  intro j _ i l h3 hl hodd hil
  rw [hardWord_eq] at hl hil ⊢
  simp only [List.length_rotate, List.length_map, List.length_range] at hl hil
  have hcs := SourceDenominator.cseg_rotate ((List.range h).map fun i => k (i + 1)) j i l
    (by rw [List.length_map, List.length_range]; exact hil)
  rw [List.length_map, List.length_range] at hcs
  have hsum : CayleyTrees.total (DiskSource.subBlock
      (((List.range h).map fun i => k (i + 1)).rotate j) i l) =
      ∑ x ∈ cycSet h ((j + i) % h, l), k ((x : ℕ) + 1) := by
    show (CayleyDenominator.seg _ (i, l)).sum = _
    rw [← hcs, cyc_sum]
  have hc : (cycSet h ((j + i) % h, l)).card = l := card_cycSet (by show l ≤ h; omega)
  have hadm : (Chan.hard (cycSet h ((j + i) % h, l))).Admissible := by
    simp only [Chan.Admissible]
    omega
  obtain ⟨r, hr, ⟨a, b⟩, hq, hrq⟩ := exists_col_hard hadm
  obtain ⟨hq1, hodd', hq3, hq2⟩ := CayleyDenominator.mem_pivs.mp hq
  dsimp only at hq1 hodd' hq3 hq2
  have hh : 1 ≤ h := by omega
  have hlen := word_length (K := K) k P hr
  unfold colChan at hrq
  dsimp only at hrq
  split_ifs at hrq with hab
  · injection hrq with hbs
    have hne := hleft r hr a b hq3 (by omega) hodd' (by omega)
    have htot : CayleyTrees.total (DiskSource.subBlock (DiskSource.diskWord K k P r).dropLast a b) =
        ∑ x ∈ cycSet h ((j + i) % h, l), k ((x : ℕ) + 1) := by
      show (CayleyDenominator.seg _ (a, b)).sum = _
      rw [dropLast_diskWord, seg_word_hard k _ (1 :: r) (a, b)
        (by rw [column_length hh hr]; exact hab), block_sum k hh hr, hbs]
    rw [htot] at hne
    rw [hsum]
    exact hne

/-- Index-set comparison, right family: for **even** `h`, the block `(i, l)` of the rotation `j` of the hard word
(`3 ≤ l`, `l + 2 ≤ h`, `l` odd) is the cyclic interval `((j + i) % h, l)` of 027 `civs h` (`cseg_rotate`), so the right
family of `RegularChannels` and the factors of `cden` have the same index set.  For odd `h` the right family has the
extra length `h − 2` blocks, which are not `cden` factors (but are admissible hard channels, see
`regularChannels_right_of_left`). -/
theorem right_block_mem_civs {h j i l : ℕ} (he : Even h) (hj : j < h) (h3 : 3 ≤ l) (hl : l + 2 ≤ h)
    (hodd : l % 2 = 1) : ((j + i) % h, l) ∈ SourceDenominator.civs h := by
  obtain ⟨m, hm⟩ := he
  rw [SourceDenominator.mem_civs]
  exact ⟨Nat.mod_lt _ (by omega), hodd, h3, by omega⟩

/-- **BI5.**  Under the kinematic hypotheses of 262 `ContactRep`, `RegularChannels` is exactly the non-vanishing of
every channel form of `chanSet h` on the physical table (both directions, every `h`). -/
theorem regularChannels_iff (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (hcons : (∑ i ∈ Finset.Icc 1 h, k i) + P = 0) :
    DiskSource.RegularChannels B k P (h + 2) ↔
      ∀ c ∈ chanSet h,
        aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (chanForm c) ≠ 0 := by
  rw [← left_iff B k P h hsymm hnull hP hcons]
  constructor
  · intro hreg
    exact hreg.1
  · intro hleft
    exact And.intro hleft (regularChannels_right_of_left B k P h hleft)

/-- **BI5 (denominator form).** -/
theorem regularChannels_iff_den_ne_zero (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (hcons : (∑ i ∈ Finset.Icc 1 h, k i) + P = 0) :
    DiskSource.RegularChannels B k P (h + 2) ↔
      DiskPresentationDenominator143.presentationDen B k P (h + 2) *
        SourceDenominator.cden B ((List.range h).map fun i => k (i + 1)) ≠ 0 := by
  rw [den_eq_aeval_Dd B k P h hsymm hnull hP hcons, aeval_Dd_ne_zero_iff,
    regularChannels_iff B k P h hsymm hnull hP hcons]

end

/-! ## I. BI6: the denominator along an affine line of tables (pure power-series algebra) -/

section

variable {K : Type*} [Field K] [CharZero K]

theorem algebraMap_powerSeries (q : ℚ) :
    algebraMap ℚ (PowerSeries K) q = PowerSeries.C (algebraMap ℚ K q) := by
  have hf : algebraMap ℚ (PowerSeries K) = (PowerSeries.C).comp (algebraMap ℚ K) :=
    RingHom.ext_rat _ _
  exact RingHom.congr_fun hf q

theorem aeval_line_offEntry {h : ℕ} (x d : ConstrainedGramActual.StrictPair (Option (Fin h)) → K)
    (o o' : Option (Fin h)) :
    aeval (fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e))
        (ConstrainedGramActual.offEntry (K := ℚ) o o') =
      PowerSeries.C (aeval x (ConstrainedGramActual.offEntry (K := ℚ) o o')) +
        PowerSeries.X * PowerSeries.C (aeval d (ConstrainedGramActual.offEntry (K := ℚ) o o')) := by
  unfold ConstrainedGramActual.offEntry
  split_ifs <;> simp [aeval_X]

theorem aeval_line_add {h : ℕ} (x d : ConstrainedGramActual.StrictPair (Option (Fin h)) → K)
    (p p' : EndgameFrame262.MQ h)
    (hp : aeval (fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e)) p =
      PowerSeries.C (aeval x p) + PowerSeries.X * PowerSeries.C (aeval d p))
    (hp' : aeval (fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e)) p' =
      PowerSeries.C (aeval x p') + PowerSeries.X * PowerSeries.C (aeval d p')) :
    aeval (fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e)) (p + p') =
      PowerSeries.C (aeval x (p + p')) + PowerSeries.X * PowerSeries.C (aeval d (p + p')) := by
  simp only [map_add, hp, hp']
  ring

theorem aeval_line_C_mul {h : ℕ} (x d : ConstrainedGramActual.StrictPair (Option (Fin h)) → K)
    (a : ℚ) (p : EndgameFrame262.MQ h)
    (hp : aeval (fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e)) p =
      PowerSeries.C (aeval x p) + PowerSeries.X * PowerSeries.C (aeval d p)) :
    aeval (fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e)) (C a * p) =
      PowerSeries.C (aeval x (C a * p)) + PowerSeries.X * PowerSeries.C (aeval d (C a * p)) := by
  simp only [map_mul, aeval_C, hp, algebraMap_powerSeries]
  ring

theorem aeval_line_sum {h : ℕ} (x d : ConstrainedGramActual.StrictPair (Option (Fin h)) → K)
    {ι : Type*} (s : Finset ι) (f : ι → EndgameFrame262.MQ h)
    (hf : ∀ i ∈ s, aeval (fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e)) (f i) =
      PowerSeries.C (aeval x (f i)) + PowerSeries.X * PowerSeries.C (aeval d (f i))) :
    aeval (fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e)) (∑ i ∈ s, f i) =
      PowerSeries.C (aeval x (∑ i ∈ s, f i)) +
        PowerSeries.X * PowerSeries.C (aeval d (∑ i ∈ s, f i)) := by
  refine Finset.sum_induction f (fun P => aeval (fun e => PowerSeries.C (x e) +
      PowerSeries.X * PowerSeries.C (d e)) P = PowerSeries.C (aeval x P) +
        PowerSeries.X * PowerSeries.C (aeval d P)) (fun a b ha hb => aeval_line_add x d a b ha hb)
    ?_ hf
  simp

/-- Every channel form is affine along the line `x + X d` (it is linear in the table). -/
theorem aeval_line_chanForm {h : ℕ} (x d : ConstrainedGramActual.StrictPair (Option (Fin h)) → K)
    (c : Chan h) :
    aeval (fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e)) (chanForm c) =
      PowerSeries.C (aeval x (chanForm c)) + PowerSeries.X * PowerSeries.C (aeval d (chanForm c)) := by
  have hhard : ∀ T : Finset (Fin h),
      aeval (fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e))
          (chanForm (.hard T)) =
        PowerSeries.C (aeval x (chanForm (.hard T))) +
          PowerSeries.X * PowerSeries.C (aeval d (chanForm (.hard T))) := by
    intro T
    refine aeval_line_sum x d _ _ fun i _ => aeval_line_sum x d _ _ fun j _ => ?_
    exact aeval_line_C_mul x d _ _ (aeval_line_offEntry x d _ _)
  cases c with
  | hard T => exact hhard T
  | mixed J => exact aeval_line_C_mul x d _ _ (aeval_line_add x d _ _ (hhard J) (hhard Jᶜ))

/-- **BI6 (line form).**  On the affine line `e ↦ x e + X · d e` of tables, if the channel form of `c₀ ∈ chanSet h`
vanishes at `x` but not at `d`, and no other channel form of `chanSet h` vanishes at `x`, then `Dd h` has order
exactly `chanMult h c₀` in `X`. -/
theorem Dd_along_line {h : ℕ} (x d : ConstrainedGramActual.StrictPair (Option (Fin h)) → K)
    (c₀ : Chan h) (hc₀ : c₀ ∈ chanSet h) (hx : aeval x (chanForm c₀) = 0)
    (hd : aeval d (chanForm c₀) ≠ 0)
    (hoth : ∀ c ∈ chanSet h, c ≠ c₀ → aeval x (chanForm c) ≠ 0) :
    ∃ W : PowerSeries K,
      aeval (fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e)) (Dd h) =
          PowerSeries.X ^ chanMult h c₀ * W ∧
        PowerSeries.constantCoeff W ≠ 0 := by
  rw [Dd_eq_prod_pow, map_prod, ← Finset.mul_prod_erase _ _ hc₀]
  simp only [map_pow, aeval_line_chanForm, hx, map_zero, zero_add]
  refine ⟨PowerSeries.C (aeval d (chanForm c₀)) ^ chanMult h c₀ *
    ∏ c ∈ (chanSet h).erase c₀, (PowerSeries.C (aeval x (chanForm c)) +
      PowerSeries.X * PowerSeries.C (aeval d (chanForm c))) ^ chanMult h c, ?_, ?_⟩
  · rw [mul_pow]
    ring
  · rw [map_mul, map_pow, map_prod]
    simp only [map_pow, map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      zero_mul, add_zero]
    exact mul_ne_zero (pow_ne_zero _ hd) (Finset.prod_ne_zero_iff.mpr fun c hc =>
      pow_ne_zero _ (hoth c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)))

/-- **BI6 (255 path form).**  Along the literal 255/210 path through two conserved tables `x`, `d`
(`pathTable (gOf x) (gOf d) = x + X d`, 255 `realize`), the same order statement. -/
theorem Dd_along_path {h : ℕ} (x d : LinearDivisorCriterion255.OPair h → K)
    (hxr : ∀ o : Option (Fin h), eval x (LinearDivisorCriterion255.row (K := K) o) = 0)
    (hdr : ∀ o : Option (Fin h), eval d (LinearDivisorCriterion255.row (K := K) o) = 0)
    (c₀ : Chan h) (hc₀ : c₀ ∈ chanSet h) (hx : aeval x (chanForm c₀) = 0)
    (hd : aeval d (chanForm c₀) ≠ 0)
    (hoth : ∀ c ∈ chanSet h, c ≠ c₀ → aeval x (chanForm c) ≠ 0) :
    ∃ W : PowerSeries K,
      aeval (LinearDivisorCriterion255.pathTable (LinearDivisorCriterion255.gOf x)
          (LinearDivisorCriterion255.gOf d)) (Dd h) = PowerSeries.X ^ chanMult h c₀ * W ∧
        PowerSeries.constantCoeff W ≠ 0 := by
  have hline : LinearDivisorCriterion255.pathTable (LinearDivisorCriterion255.gOf x)
      (LinearDivisorCriterion255.gOf d) =
      fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e) :=
    funext (LinearDivisorCriterion255.realize x d hxr hdr).2.2.2
  rw [hline]
  exact Dd_along_line x d c₀ hc₀ hx hd hoth

end

/-! ## J. Glue for the consumers: linearity, images over `K`, and the two aliases -/

/-- Every channel form is a linear form (255 `lin_hardForm`/`lin_mixedForm` at `K = ℚ`). -/
theorem lin_chanForm {h : ℕ} (c : Chan h) :
    (chanForm c).totalDegree ≤ 1 ∧ MvPolynomial.constantCoeff (chanForm c) = 0 := by
  cases c with
  | hard T => exact LinearDivisorCriterion255.lin_hardForm (K := ℚ) T
  | mixed J => exact LinearDivisorCriterion255.lin_mixedForm (K := ℚ) J

/-- `J` and `Jᶜ` give the same mixed form (`chanSet h` only contains the side without label 1). -/
theorem chanForm_mixed_compl {h : ℕ} (J : Finset (Fin h)) :
    chanForm (.mixed Jᶜ) = chanForm (.mixed J) := by
  simp only [chanForm]
  rw [compl_compl, add_comm]

/-- The singleton alias: a singleton mixed form is half the complementary hard form, already in `MQ h`.  (Neither a
singleton mixed channel nor, for odd `h`, a hard channel of size `h − 1` is admissible.) -/
theorem chanForm_mixed_singleton {h : ℕ} (i : Fin h) :
    chanForm (.mixed {i}) = C (1 / 2 : ℚ) * chanForm (.hard ({i} : Finset (Fin h))ᶜ) := by
  simp only [chanForm, Finset.sum_singleton, ConstrainedGramActual.offEntry_self, mul_zero, zero_add]

section

variable {K : Type*} [Field K] [CharZero K]

/-- The image over `K` of a hard channel form is the 255 `hardForm` over `K`. -/
theorem map_chanForm_hard {h : ℕ} (T : Finset (Fin h)) :
    MvPolynomial.map (algebraMap ℚ K) (chanForm (.hard T)) =
      (LinearDivisorCriterion255.hardForm (K := K) T :
        MvPolynomial (ConstrainedGramActual.StrictPair (Option (Fin h))) K) := by
  simp only [chanForm, LinearDivisorCriterion255.hardForm, map_sum, map_mul, MvPolynomial.map_C,
    algebraMap_half]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← LinearDivisorCriterion255.map_offEntry (algebraMap ℚ K) (some i) (some j)]
  rfl

/-- The image over `K` of a mixed channel form is the 255 `mixedForm` over `K`. -/
theorem map_chanForm_mixed {h : ℕ} (J : Finset (Fin h)) :
    MvPolynomial.map (algebraMap ℚ K) (chanForm (.mixed J)) =
      (LinearDivisorCriterion255.mixedForm (K := K) J :
        MvPolynomial (ConstrainedGramActual.StrictPair (Option (Fin h))) K) := by
  have hJ := map_chanForm_hard (K := K) J
  have hJc := map_chanForm_hard (K := K) Jᶜ
  simp only [chanForm] at hJ hJc ⊢
  rw [map_mul, map_add, hJ, hJc, MvPolynomial.map_C, algebraMap_half]
  rfl

/-- Evaluation of a channel form is the 255 evaluation of its image over `K`. -/
theorem aeval_chanForm_eq_eval {h : ℕ} (x : ConstrainedGramActual.StrictPair (Option (Fin h)) → K)
    (c : Chan h) :
    aeval x (chanForm c) = eval x (MvPolynomial.map (algebraMap ℚ K) (chanForm c)) := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]

end

end

end YMEYM.DenominatorDictionary266
