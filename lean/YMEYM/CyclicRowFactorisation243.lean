import YMEYM.KLTRowDictionary241
import YMEYM.HardRowIdentities232
import YMEYM.ActualPeriodReconstruction137
import YMEYM.ActualCayleyPrimitive153
import YMEYM.CayleyShuffleReverse

/-!
# 243 — cyclic-block row factorisations (node H: 234's `CyclicLeadingRow` and `CyclicCutRow`)

Component 234 reduced node H (031 `hres`, `eq:gd-sewing`) at the cyclic block
`T₀ = cseg (stdWord n) c₀` to named row-level `Prop`s; 241 discharged N2(a). From the literal 029
rows `K1row`/`K3row`, the literal Cayley numerator and 234's Z-factorised lower configuration, under
the 229/233 endpoint hypotheses (plus 229's `Even n`), this file proves:

* **AC1** `cyclicLeadingRow_of_cut`: 234's `CyclicLeadingRow` on every contracted word of `T₀`
  (odd `|T₀| ≥ 3`, wrapping blocks included). Block not last: 232's one-sided block sum and 039
  `numer_reverse`; block last and anchored words: the Kleiss–Kuijf relation of the on-shell Cayley
  numerator, derived here from 153 `maskedNumer_primitive` and 137 `primitive_front_KK`;
* **AC2** `cyclicCutRow_of_cut_three`: 234's `CyclicCutRow` with `b = e3 s₀ a₁ a₂ a₃` on every
  contracted word of a **non-wrapping** block `T₀ = [a₁, a₂, a₃]`; `cyclicCutRow_of_cut_offLast`:
  `CyclicCutRow` for every odd `|T₀|` and every `b` on all non-wrapping words except the interior
  block-last ones (the exponent `E` of the upper and the lower column agree there).

For wrapping blocks `CyclicCutRow` is false for every `b` at generic kinematics (exact-rational
witness in the README); nothing is claimed for them. No 234 or 229 `Prop` is assumed. Theorem 1 of
the paper remains OPEN. Author-side development, not accepted. No paper statement is proved.
-/

set_option autoImplicit false

namespace YMEYM.CyclicRowFactorisation243

noncomputable section

open DiskKernelRows HardCutResidueFormula229 HardCutRowReduction234
open BraidedShuffleCoefficient102 (IsListShuffle)
open ChiralSoftRegular (atZero)
open HardChannelSimplePole223 (HardGenericExcept)

/-! ### A. Shuffles under `filterMap`, `flatMap`, relabelling and swapping -/

section

theorem isListShuffle_filterMap {α β : Type*} (f : α → Option β) {U V P : List α}
    (h : IsListShuffle U V P) :
    IsListShuffle (U.filterMap f) (V.filterMap f) (P.filterMap f) := by
  induction h with
  | nil => exact IsListShuffle.nil
  | takeLeft x _ ih =>
    rw [List.filterMap_cons, List.filterMap_cons]
    cases f x with
    | none => exact ih
    | some y => exact IsListShuffle.takeLeft y ih
  | takeRight x _ ih =>
    rw [List.filterMap_cons, List.filterMap_cons]
    cases f x with
    | none => exact ih
    | some y => exact IsListShuffle.takeRight y ih

theorem isListShuffle_append_left {α : Type*} (A : List α) {U V P : List α}
    (h : IsListShuffle U V P) : IsListShuffle (A ++ U) V (A ++ P) := by
  induction A with
  | nil => simpa using h
  | cons x A ih => exact IsListShuffle.takeLeft x ih

theorem isListShuffle_append_right {α : Type*} (A : List α) {U V P : List α}
    (h : IsListShuffle U V P) : IsListShuffle U (A ++ V) (A ++ P) := by
  induction A with
  | nil => simpa using h
  | cons x A ih => exact IsListShuffle.takeRight x ih

theorem isListShuffle_flatMap {α β : Type*} (g : α → List β) {U V P : List α}
    (h : IsListShuffle U V P) :
    IsListShuffle (U.flatMap g) (V.flatMap g) (P.flatMap g) := by
  induction h with
  | nil => exact IsListShuffle.nil
  | takeLeft x _ ih =>
    simpa only [List.flatMap_cons] using isListShuffle_append_left (g x) ih
  | takeRight x _ ih =>
    simpa only [List.flatMap_cons] using isListShuffle_append_right (g x) ih

theorem isListShuffle_symm {α : Type*} {U V P : List α} (h : IsListShuffle U V P) :
    IsListShuffle V U P := by
  induction h with
  | nil => exact IsListShuffle.nil
  | takeLeft x _ ih => exact IsListShuffle.takeRight x ih
  | takeRight x _ ih => exact IsListShuffle.takeLeft x ih

theorem isListShuffle_append_self {α : Type*} (U V : List α) : IsListShuffle U V (U ++ V) := by
  have hV : IsListShuffle [] V V := by
    induction V with
    | nil => exact IsListShuffle.nil
    | cons x V ih => exact IsListShuffle.takeRight x ih
  simpa using isListShuffle_append_left U hV

theorem mem_shuffles_iff {α : Type*} (U V P : List α) :
    P ∈ shuffles U V ↔ IsListShuffle U V P :=
  (ActualBGFolded126.listShuffle_iff_mem U V P).symm

/-- Shuffle membership is invariant under a relabelling injective on the letters involved. -/
theorem mem_shuffles_map_iff {f : ℕ → ℕ} {S U V P : List ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hU : ∀ x ∈ U, x ∈ S) (hV : ∀ x ∈ V, x ∈ S) (hP : ∀ x ∈ P, x ∈ S) :
    P.map f ∈ shuffles (U.map f) (V.map f) ↔ P ∈ shuffles U V := by
  rw [CayleyRowIdentity.shuffles_map]
  constructor
  · intro h
    obtain ⟨w, hw, hwP⟩ := List.mem_map.mp h
    have hwS : ∀ x ∈ w, x ∈ S := fun x hx => by
      have := (perm_of_mem_shuffles U V w hw).subset hx
      rcases List.mem_append.mp this with h' | h'
      · exact hU x h'
      · exact hV x h'
    rw [← map_eq_map_injOn f S hwS hP hf hwP]
    exact hw
  · intro h
    exact List.mem_map.mpr ⟨P, h, rfl⟩

end

/-! ### B. The marker map `lowerFun` and its inverse expansion -/

section

/-- The expansion of the marker `0` into an ordering `X` of the block (inverse of `lowerFun`). -/
def expd (X : List ℕ) (u : ℕ) : List ℕ := if u = 0 then X else [u]

theorem filterMap_lowerFun_of_disjoint {T l : List ℕ} (h : ∀ x ∈ l, x ∉ T) :
    l.filterMap (lowerFun T) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a ∉ T := h a List.mem_cons_self
    rw [List.filterMap_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp [lowerFun, ha]

theorem filterMap_lowerFun_nil {T l : List ℕ}
    (h : ∀ x ∈ l, x ∈ T ∧ ¬ ∀ v ∈ T, x ≤ v) : l.filterMap (lowerFun T) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  obtain ⟨h1, h2⟩ := h x hx
  simp [lowerFun, h1, h2]

/-- Every ordering of a block `T` (without repetitions) collapses to the single marker `0`. -/
theorem filterMap_lowerFun_perm {T σ : List ℕ} (hT : T.Nodup) (hTne : T ≠ []) (hσ : σ.Perm T) :
    σ.filterMap (lowerFun T) = [0] := by
  obtain ⟨m, hm, hmin⟩ := exists_min_mem hTne
  have hTm : T.Perm (m :: T.erase m) := List.perm_cons_erase hm
  have hrest : (T.erase m).filterMap (lowerFun T) = [] := by
    apply filterMap_lowerFun_nil
    intro x hx
    have hxT : x ∈ T := List.mem_of_mem_erase hx
    have hxm : x ≠ m := fun he => (hT.not_mem_erase) (he ▸ hx)
    refine ⟨hxT, fun hall => hxm (le_antisymm (hall m hm) (hmin x hxT))⟩
  have hmf : lowerFun T m = some 0 := by
    unfold lowerFun
    split_ifs
    rfl
  have h1 : (m :: T.erase m).filterMap (lowerFun T) = [0] := by
    rw [List.filterMap_cons, hmf, hrest]
  have h2 := (hσ.trans hTm).filterMap (lowerFun T)
  rw [h1] at h2
  exact List.perm_singleton.mp h2

theorem flatMap_expd_of_ne_zero (X : List ℕ) {l : List ℕ} (h : ∀ x ∈ l, x ≠ 0) :
    l.flatMap (expd X) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a ≠ 0 := h a List.mem_cons_self
    rw [List.flatMap_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp [expd, ha]

theorem flatMap_expd_marker (X : List ℕ) {A C : List ℕ} (hA : ∀ x ∈ A, x ≠ 0)
    (hC : ∀ x ∈ C, x ≠ 0) : (A ++ [0] ++ C).flatMap (expd X) = A ++ X ++ C := by
  rw [List.flatMap_append, List.flatMap_append, flatMap_expd_of_ne_zero X hA,
    flatMap_expd_of_ne_zero X hC]
  simp [expd]

theorem filterMap_lowerFun_block {T A X C : List ℕ} (hT : T.Nodup) (hTne : T ≠ [])
    (hX : X.Perm T) (hA : ∀ x ∈ A, x ∉ T) (hC : ∀ x ∈ C, x ∉ T) :
    (A ++ X ++ C).filterMap (lowerFun T) = A ++ [0] ++ C := by
  rw [List.filterMap_append, List.filterMap_append, filterMap_lowerFun_of_disjoint hA,
    filterMap_lowerFun_of_disjoint hC, filterMap_lowerFun_perm hT hTne hX]

/-- **Collapse lemma (block in the first chain).** -/
theorem collapse_left_iff {T A X C D L R : List ℕ} (hT : T.Nodup) (hTne : T ≠ [])
    (hX : X.Perm T) (hA : ∀ x ∈ A, x ∉ T ∧ x ≠ 0) (hC : ∀ x ∈ C, x ∉ T ∧ x ≠ 0)
    (hD : ∀ x ∈ D, x ∉ T ∧ x ≠ 0) (hL : ∀ x ∈ L, x ∉ T ∧ x ≠ 0)
    (hR : ∀ x ∈ R, x ∉ T ∧ x ≠ 0) :
    (∃ σ₀ : List ℕ, σ₀.Perm T ∧ L ++ σ₀ ++ R ∈ shuffles (A ++ X ++ C) D) ↔
      L ++ [0] ++ R ∈ shuffles (A ++ [0] ++ C) D := by
  constructor
  · rintro ⟨σ₀, hσ₀, h⟩
    have h' := isListShuffle_filterMap (lowerFun T) ((mem_shuffles_iff _ _ _).mp h)
    rw [filterMap_lowerFun_block hT hTne hσ₀ (fun x hx => (hL x hx).1) (fun x hx => (hR x hx).1),
      filterMap_lowerFun_block hT hTne hX (fun x hx => (hA x hx).1) (fun x hx => (hC x hx).1),
      filterMap_lowerFun_of_disjoint (fun x hx => (hD x hx).1)] at h'
    exact (mem_shuffles_iff _ _ _).mpr h'
  · intro h
    refine ⟨X, hX, ?_⟩
    have h' := isListShuffle_flatMap (expd X) ((mem_shuffles_iff _ _ _).mp h)
    rw [flatMap_expd_marker X (fun x hx => (hL x hx).2) (fun x hx => (hR x hx).2),
      flatMap_expd_marker X (fun x hx => (hA x hx).2) (fun x hx => (hC x hx).2),
      flatMap_expd_of_ne_zero X (fun x hx => (hD x hx).2)] at h'
    exact (mem_shuffles_iff _ _ _).mpr h'

/-- **Collapse lemma (block in the second chain).** -/
theorem collapse_right_iff {T A X C D L R : List ℕ} (hT : T.Nodup) (hTne : T ≠ [])
    (hX : X.Perm T) (hA : ∀ x ∈ A, x ∉ T ∧ x ≠ 0) (hC : ∀ x ∈ C, x ∉ T ∧ x ≠ 0)
    (hD : ∀ x ∈ D, x ∉ T ∧ x ≠ 0) (hL : ∀ x ∈ L, x ∉ T ∧ x ≠ 0)
    (hR : ∀ x ∈ R, x ∉ T ∧ x ≠ 0) :
    (∃ σ₀ : List ℕ, σ₀.Perm T ∧ L ++ σ₀ ++ R ∈ shuffles D (A ++ X ++ C)) ↔
      L ++ [0] ++ R ∈ shuffles D (A ++ [0] ++ C) := by
  have hsw : ∀ U V P : List ℕ, P ∈ shuffles U V ↔ P ∈ shuffles V U := fun U V P =>
    ⟨fun h => (mem_shuffles_iff _ _ _).mpr (isListShuffle_symm ((mem_shuffles_iff _ _ _).mp h)),
      fun h => (mem_shuffles_iff _ _ _).mpr (isListShuffle_symm ((mem_shuffles_iff _ _ _).mp h))⟩
  simp only [hsw D]
  exact collapse_left_iff hT hTne hX hA hC hD hL hR

theorem filter_not_mem_self {T' l : List ℕ} (h : ∀ x ∈ l, x ∉ T') :
    l.filter (fun x => !decide (x ∈ T')) = l :=
  List.filter_eq_self.mpr fun x hx => by simp [h x hx]

theorem filter_not_mem_nil {T' l : List ℕ} (h : ∀ x ∈ l, x ∈ T') :
    l.filter (fun x => !decide (x ∈ T')) = [] :=
  List.filter_eq_nil_iff.mpr fun x hx => by simp [h x hx]

/-- **Suffix-block support.** A block at the end of the word, with its letters forming the tails of
both chains. -/
theorem suffix_block_iff {T' A X D Y L : List ℕ} (hXY : ∀ σ ∈ shuffles X Y, σ.Perm T')
    (hX : ∀ x ∈ X, x ∈ T') (hY : ∀ x ∈ Y, x ∈ T') (hA : ∀ x ∈ A, x ∉ T')
    (hD : ∀ x ∈ D, x ∉ T') (hL : ∀ x ∈ L, x ∉ T') :
    (∃ σ₀ : List ℕ, σ₀.Perm T' ∧ L ++ σ₀ ++ [] ∈ shuffles (A ++ X) (D ++ Y)) ↔
      L ∈ shuffles A D := by
  constructor
  · rintro ⟨σ₀, hσ₀, h⟩
    have h' := CanonicalSuffixSupport139.mem_shuffles_filter (fun x => !decide (x ∈ T')) h
    have e1 : (L ++ σ₀ ++ []).filter (fun x => !decide (x ∈ T')) = L := by
      rw [List.append_nil, List.filter_append, filter_not_mem_self hL,
        filter_not_mem_nil (fun x hx => hσ₀.subset hx), List.append_nil]
    have e2 : (A ++ X).filter (fun x => !decide (x ∈ T')) = A := by
      rw [List.filter_append, filter_not_mem_self hA, filter_not_mem_nil hX, List.append_nil]
    have e3 : (D ++ Y).filter (fun x => !decide (x ∈ T')) = D := by
      rw [List.filter_append, filter_not_mem_self hD, filter_not_mem_nil hY, List.append_nil]
    rwa [e1, e2, e3] at h'
  · intro h
    refine ⟨X ++ Y, hXY _ ((mem_shuffles_iff _ _ _).mpr (isListShuffle_append_self X Y)), ?_⟩
    rw [List.append_nil]
    exact (mem_shuffles_iff _ _ _).mpr
      (CanonicalIntervalPhase133.shuffle_append ((mem_shuffles_iff _ _ _).mp h)
        (isListShuffle_append_self X Y))

/-- **Prefix-block support.** A block at the start of the word, with its letters forming the heads of
both chains. -/
theorem prefix_block_iff {T' X C Y E R : List ℕ} (hXY : ∀ σ ∈ shuffles X Y, σ.Perm T')
    (hX : ∀ x ∈ X, x ∈ T') (hY : ∀ x ∈ Y, x ∈ T') (hC : ∀ x ∈ C, x ∉ T')
    (hE : ∀ x ∈ E, x ∉ T') (hR : ∀ x ∈ R, x ∉ T') :
    (∃ σ₀ : List ℕ, σ₀.Perm T' ∧ [] ++ σ₀ ++ R ∈ shuffles (X ++ C) (Y ++ E)) ↔
      R ∈ shuffles C E := by
  constructor
  · rintro ⟨σ₀, hσ₀, h⟩
    have h' := CanonicalSuffixSupport139.mem_shuffles_filter (fun x => !decide (x ∈ T')) h
    have e1 : ([] ++ σ₀ ++ R).filter (fun x => !decide (x ∈ T')) = R := by
      rw [List.nil_append, List.filter_append, filter_not_mem_self hR,
        filter_not_mem_nil (fun x hx => hσ₀.subset hx), List.nil_append]
    have e2 : (X ++ C).filter (fun x => !decide (x ∈ T')) = C := by
      rw [List.filter_append, filter_not_mem_self hC, filter_not_mem_nil hX, List.nil_append]
    have e3 : (Y ++ E).filter (fun x => !decide (x ∈ T')) = E := by
      rw [List.filter_append, filter_not_mem_self hE, filter_not_mem_nil hY, List.nil_append]
    rwa [e1, e2, e3] at h'
  · intro h
    refine ⟨X ++ Y, hXY _ ((mem_shuffles_iff _ _ _).mpr (isListShuffle_append_self X Y)), ?_⟩
    rw [List.nil_append]
    exact (mem_shuffles_iff _ _ _).mpr
      (CanonicalIntervalPhase133.shuffle_append (isListShuffle_append_self X Y)
        ((mem_shuffles_iff _ _ _).mp h))

end

/-! ### C. Block sums with an arbitrary block weight; regrouping by the last letter -/

section

variable {K : Type*} [Field K]

open Classical in
/-- 232's `leadingBlockSum_eq` with the Cayley numerator replaced by an arbitrary weight `F` of the
block ordering (same proof, 232's `block_split`, `block_parts`, `sum_block`). -/
theorem leadingBlockSumF_eq (n : ℕ) (s : ℕ → ℕ → K) (F : List ℕ → K)
    (T : List ℕ) (hT : T.Nodup) (L R : List ℕ) (l : ℕ) :
    (T.permutations'.map fun σ => K1row n s (L ++ σ ++ R ++ [l]) * F σ).sum =
      if l ∈ hardLabels n ∧
          ∃ σ₀, σ₀.Perm T ∧ L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) then
        (eta n l : K) * q n s l *
          ((shuffles (HardRowIdentities232.lowerPart T l)
            (HardRowIdentities232.upperPart n T l)).map F).sum
      else 0 := by
  simp only [HardRowIdentities232.K1row_snoc, ite_mul, zero_mul]
  by_cases h : l ∈ hardLabels n ∧
      ∃ σ₀, σ₀.Perm T ∧ L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    obtain ⟨hl, σ₀, hσ₀, h₀⟩ := h
    simp only [hl, true_and]
    obtain ⟨U₀, U₁, U₂, V₀, V₁, V₂, hlo, hup, hL, hσ, hR⟩ := HardRowIdentities232.block_split h₀
    obtain ⟨hf1, hf2⟩ := HardRowIdentities232.block_parts (HardRowIdentities232.blocks_nodup n l)
      h₀ hσ₀ hlo hup hL hσ hR
    rw [HardRowIdentities232.sum_block hT (HardRowIdentities232.blocks_nodup n l) h₀ hσ₀ hlo hup
      hL hσ hR (fun σ => (eta n l : K) * q n s l * F σ), List.sum_map_mul_left,
      HardRowIdentities232.lowerPart, HardRowIdentities232.upperPart, hf1, hf2]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
    rw [ite_eq_right_iff]
    exact fun h' => absurd ⟨h'.1, σ, List.mem_permutations'.mp hσ, h'.2⟩ h

end

section

/-- **Regrouping the orderings of a block by their last letter.** -/
theorem sum_perms_last {M : Type*} [AddCommMonoid M] (T : List ℕ) (hT : T.Nodup) (hTne : T ≠ [])
    (g : List ℕ → M) :
    (T.permutations'.map g).sum =
      (T.map fun l => ((T.erase l).permutations'.map fun σ => g (σ ++ [l])).sum).sum := by
  rw [← List.sum_toFinset g (KLTRowDictionary241.perms_nodup hT), ← List.sum_toFinset _ hT,
    Finset.sum_congr rfl fun l _ => (List.sum_toFinset (fun σ => g (σ ++ [l]))
      (KLTRowDictionary241.perms_nodup (hT.erase l))).symm, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.2 ++ [x.1]) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rw [Finset.mem_sigma, List.mem_toFinset, List.mem_toFinset, List.mem_permutations'] at hx
    rw [List.mem_toFinset, List.mem_permutations']
    exact List.perm_append_singleton _ _ |>.trans ((hx.2.cons x.1).trans
      (List.perm_cons_erase hx.1).symm)
  · intro x _ y _ hxy
    obtain ⟨h1, h2⟩ := List.append_inj' hxy rfl
    simp only [List.cons.injEq, and_true] at h2
    exact Sigma.ext h2 (heq_of_eq h1)
  · intro σ hσ
    rw [List.mem_toFinset, List.mem_permutations'] at hσ
    have hne : σ ≠ [] := by
      rintro rfl
      exact hTne hσ.nil_eq.symm
    refine ⟨⟨σ.getLast hne, σ.dropLast⟩, ?_, List.dropLast_append_getLast hne⟩
    have hz : σ.getLast hne ∈ T := hσ.subset (List.getLast_mem hne)
    rw [Finset.mem_sigma, List.mem_toFinset, List.mem_toFinset, List.mem_permutations']
    refine ⟨hz, ?_⟩
    have h1 : (σ.getLast hne :: σ.dropLast).Perm (σ.getLast hne :: T.erase (σ.getLast hne)) := by
      have e := List.dropLast_append_getLast hne
      refine (List.perm_append_singleton _ _).symm.trans ?_
      rw [e]
      exact hσ.trans (List.perm_cons_erase hz)
    exact (List.perm_cons _).mp h1

end

/-! ### D. The Kleiss–Kuijf relation of the on-shell Cayley numerator (derived) -/

section

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- KK with the letter `a` moved to the front, from 137 `primitive_front_KK` applied to 153's
masked numerator (a primitive word function). -/
theorem kk_front (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (H : List ℕ)
    (hprim : DiskShufflePrimitive.Primitive (ActualCayleyPrimitive153.maskedNumer B k H))
    (U W : List ℕ) (a : ℕ) (hH : (U ++ [a] ++ W).Perm H) :
    ((shuffles U.reverse W).map fun P => CayleyTrees.numer B ((a :: P).map k)).sum =
      (-1 : K) ^ U.length * CayleyTrees.numer B ((U ++ [a] ++ W).map k) := by
  have h := ActualPeriodReconstruction137.primitive_front_KK
    (ActualCayleyPrimitive153.maskedNumer B k H) hprim U W a
  have hon : ∀ P ∈ shuffles U.reverse W, ActualCayleyPrimitive153.maskedNumer B k H (a :: P) =
      CayleyTrees.numer B ((a :: P).map k) := by
    intro P hP
    refine ActualCayleyPrimitive153.maskedNumer_on_support B k H _ ?_
    refine ((perm_of_mem_shuffles _ _ _ hP).cons a).trans ?_
    refine List.Perm.trans ?_ hH
    have e : U ++ [a] ++ W = U ++ a :: W := by simp
    rw [e]
    exact List.perm_middle.symm.trans ((List.reverse_perm U).append_right _)
  rw [List.map_congr_left hon, ActualCayleyPrimitive153.maskedNumer_on_support B k H _ hH] at h
  rw [h, ← mul_assoc, ← mul_pow]
  norm_num

omit [CharZero K] in
/-- KK with the letter `l` fixed last: `Σ_{σ ∈ Sh(U, W^T)} N(σ l) = (−1)^{|U|} N(U l W)`. -/
theorem kk_suffix (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (H : List ℕ)
    (hprim : DiskShufflePrimitive.Primitive (ActualCayleyPrimitive153.maskedNumer B k H))
    (U W : List ℕ) (l : ℕ) (hH : (U ++ [l] ++ W).Perm H) :
    ((shuffles U W.reverse).map fun σ => CayleyTrees.numer B ((σ ++ [l]).map k)).sum =
      (-1 : K) ^ U.length * CayleyTrees.numer B ((U ++ [l] ++ W).map k) := by
  have hrev : ∀ σ : List ℕ, CayleyTrees.numer B ((σ ++ [l]).map k) =
      CayleyTrees.numer B ((l :: σ.reverse).map k) := by
    intro σ
    rw [← CayleyShuffleReverse.numer_reverse B ((σ ++ [l]).map k), ← List.map_reverse,
      List.reverse_append]
    rfl
  simp only [hrev]
  rw [ActualPeriodReconstruction137.sum_shuffles_reverse U W.reverse
    (fun P => CayleyTrees.numer B ((l :: P).map k)), List.reverse_reverse]
  exact kk_front B k H hprim U W l hH

omit [CharZero K] in
/-- KK with the letter `a` fixed first: `Σ_{σ ∈ Sh(W, U^T)} N(a σ) = (−1)^{|U|} N(U a W)`. -/
theorem kk_anchor (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (H : List ℕ)
    (hprim : DiskShufflePrimitive.Primitive (ActualCayleyPrimitive153.maskedNumer B k H))
    (U W : List ℕ) (a : ℕ) (hH : (U ++ [a] ++ W).Perm H) :
    ((shuffles W U.reverse).map fun σ => CayleyTrees.numer B ((a :: σ).map k)).sum =
      (-1 : K) ^ U.length * CayleyTrees.numer B ((U ++ [a] ++ W).map k) := by
  rw [ActualPeriodReconstruction137.sum_shuffles_comm W U.reverse
    (fun σ => CayleyTrees.numer B ((a :: σ).map k))]
  exact kk_front B k H hprim U W a hH

end

/-! ### E. Endpoint dictionary: signs, frequencies, primitivity -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The 029 sign `η` only depends on the parity of `n + ℓ`; with an extra KK sign `(−1)^j`. -/
theorem eta_mul_sign {n l j n' l' : ℕ} (h : (n + l + j) % 2 = (n' + l') % 2) :
    (eta n l : K) * (-1 : K) ^ j = (eta n' l' : K) := by
  simp only [eta, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem eta_eq_of_mod {n l n' l' : ℕ} (h : (n + l) % 2 = (n' + l') % 2) :
    (eta n l : K) = (eta n' l' : K) := by
  have := eta_mul_sign (K := K) (j := 0) (by simpa using h)
  simpa using this

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem bilin_list_sum_left (B : LinearMap.BilinForm K (ι → K)) (l : List ℕ) (f : ℕ → ι → K)
    (y : ι → K) : B (l.map f).sum y = (l.map fun t => B (f t) y).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

omit [CharZero K] in
/-- The upper frequency `q_ℓ = s₀(ℓ, n − 1) = 2 B(k₀ ℓ, P/2)` at a hard label. -/
theorem q_s0_hard (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ n - 2) :
    DiskKernelRows.q n (s0 G q Q n) l =
      2 * Matrix.toBilin' G (k0 q Q n l) ((1 / 2 : K) • atZero Q) := by
  have hn : ¬ (1 ≤ n - 1 ∧ n - 1 ≤ n - 2) := by omega
  rw [HardRowIdentities232.k0_hard q Q h1 h2]
  simp only [DiskKernelRows.q, s0, DiskSource.mandelstam, DiskSource.endpointLegN, h1, h2,
    and_self, ↓reduceIte, hn, true_or]

omit [CharZero K] in
/-- The lower frequency at the lower label of a lower-word letter. -/
theorem q_sLow_relab (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {u : ℕ} (hu : u ∈ lowerWord n T) :
    DiskKernelRows.q (lowerN n T) (sLow G q Q n T) (relab n T u) =
      2 * Matrix.toBilin' G (if u = 0 then (T.map (k0 q Q n)).sum else k0 q Q n u)
        ((1 / 2 : K) • atZero Q) := by
  have hlen := lowerWord_length hT hTnd hTb
  have hidx := List.idxOf_lt_length_of_mem hu
  have hr := relab_of_mem hn4 hu
  have h1 : 1 ≤ relab n T u := by omega
  have h2 : relab n T u ≤ lowerN n T - 2 := by omega
  have hn : ¬ (1 ≤ lowerN n T - 1 ∧ lowerN n T - 1 ≤ lowerN n T - 2) := by omega
  rw [← kOfList_lowerLegs_relab q Q hn4 hu]
  simp only [DiskKernelRows.q, sLow, DiskSource.mandelstam, DiskSource.endpointLegN, h1, h2,
    and_self, ↓reduceIte, hn, true_or]

omit [CharZero K] in
/-- `q_low(relab u) = q_u` for a lower-word letter `u ≠ 0` (a hard label outside the block). -/
theorem q_low_eq (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {u : ℕ} (hu : u ∈ lowerWord n T) (hu0 : u ≠ 0) :
    DiskKernelRows.q (lowerN n T) (sLow G q Q n T) (relab n T u) =
      DiskKernelRows.q n (s0 G q Q n) u := by
  have hmem := (mem_lowerWord hT hTb).mp hu
  have hs : u ∈ DiskSource.stdWord n := by
    rcases hmem with h | h
    · exact absurd h hu0
    · exact h.1
  obtain ⟨h1, h2⟩ := mem_stdWord_iff.mp hs
  rw [q_sLow_relab G q Q hn4 hT hTnd hTb hu, q_s0_hard G q Q h1 h2]
  simp only [hu0, ↓reduceIte]

omit [CharZero K] in
/-- `q_low(relab 0) = Σ_{t ∈ T} q_t` (the contracted leg `K_T`). -/
theorem q_low_zero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    DiskKernelRows.q (lowerN n T) (sLow G q Q n T) (relab n T 0) =
      (T.map fun t => DiskKernelRows.q n (s0 G q Q n) t).sum := by
  have h0 : (0 : ℕ) ∈ lowerWord n T := (mem_lowerWord hT hTb).mpr (Or.inl rfl)
  rw [q_sLow_relab G q Q hn4 hT hTnd hTb h0]
  simp only [↓reduceIte]
  rw [bilin_list_sum_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [q_s0_hard G q Q (hTb t ht).1 (hTb t ht).2]

omit [CharZero K] in
theorem prop_map_k0 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) :
    CayleyTrees.prop (Matrix.toBilin' G) (T.map (k0 q Q n)) =
      Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum := rfl

/-- **Primitivity at the endpoint.** Under the 233 endpoint hypotheses the masked actual Cayley
numerator of the block is a primitive word function (153 `maskedNumer_primitive`). -/
theorem endpoint_primitive (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0) :
    DiskShufflePrimitive.Primitive
      (ActualCayleyPrimitive153.maskedNumer (Matrix.toBilin' G) (k0 q Q n) T) := by
  refine ActualCayleyPrimitive153.maskedNumer_primitive (Matrix.toBilin' G) (k0 q Q n) hsymm T
    hTnd hT3 (Nat.odd_iff.mp hTodd) (fun i hi => ?_) (by rw [prop_map_k0]; exact hTcut)
    (fun T' hT' h3 hlt ho => ?_)
  · rw [HardRowIdentities232.k0_hard q Q (hTb i hi).1 (hTb i hi).2]
    exact hKnull i (hTb i hi).1 (hTb i hi).2
  · have hb' : ∀ i ∈ T', 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hTb i (hT'.subset hi)
    rw [KLTCutAnnihilation233.map_k0_eq q Q n hb']
    refine KLTCutAnnihilation233.proper_odd_regular_of_hardExcept (Matrix.toBilin' G)
      (fun i => atZero (q i)) n T hTnd hTb hhard _ ?_ (by simpa using h3) (by simpa using hlt)
      (by simpa using ho)
    obtain ⟨l, hp, hs⟩ := hT'
    exact ⟨l.map _, hp.map _, hs.map _⟩

end

/-! ### F. Interval arithmetic and relabelling by an interval shift -/

section

theorem rangeFrom_append_eq {s x t y z : ℕ} (ht : t = s + x) (hz : z = x + y) :
    List.range' s x ++ List.range' t y = List.range' s z := by
  subst ht hz
  exact List.range'_append_1

/-- A map sending the interval `[t, t + N)` onto `[s, s + N)` in order is the shift. -/
theorem apply_of_map_rangeFrom {f : ℕ → ℕ} {t s N : ℕ}
    (h : (List.range' t N).map f = List.range' s N) {x : ℕ} (h1 : t ≤ x) (h2 : x < t + N) :
    f x = x - t + s := by
  have hi : x - t < ((List.range' t N).map f).length := by simp; omega
  have e := List.getElem_of_eq h hi
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul] at e
  rw [show t + (x - t) = x by omega] at e
  rw [e]
  omega

/-- The image of an interval under a map that is a shift on it. -/
theorem map_rangeFrom_shift {f : ℕ → ℕ} {c s k : ℕ}
    (h : ∀ x, c ≤ x → x < c + k → f x = x - c + s) :
    (List.range' c k).map f = List.range' s k := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    simp only [List.length_map, List.length_range'] at h1
    rw [h (c + i) (by omega) (by omega)]
    omega

theorem infix_rangeFrom {a M : ℕ} {X Y Z : List ℕ} (h : List.range' a M = X ++ Y ++ Z) :
    Y = List.range' (a + X.length) Y.length :=
  HardRowIdentities232.infix_of_rangeFrom h

theorem list_sum_const_mul {K : Type*} [Field K] (l : List ℕ) (f : ℕ → K) (c d : K) :
    (l.map fun x => c * f x * d).sum = d * (c * (l.map f).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Letters of a basis column are hard labels; those outside an embedded block avoid it. -/
theorem column_letters {n : ℕ} {L T R : List ℕ} (hc : L ++ T ++ R ∈ columns n) :
    (∀ x ∈ L ++ T ++ R, 2 ≤ x ∧ x ≤ n - 2) ∧ (∀ x ∈ L, x ∉ T) ∧ (∀ x ∈ R, x ∉ T) := by
  have hp : (L ++ T ++ R).Perm (hardLabels n) := List.mem_permutations'.mp hc
  have hnd : (L ++ T ++ R).Nodup := hp.nodup_iff.mpr List.nodup_range'
  have hnd1 := List.nodup_append.mp hnd
  have hnd2 := List.nodup_append.mp hnd1.1
  refine ⟨fun x hx => ?_, fun x hx hxT => hnd2.2.2 x hx x hxT rfl,
    fun x hx hxT => hnd1.2.2 x (List.mem_append_right L hxT) x hx rfl⟩
  have := hp.subset hx
  simp only [hardLabels, List.mem_range'_1] at this
  omega

/-- A hard label outside the block is a letter of the lower word. -/
theorem mem_lowerWord_of_hard {n : ℕ} {T : List ℕ} (hT : T ≠ [])
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ n - 2) (hx : x ∉ T) :
    x ∈ lowerWord n T :=
  (mem_lowerWord hT hTb).mpr (Or.inr ⟨mem_stdWord_iff.mpr ⟨h1, h2⟩, hx⟩)

/-- Shuffle membership transported by `relab` (injective on the lower word). -/
theorem relab_shuffles_iff {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) {U V P : List ℕ}
    (hU : ∀ x ∈ U, x ∈ lowerWord n T) (hV : ∀ x ∈ V, x ∈ lowerWord n T)
    (hP : ∀ x ∈ P, x ∈ lowerWord n T) :
    P.map (relab n T) ∈ shuffles (U.map (relab n T)) (V.map (relab n T)) ↔
      P ∈ shuffles U V :=
  mem_shuffles_map_iff (fun _ ha _ hb h => relab_injOn hn4 ha hb h) hU hV hP

theorem low_interior (n : ℕ) (T L R : List ℕ) :
    low n T (1 :: L, R ++ [n - 1]) = (L ++ 0 :: R).map (relab n T) := by
  have e : (1 :: L) ++ [0] ++ (R ++ [n - 1]) = 1 :: ((L ++ 0 :: R) ++ [n - 1]) := by simp
  show (((1 :: L) ++ [0] ++ (R ++ [n - 1])).map (relab n T)).tail.dropLast = _
  rw [e, List.map_cons, List.tail_cons, List.map_append, List.map_cons, List.map_nil,
    List.dropLast_concat]

theorem low_anchored (n : ℕ) (T R : List ℕ) :
    low n T ([], R ++ [n - 1]) = R.map (relab n T) := by
  have e : ([] : List ℕ) ++ [0] ++ (R ++ [n - 1]) = 0 :: (R ++ [n - 1]) := by simp
  show ((([] : List ℕ) ++ [0] ++ (R ++ [n - 1])).map (relab n T)).tail.dropLast = _
  rw [e, List.map_cons, List.tail_cons, List.map_append, List.map_cons, List.map_nil,
    List.dropLast_concat]

end

/-! ### G. The Z-factorised lower word of an interior interval block `T = [a, a + m)` -/

section

theorem interior_block_facts {n a m : ℕ} (ha : 2 ≤ a) (ham : a + m ≤ n - 1) (hm : 1 ≤ m) :
    List.range' a m ≠ [] ∧ (List.range' a m).Nodup ∧
      ∀ i ∈ List.range' a m, 1 ≤ i ∧ i ≤ n - 2 := by
  refine ⟨?_, List.nodup_range', fun i hi => ?_⟩
  · intro h
    have := congrArg List.length h
    simp only [List.length_range', List.length_nil] at this
    omega
  · rw [List.mem_range'_1] at hi
    omega

theorem stdWord_interior {n a m : ℕ} (ha : 1 ≤ a) (ham : a + m ≤ n - 1) :
    DiskSource.stdWord n =
      List.range' 1 (a - 1) ++ List.range' a m ++ List.range' (a + m) (n - 1 - a - m) := by
  rw [HardRowIdentities232.stdWord_eq_rangeFrom,
    rangeFrom_append_eq (s := 1) (x := a - 1) (t := a) (y := m) (z := a - 1 + m) (by omega) rfl,
    rangeFrom_append_eq (s := 1) (x := a - 1 + m) (t := a + m) (y := n - 1 - a - m) (z := n - 2)
      (by omega) (by omega)]

theorem lowerWord_interior {n a m : ℕ} (ha : 2 ≤ a) (ham : a + m ≤ n - 1) (hm : 1 ≤ m) :
    lowerWord n (List.range' a m) =
      List.range' 1 (a - 1) ++ [0] ++ List.range' (a + m) (n - 1 - a - m) := by
  obtain ⟨hne, hnd, -⟩ := interior_block_facts ha ham hm
  rw [lowerWord_eq_filterMap, stdWord_interior (by omega) ham, List.filterMap_append,
    List.filterMap_append,
    filterMap_lowerFun_of_disjoint (fun x hx => by
      simp only [List.mem_range'_1] at hx ⊢
      omega),
    filterMap_lowerFun_perm hnd hne (List.Perm.refl _),
    filterMap_lowerFun_of_disjoint (fun x hx => by
      simp only [List.mem_range'_1] at hx ⊢
      omega)]

theorem lowerN_rangeFrom (n a m : ℕ) : lowerN n (List.range' a m) = n - m + 1 := by
  simp [lowerN]

/-- `relab` on the lower word of an interior block: identity below the block, `0 ↦ a`, shift by
`m − 1` above it. -/
theorem relab_interior {n a m : ℕ} (hn4 : 4 ≤ n) (ha : 2 ≤ a) (ham : a + m ≤ n - 1)
    (hm : 1 ≤ m) :
    (∀ x, 1 ≤ x → x < a → relab n (List.range' a m) x = x) ∧
      relab n (List.range' a m) 0 = a ∧
      (∀ x, a + m ≤ x → x ≤ n - 2 → relab n (List.range' a m) x = x + 1 - m) := by
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  have hmap := lowerWord_map_relab hn4 hne hnd hTb
  rw [lowerWord_interior ha ham hm, HardRowIdentities232.stdWord_eq_rangeFrom,
    lowerN_rangeFrom, List.map_append, List.map_append] at hmap
  set f := relab n (List.range' a m)
  have hA := infix_rangeFrom (X := []) (Y := (List.range' 1 (a - 1)).map f)
    (Z := [0].map f ++ (List.range' (a + m) (n - 1 - a - m)).map f)
    (by rw [← hmap]; simp only [List.nil_append, List.append_assoc])
  have hB := infix_rangeFrom (X := (List.range' 1 (a - 1)).map f) (Y := [0].map f)
    (Z := (List.range' (a + m) (n - 1 - a - m)).map f) hmap.symm
  have hC := infix_rangeFrom (X := (List.range' 1 (a - 1)).map f ++ [0].map f)
    (Y := (List.range' (a + m) (n - 1 - a - m)).map f) (Z := [])
    (by rw [← hmap, List.append_nil])
  simp only [List.length_map, List.length_range', List.length_nil, List.length_append,
    List.map_cons, List.map_nil, List.length_cons, Nat.add_zero, Nat.zero_add] at hA hB hC
  refine ⟨fun x h1 h2 => ?_, ?_, fun x h1 h2 => ?_⟩
  · rw [apply_of_map_rangeFrom hA (x := x) (by omega) (by omega)]
    omega
  · simp only [List.range'_one, List.cons.injEq, and_true] at hB
    rw [hB]
    omega
  · rw [apply_of_map_rangeFrom hC (x := x) (by omega) (by omega)]
    omega

theorem filter_mem_self {T' l : List ℕ} (h : ∀ x ∈ l, x ∈ T') :
    l.filter (fun x => decide (x ∈ T')) = l :=
  List.filter_eq_self.mpr fun x hx => by simp [h x hx]

theorem filter_mem_nil {T' l : List ℕ} (h : ∀ x ∈ l, x ∉ T') :
    l.filter (fun x => decide (x ∈ T')) = [] :=
  List.filter_eq_nil_iff.mpr fun x hx => by simp [h x hx]

/-- Splitting the interval `[a, a + m)` at an interior letter `l`. -/
theorem interval_split {a m l : ℕ} (h1 : a ≤ l) (h2 : l < a + m) :
    List.range' a (l - a) ++ [l] ++ List.range' (l + 1) (a + m - 1 - l) = List.range' a m := by
  rw [List.append_assoc, List.singleton_append, ← List.range'_succ]
  exact rangeFrom_append_eq (by omega) (by omega)

theorem interval_erase {a m l : ℕ} (h1 : a ≤ l) (h2 : l < a + m) :
    (List.range' a m).erase l =
      List.range' a (l - a) ++ List.range' (l + 1) (a + m - 1 - l) := by
  rw [← interval_split h1 h2, List.append_assoc, List.singleton_append,
    List.erase_append_right _ (by simp only [List.mem_range'_1]; omega), List.erase_cons_head]

end

/-! ### H. Interior block, last letter of its column (the Kleiss–Kuijf case) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- **`CyclicLeadingRow` at an interior contracted word whose block ends the column.** The block
orderings are grouped by their last letter `l`; each group is `η_l q_l (−1)^{l−a} numer(T)` (KK), and
`Σ_l q_l` is the lower frequency of the contracted leg. -/
theorem leadingRow_interior_last (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn4 : 4 ≤ n) (ha : 2 ≤ a) (ham : a + m ≤ n - 1)
    (hmodd : Odd m)
    (hprim : DiskShufflePrimitive.Primitive
      (ActualCayleyPrimitive153.maskedNumer (Matrix.toBilin' G) (k0 q Q n) (List.range' a m)))
    {L : List ℕ} (hL : L ++ List.range' a m ++ [] ∈ columns n) :
    CyclicLeadingRow G q Q n (List.range' a m) (1 :: L, [] ++ [n - 1]) := by
  have hm : 1 ≤ m := hmodd.pos
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  obtain ⟨hrlo, hr0, hrhi⟩ := relab_interior hn4 ha ham hm
  obtain ⟨hcolb, hLT, -⟩ := column_letters hL
  have hN := lowerN_rangeFrom n a m
  have hLlow : ∀ x ∈ L, x ∈ lowerWord n (List.range' a m) := fun x hx => by
    have hb := hcolb x (by simp [hx])
    exact mem_lowerWord_of_hard hne hTb (by omega) hb.2 (hLT x hx)
  unfold CyclicLeadingRow
  have hsum := KLTRowDictionary241.sum_blockPerms_interior (n := n) (R := []) hnd hL
    (fun t τ => K1row n (s0 G q Q n) t *
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
  beta_reduce at hsum
  rw [hsum, sum_perms_last _ hnd hne]
  have key : ∀ l ∈ List.range' a m,
      (((List.range' a m).erase l).permutations'.map fun σ =>
        K1row n (s0 G q Q n) (L ++ (σ ++ [l]) ++ []) *
          CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n))).sum =
      if L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + m) (n - 1 - a - m)).reverse then
        (eta (lowerN n (List.range' a m)) a : K) * DiskKernelRows.q n (s0 G q Q n) l *
          CayleyTrees.numer (Matrix.toBilin' G) ((List.range' a m).map (k0 q Q n))
      else 0 := by
    intro l hl
    have hl' := List.mem_range'_1.mp hl
    have herase := interval_erase hl'.1 hl'.2
    have hmemE : ∀ x, x ∈ (List.range' a m).erase l ↔
        (a ≤ x ∧ x < l) ∨ (l + 1 ≤ x ∧ x < a + m) := by
      intro x
      rw [herase, List.mem_append, List.mem_range'_1, List.mem_range'_1]
      omega
    have hlo : lowerBlock l = List.range' 2 (a - 2) ++ List.range' a (l - a) :=
      (rangeFrom_append_eq (s := 2) (x := a - 2) (t := a) (y := l - a) (z := l - 2)
        (by omega) (by omega)).symm
    have hup : upperBlock n l = (List.range' (a + m) (n - 1 - a - m)).reverse ++
        (List.range' (l + 1) (a + m - 1 - l)).reverse := by
      rw [upperBlock, ← List.reverse_append,
        rangeFrom_append_eq (s := l + 1) (x := a + m - 1 - l) (t := a + m) (y := n - 1 - a - m)
          (z := n - 2 - l) (by omega) (by omega)]
    have hF := leadingBlockSumF_eq n (s0 G q Q n)
      (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n)))
      ((List.range' a m).erase l) (hnd.erase l) L [] l
    have e1 : (((List.range' a m).erase l).permutations'.map fun σ =>
        K1row n (s0 G q Q n) (L ++ (σ ++ [l]) ++ []) *
          CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n))) =
        (((List.range' a m).erase l).permutations'.map fun σ =>
          K1row n (s0 G q Q n) (L ++ σ ++ [] ++ [l]) *
            (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n))) σ) :=
      List.map_congr_left fun σ _ => by simp
    have hlp : HardRowIdentities232.lowerPart ((List.range' a m).erase l) l =
        List.range' a (l - a) := by
      rw [HardRowIdentities232.lowerPart, hlo, List.filter_append,
        filter_mem_nil (fun x hx => by
          rw [hmemE]
          rw [List.mem_range'_1] at hx
          omega),
        filter_mem_self (fun x hx => by
          rw [hmemE]
          rw [List.mem_range'_1] at hx
          omega), List.nil_append]
    have hupp : HardRowIdentities232.upperPart n ((List.range' a m).erase l) l =
        (List.range' (l + 1) (a + m - 1 - l)).reverse := by
      rw [HardRowIdentities232.upperPart, hup, List.filter_append,
        filter_mem_nil (fun x hx => by
          rw [hmemE]
          rw [List.mem_reverse, List.mem_range'_1] at hx
          omega),
        filter_mem_self (fun x hx => by
          rw [hmemE]
          rw [List.mem_reverse, List.mem_range'_1] at hx
          omega), List.nil_append]
    have hkk := kk_suffix (Matrix.toBilin' G) (k0 q Q n) (List.range' a m) hprim
      (List.range' a (l - a)) (List.range' (l + 1) (a + m - 1 - l)) l
      (by rw [interval_split hl'.1 hl'.2])
    rw [interval_split hl'.1 hl'.2, List.length_range'] at hkk
    have hcond : (l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ, σ₀.Perm ((List.range' a m).erase l) ∧
        L ++ σ₀ ++ [] ∈ shuffles (lowerBlock l) (upperBlock n l)) ↔
        L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + m) (n - 1 - a - m)).reverse := by
      have hlh : l ∈ hardLabels n := by
        simp only [hardLabels, List.mem_range'_1]
        omega
      rw [hlo, hup]
      simp only [hlh, true_and]
      refine suffix_block_iff ?_ ?_ ?_ ?_ ?_ ?_
      · intro σ hσ
        refine (perm_of_mem_shuffles _ _ _ hσ).trans ?_
        rw [herase]
        exact (List.reverse_perm _).append_left _
      · intro x hx
        rw [hmemE]
        rw [List.mem_range'_1] at hx
        omega
      · intro x hx
        rw [hmemE]
        rw [List.mem_reverse, List.mem_range'_1] at hx
        omega
      · intro x hx
        rw [hmemE]
        rw [List.mem_range'_1] at hx
        omega
      · intro x hx
        rw [hmemE]
        rw [List.mem_reverse, List.mem_range'_1] at hx
        omega
      · intro x hx hxE
        exact hLT x hx (List.mem_of_mem_erase hxE)
    rw [e1, hF, hlp, hupp, hkk]
    by_cases hC : L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + m) (n - 1 - a - m)).reverse
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr hC)), ite_eq_left_of_eq_true _ _ (eq_true hC)]
      have hs := eta_mul_sign (K := K) (n := n) (l := l) (j := l - a)
        (n' := lowerN n (List.range' a m)) (l' := a) (by
          rw [hN]
          obtain ⟨k, hk⟩ := hmodd
          omega)
      rw [← hs]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mp hC)), ite_eq_right_of_eq_false _ _ (eq_false hC)]
  rw [List.map_congr_left key, low_interior, List.map_append, List.map_cons, List.map_nil, hr0,
    HardRowIdentities232.K1row_snoc]
  have hq := q_low_zero G q Q hn4 hne hnd hTb
  rw [hr0] at hq
  rw [hq]
  have hcondL : (a ∈ hardLabels (lowerN n (List.range' a m)) ∧
      L.map (relab n (List.range' a m)) ∈ shuffles (lowerBlock a)
        (upperBlock (lowerN n (List.range' a m)) a)) ↔
      L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + m) (n - 1 - a - m)).reverse := by
    have hah : a ∈ hardLabels (lowerN n (List.range' a m)) := by
      rw [hN]
      simp only [hardLabels, List.mem_range'_1]
      omega
    have hlb : lowerBlock a = (List.range' 2 (a - 2)).map (relab n (List.range' a m)) :=
      (map_rangeFrom_shift fun x h1 h2 => by
        rw [hrlo x (by omega) (by omega)]
        omega).symm
    have hub : upperBlock (lowerN n (List.range' a m)) a =
        ((List.range' (a + m) (n - 1 - a - m)).reverse).map (relab n (List.range' a m)) := by
      rw [List.map_reverse, map_rangeFrom_shift (s := a + 1) fun x h1 h2 => by
        rw [hrhi x h1 (by omega)]
        omega, upperBlock, hN, show n - m + 1 - 2 - a = n - 1 - a - m by omega]
    rw [hlb, hub, relab_shuffles_iff hn4 (fun x hx => by
        rw [List.mem_range'_1] at hx
        exact mem_lowerWord_of_hard hne hTb (by omega) (by omega) (by
          rw [List.mem_range'_1]
          omega))
      (fun x hx => by
        rw [List.mem_reverse, List.mem_range'_1] at hx
        exact mem_lowerWord_of_hard hne hTb (by omega) (by omega) (by
          rw [List.mem_range'_1]
          omega)) hLlow]
    simp only [hah, true_and]
  by_cases hC : L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + m) (n - 1 - a - m)).reverse
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcondL.mpr hC))]
    simp only [hC, ↓reduceIte]
    exact list_sum_const_mul _ (fun l => DiskKernelRows.q n (s0 G q Q n) l) _ _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hcondL.mp hC))]
    simp [hC]

end

/-! ### I. Interior block followed by a letter `l` of its column (the one-sided case) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- **`CyclicLeadingRow` at an interior contracted word whose column ends with a letter `l` outside
the block.** The block lies in one chain of `l` (below `l`: increasing; above `l`: decreasing), 232's
block sum gives one term `η_l q_l numer(T)` (039 `numer_reverse` for the decreasing chain), and the
support condition is transported to the lower word by collapsing the block to the marker `0`. -/
theorem leadingRow_interior_notlast (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn4 : 4 ≤ n) (ha : 2 ≤ a) (ham : a + m ≤ n - 1)
    (hmodd : Odd m) {L R : List ℕ} {l : ℕ} (hL : L ++ List.range' a m ++ (R ++ [l]) ∈ columns n) :
    CyclicLeadingRow G q Q n (List.range' a m) (1 :: L, (R ++ [l]) ++ [n - 1]) := by
  have hm : 1 ≤ m := hmodd.pos
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  obtain ⟨hrlo, hr0, hrhi⟩ := relab_interior hn4 ha ham hm
  obtain ⟨hcolb, hLT, hRT⟩ := column_letters hL
  have hN := lowerN_rangeFrom n a m
  have hlT : l ∉ List.range' a m := hRT l (by simp)
  have hlb : 2 ≤ l ∧ l ≤ n - 2 := hcolb l (by simp)
  have hlw : ∀ x, (x = 0 ∨ (2 ≤ x ∧ x ≤ n - 2 ∧ x ∉ List.range' a m)) →
      x ∈ lowerWord n (List.range' a m) := by
    rintro x (rfl | ⟨h1, h2, h3⟩)
    · exact (mem_lowerWord hne hTb).mpr (Or.inl rfl)
    · exact mem_lowerWord_of_hard hne hTb (by omega) h2 h3
  have hLlow : ∀ x ∈ L, x ∈ lowerWord n (List.range' a m) := fun x hx =>
    hlw x (Or.inr ⟨(hcolb x (by simp [hx])).1, (hcolb x (by simp [hx])).2, hLT x hx⟩)
  have hRlow : ∀ x ∈ R, x ∈ lowerWord n (List.range' a m) := fun x hx =>
    hlw x (Or.inr ⟨(hcolb x (by simp [hx])).1, (hcolb x (by simp [hx])).2,
      hRT x (by simp [hx])⟩)
  have hMlow : ∀ x ∈ L ++ [0] ++ R, x ∈ lowerWord n (List.range' a m) := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact hLlow x hx
    · exact hlw 0 (Or.inl rfl)
    · exact hRlow x hx
  have hLR0 : ∀ x ∈ L, x ∉ List.range' a m ∧ x ≠ 0 := fun x hx =>
    ⟨hLT x hx, by have := (hcolb x (by simp [hx])).1; omega⟩
  have hRR0 : ∀ x ∈ R, x ∉ List.range' a m ∧ x ≠ 0 := fun x hx =>
    ⟨hRT x (by simp [hx]), by have := (hcolb x (by simp [hx])).1; omega⟩
  unfold CyclicLeadingRow
  have hsum := KLTRowDictionary241.sum_blockPerms_interior (n := n) (R := R ++ [l]) hnd hL
    (fun t τ => K1row n (s0 G q Q n) t *
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
  beta_reduce at hsum
  have e1 : ((List.range' a m).permutations'.map fun τ =>
      K1row n (s0 G q Q n) (L ++ τ ++ (R ++ [l])) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))) =
      ((List.range' a m).permutations'.map fun τ =>
        K1row n (s0 G q Q n) (L ++ τ ++ R ++ [l]) *
          (fun σ => CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n))) τ) :=
    List.map_congr_left fun τ _ => by simp
  rw [hsum, e1, leadingBlockSumF_eq n (s0 G q Q n)
      (fun σ => CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)))
      (List.range' a m) hnd L R l,
    low_interior, show L ++ 0 :: (R ++ [l]) = (L ++ [0] ++ R) ++ [l] by simp,
    List.map_append, List.map_cons, List.map_nil, HardRowIdentities232.K1row_snoc,
    q_low_eq G q Q hn4 hne hnd hTb (hlw l (Or.inr ⟨hlb.1, hlb.2, hlT⟩)) (by omega)]
  have hlh : l ∈ hardLabels n := by
    simp only [hardLabels, List.mem_range'_1]
    omega
  rcases (show l < a ∨ a + m ≤ l by rw [List.mem_range'_1] at hlT; omega) with hlt | hge
  · -- the block lies in the upper chain of `l` (decreasing order)
    have hrl : relab n (List.range' a m) l = l := hrlo l (by omega) hlt
    have hup : upperBlock n l = (List.range' (a + m) (n - 1 - a - m)).reverse ++
        (List.range' a m).reverse ++ (List.range' (l + 1) (a - l - 1)).reverse := by
      rw [upperBlock, ← List.reverse_append, ← List.reverse_append, ← List.append_assoc,
        rangeFrom_append_eq (s := l + 1) (x := a - l - 1) (t := a) (y := m) (z := a - l - 1 + m)
          (by omega) rfl,
        rangeFrom_append_eq (s := l + 1) (x := a - l - 1 + m) (t := a + m) (y := n - 1 - a - m)
          (z := n - 2 - l) (by omega) (by omega)]
    have hlp : HardRowIdentities232.lowerPart (List.range' a m) l = [] :=
      filter_mem_nil fun x hx => by
        rw [List.mem_range'_1]
        simp only [lowerBlock, List.mem_range'_1] at hx
        omega
    have hupp : HardRowIdentities232.upperPart n (List.range' a m) l = (List.range' a m).reverse := by
      rw [HardRowIdentities232.upperPart, hup, List.filter_append, List.filter_append,
        filter_mem_nil (fun x hx => by
          rw [List.mem_range'_1]
          rw [List.mem_reverse, List.mem_range'_1] at hx
          omega),
        filter_mem_self (fun x hx => List.mem_reverse.mp hx),
        filter_mem_nil (fun x hx => by
          rw [List.mem_range'_1]
          rw [List.mem_reverse, List.mem_range'_1] at hx
          omega), List.nil_append, List.append_nil]
    have hval : ((shuffles (HardRowIdentities232.lowerPart (List.range' a m) l)
        (HardRowIdentities232.upperPart n (List.range' a m) l)).map fun σ =>
          CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n))).sum =
        CayleyTrees.numer (Matrix.toBilin' G) ((List.range' a m).map (k0 q Q n)) := by
      simp only [hlp, hupp, shuffles_nil_left, List.map_singleton, List.sum_singleton,
        List.map_reverse, CayleyShuffleReverse.numer_reverse]
    have hcond : (l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ, σ₀.Perm (List.range' a m) ∧
        L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)) ↔
        (relab n (List.range' a m) l ∈ hardLabels (lowerN n (List.range' a m)) ∧
          (L ++ [0] ++ R).map (relab n (List.range' a m)) ∈
            shuffles (lowerBlock (relab n (List.range' a m) l))
              (upperBlock (lowerN n (List.range' a m)) (relab n (List.range' a m) l))) := by
      have hlh' : l ∈ hardLabels (lowerN n (List.range' a m)) := by
        rw [hN]
        simp only [hardLabels, List.mem_range'_1]
        omega
      have hlb' : lowerBlock l = (lowerBlock l).map (relab n (List.range' a m)) :=
        (map_rangeFrom_shift fun x h1 h2 => by
          rw [hrlo x (by omega) (by omega)]
          omega).symm
      have hub' : upperBlock (lowerN n (List.range' a m)) l =
          ((List.range' (a + m) (n - 1 - a - m)).reverse ++ [0] ++
            (List.range' (l + 1) (a - l - 1)).reverse).map (relab n (List.range' a m)) := by
        have e1 : (List.range' (a + m) (n - 1 - a - m)).map (relab n (List.range' a m)) =
            List.range' (a + 1) (n - 1 - a - m) :=
          map_rangeFrom_shift (fun x h1 h2 => by
            rw [hrhi x h1 (by omega)]
            omega)
        have e2 : (List.range' (l + 1) (a - l - 1)).map (relab n (List.range' a m)) =
            List.range' (l + 1) (a - l - 1) :=
          map_rangeFrom_shift (fun x h1 h2 => by
            rw [hrlo x (by omega) (by omega)]
            omega)
        rw [List.map_append, List.map_append, List.map_reverse, List.map_reverse, e1, e2,
          List.map_cons, List.map_nil, hr0, upperBlock, hN,
          show [a] = (List.range' a 1).reverse by simp, ← List.reverse_append,
          ← List.reverse_append, ← List.append_assoc,
          rangeFrom_append_eq (s := l + 1) (x := a - l - 1) (t := a) (y := 1) (z := a - l)
            (by omega) (by omega),
          rangeFrom_append_eq (s := l + 1) (x := a - l) (t := a + 1) (y := n - 1 - a - m)
            (z := n - m + 1 - 2 - l) (by omega) (by omega)]
      rw [hrl, hup]
      simp only [hlh, hlh', true_and]
      rw [collapse_right_iff hnd hne (List.reverse_perm _)
        (fun x hx => by
          rw [List.mem_reverse, List.mem_range'_1] at hx
          refine ⟨by rw [List.mem_range'_1]; omega, by omega⟩)
        (fun x hx => by
          rw [List.mem_reverse, List.mem_range'_1] at hx
          refine ⟨by rw [List.mem_range'_1]; omega, by omega⟩)
        (fun x hx => by
          simp only [lowerBlock, List.mem_range'_1] at hx
          refine ⟨by rw [List.mem_range'_1]; omega, by omega⟩) hLR0 hRR0]
      rw [hub']
      conv_rhs => rw [hlb']
      rw [relab_shuffles_iff hn4
        (fun x hx => by
          simp only [lowerBlock, List.mem_range'_1] at hx
          exact hlw x (Or.inr ⟨by omega, by omega, by rw [List.mem_range'_1]; omega⟩))
        (fun x hx => by
          simp only [List.mem_append, List.mem_reverse, List.mem_range'_1,
            List.mem_singleton] at hx
          rcases hx with (hx | rfl) | hx
          · exact hlw x (Or.inr ⟨by omega, by omega, by rw [List.mem_range'_1]; omega⟩)
          · exact hlw 0 (Or.inl rfl)
          · exact hlw x (Or.inr ⟨by omega, by omega, by rw [List.mem_range'_1]; omega⟩))
        hMlow]
    have heta : (eta n l : K) = (eta (lowerN n (List.range' a m)) (relab n (List.range' a m) l) : K) :=
      eta_eq_of_mod (by
        rw [hrl, hN]
        obtain ⟨k, hk⟩ := hmodd
        omega)
    by_cases hC : l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ, σ₀.Perm (List.range' a m) ∧
        L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hC),
        ite_eq_left_of_eq_true _ _ (eq_true (hcond.mp hC)), hval, heta]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hC),
        ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mpr hC)), mul_zero]
  · -- the block lies in the lower chain of `l` (increasing order)
    have hrl : relab n (List.range' a m) l = l + 1 - m := hrhi l hge hlb.2
    have hlo : lowerBlock l = List.range' 2 (a - 2) ++ List.range' a m ++
        List.range' (a + m) (l - a - m) := by
      show List.range' 2 (l - 2) = _
      rw [rangeFrom_append_eq (s := 2) (x := a - 2) (t := a) (y := m) (z := a - 2 + m)
          (by omega) rfl,
        rangeFrom_append_eq (s := 2) (x := a - 2 + m) (t := a + m) (y := l - a - m)
          (z := l - 2) (by omega) (by omega)]
    have hlp : HardRowIdentities232.lowerPart (List.range' a m) l = List.range' a m := by
      rw [HardRowIdentities232.lowerPart, hlo, List.filter_append, List.filter_append,
        filter_mem_nil (fun x hx => by
          rw [List.mem_range'_1]
          rw [List.mem_range'_1] at hx
          omega),
        filter_mem_self (fun x hx => hx),
        filter_mem_nil (fun x hx => by
          rw [List.mem_range'_1]
          rw [List.mem_range'_1] at hx
          omega), List.nil_append, List.append_nil]
    have hupp : HardRowIdentities232.upperPart n (List.range' a m) l = [] :=
      filter_mem_nil fun x hx => by
        rw [List.mem_range'_1]
        simp only [upperBlock, List.mem_reverse, List.mem_range'_1] at hx
        omega
    have hval : ((shuffles (HardRowIdentities232.lowerPart (List.range' a m) l)
        (HardRowIdentities232.upperPart n (List.range' a m) l)).map fun σ =>
          CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n))).sum =
        CayleyTrees.numer (Matrix.toBilin' G) ((List.range' a m).map (k0 q Q n)) := by
      simp only [hlp, hupp, shuffles_nil_right, List.map_singleton, List.sum_singleton]
    have hcond : (l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ, σ₀.Perm (List.range' a m) ∧
        L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)) ↔
        (relab n (List.range' a m) l ∈ hardLabels (lowerN n (List.range' a m)) ∧
          (L ++ [0] ++ R).map (relab n (List.range' a m)) ∈
            shuffles (lowerBlock (relab n (List.range' a m) l))
              (upperBlock (lowerN n (List.range' a m)) (relab n (List.range' a m) l))) := by
      have hlh' : l + 1 - m ∈ hardLabels (lowerN n (List.range' a m)) := by
        rw [hN]
        simp only [hardLabels, List.mem_range'_1]
        omega
      have hlb' : lowerBlock (l + 1 - m) = (List.range' 2 (a - 2) ++ [0] ++
          List.range' (a + m) (l - a - m)).map (relab n (List.range' a m)) := by
        have e1 : (List.range' 2 (a - 2)).map (relab n (List.range' a m)) =
            List.range' 2 (a - 2) :=
          map_rangeFrom_shift (fun x h1 h2 => by
            rw [hrlo x (by omega) (by omega)]
            omega)
        have e2 : (List.range' (a + m) (l - a - m)).map (relab n (List.range' a m)) =
            List.range' (a + 1) (l - a - m) :=
          map_rangeFrom_shift (fun x h1 h2 => by
            rw [hrhi x h1 (by omega)]
            omega)
        show List.range' 2 (l + 1 - m - 2) = _
        rw [List.map_append, List.map_append, e1, e2, List.map_cons, List.map_nil, hr0,
          show [a] = List.range' a 1 by simp,
          rangeFrom_append_eq (s := 2) (x := a - 2) (t := a) (y := 1) (z := a - 1)
            (by omega) (by omega),
          rangeFrom_append_eq (s := 2) (x := a - 1) (t := a + 1) (y := l - a - m)
            (z := l + 1 - m - 2) (by omega) (by omega)]
      have hub' : upperBlock (lowerN n (List.range' a m)) (l + 1 - m) =
          (upperBlock n l).map (relab n (List.range' a m)) := by
        have e3 : (List.range' (l + 1) (n - 2 - l)).map (relab n (List.range' a m)) =
            List.range' (l + 2 - m) (n - 2 - l) :=
          map_rangeFrom_shift (fun x h1 h2 => by
            rw [hrhi x (by omega) (by omega)]
            omega)
        rw [upperBlock, upperBlock, List.map_reverse, e3, hN,
          show l + 1 - m + 1 = l + 2 - m by omega,
          show n - m + 1 - 2 - (l + 1 - m) = n - 2 - l by omega]
      rw [hrl, hlo]
      simp only [hlh, hlh', true_and]
      rw [collapse_left_iff hnd hne (List.Perm.refl _)
        (fun x hx => by
          rw [List.mem_range'_1] at hx
          refine ⟨by rw [List.mem_range'_1]; omega, by omega⟩)
        (fun x hx => by
          rw [List.mem_range'_1] at hx
          refine ⟨by rw [List.mem_range'_1]; omega, by omega⟩)
        (fun x hx => by
          simp only [upperBlock, List.mem_reverse, List.mem_range'_1] at hx
          refine ⟨by rw [List.mem_range'_1]; omega, by omega⟩) hLR0 hRR0]
      rw [hlb', hub', relab_shuffles_iff hn4
        (fun x hx => by
          simp only [List.mem_append, List.mem_range'_1, List.mem_singleton] at hx
          rcases hx with (hx | rfl) | hx
          · exact hlw x (Or.inr ⟨by omega, by omega, by rw [List.mem_range'_1]; omega⟩)
          · exact hlw 0 (Or.inl rfl)
          · exact hlw x (Or.inr ⟨by omega, by omega, by rw [List.mem_range'_1]; omega⟩))
        (fun x hx => by
          simp only [upperBlock, List.mem_reverse, List.mem_range'_1] at hx
          exact hlw x (Or.inr ⟨by omega, by omega, by rw [List.mem_range'_1]; omega⟩))
        hMlow]
    have heta : (eta n l : K) = (eta (lowerN n (List.range' a m)) (relab n (List.range' a m) l) : K) :=
      eta_eq_of_mod (by
        rw [hrl, hN]
        obtain ⟨k, hk⟩ := hmodd
        omega)
    by_cases hC : l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ, σ₀.Perm (List.range' a m) ∧
        L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hC),
        ite_eq_left_of_eq_true _ _ (eq_true (hcond.mp hC)), hval, heta]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hC),
        ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mpr hC)), mul_zero]

end

/-! ### J. Anchored blocks `T = [n − 1 − u, n − 1) ++ 1 :: [2, 2 + v)` (`1 ∈ T`) -/

section

theorem anchored_mem {n u v x : ℕ} :
    x ∈ List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v ↔
      (n - 1 - u ≤ x ∧ x < n - 1 - u + u) ∨ x = 1 ∨ (2 ≤ x ∧ x < 2 + v) := by
  simp only [List.mem_append, List.mem_cons, List.mem_range'_1]

theorem anchored_block_facts {n u v : ℕ} (huv : u + v + 3 ≤ n) :
    List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v ≠ [] ∧
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).Nodup ∧
      (∀ i ∈ List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v, 1 ≤ i ∧ i ≤ n - 2) ∧
      1 ∈ List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v := by
  refine ⟨by simp, ?_, fun i hi => ?_, by simp⟩
  · rw [List.nodup_append]
    refine ⟨List.nodup_range', List.nodup_cons.mpr ⟨by simp [List.mem_range'_1],
      List.nodup_range'⟩, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_range'_1, List.mem_cons] at hx hy
    omega
  · rw [anchored_mem] at hi
    omega

theorem anchored_erase {n u v : ℕ} (huv : u + v + 3 ≤ n) :
    (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).erase 1 =
      List.range' (n - 1 - u) u ++ List.range' 2 v := by
  rw [List.erase_append_right _ (by simp only [List.mem_range'_1]; omega), List.erase_cons_head]

theorem lowerN_anchored {n u v : ℕ} (huv : u + v + 3 ≤ n) :
    lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) = n - u - v := by
  simp only [lowerN, List.length_append, List.length_cons, List.length_range']
  omega

/-- The Z-factorised lower word of an anchored block: the marker first, then the letters strictly
between the two arcs of the block. -/
theorem lowerWord_anchored {n u v : ℕ} (hn4 : 4 ≤ n) (huv : u + v + 3 ≤ n) :
    lowerWord n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) =
      0 :: List.range' (v + 2) (n - 3 - u - v) := by
  obtain ⟨-, -, hTb, h1⟩ := anchored_block_facts huv
  rw [lowerWord_eq_cons (by omega) hTb, lowHead_of_mem h1,
    filterMap_lowerFun_of_one_mem h1 (fun x hx => by
      simp only [hardLabels, List.mem_range'_1] at hx
      omega)]
  have hsplit : hardLabels n = List.range' 2 v ++ List.range' (v + 2) (n - 3 - u - v) ++
      List.range' (n - 1 - u) u := by
    rw [hardLabels, rangeFrom_append_eq (s := 2) (x := v) (t := v + 2) (y := n - 3 - u - v)
        (z := n - 3 - u) (by omega) (by omega),
      rangeFrom_append_eq (s := 2) (x := n - 3 - u) (t := n - 1 - u) (y := u) (z := n - 3)
        (by omega) (by omega)]
  rw [hsplit, List.filter_append, List.filter_append,
    filter_not_mem_nil (fun x hx => by
      rw [anchored_mem]
      rw [List.mem_range'_1] at hx
      omega),
    filter_not_mem_self (fun x hx => by
      rw [anchored_mem]
      rw [List.mem_range'_1] at hx
      omega),
    filter_not_mem_nil (fun x hx => by
      rw [anchored_mem]
      rw [List.mem_range'_1] at hx
      omega),
    List.nil_append, List.append_nil]

/-- `relab` on the lower word of an anchored block: `0 ↦ 1`, shift by `v` between the arcs. -/
theorem relab_anchored {n u v : ℕ} (hn4 : 4 ≤ n) (huv : u + v + 3 ≤ n) :
    relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) 0 = 1 ∧
      ∀ x, v + 2 ≤ x → x ≤ n - 2 - u →
        relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) x = x - v := by
  obtain ⟨hne, hnd, hTb, -⟩ := anchored_block_facts huv
  have hmap := lowerWord_map_relab hn4 hne hnd hTb
  rw [lowerWord_anchored hn4 huv, HardRowIdentities232.stdWord_eq_rangeFrom, lowerN_anchored huv,
    List.map_cons, show n - u - v - 2 = n - 3 - u - v + 1 by omega, List.range'_succ] at hmap
  simp only [List.cons.injEq] at hmap
  obtain ⟨h0, hrest⟩ := hmap
  refine ⟨h0, fun x h1 h2 => ?_⟩
  rw [apply_of_map_rangeFrom hrest (x := x) h1 (by omega)]
  omega

end

/-! ### K. `CyclicLeadingRow` at an anchored contracted word (the anchored Kleiss–Kuijf case) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- **`CyclicLeadingRow` at an anchored contracted word** (`1 ∈ T`, `c = ([], R ++ [ℓ, n − 1])`).
The block `1 :: τ` opens the column; the letters of `T ∖ {1}` below `ℓ` form the increasing arc
`[2, 2 + v)`, those above `ℓ` the decreasing arc `[n − 1 − u, n − 1)`. 232's block sum gives
`η_ℓ q_ℓ Σ_{σ ∈ Sh(V, U^T)} numer(1 σ)`, which is `(−1)^u numer(T)` by KK (fixed first letter `1`). -/
theorem leadingRow_anchored (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n u v : ℕ} (hn4 : 4 ≤ n) (huv : u + v + 3 ≤ n)
    (hprim : DiskShufflePrimitive.Primitive
      (ActualCayleyPrimitive153.maskedNumer (Matrix.toBilin' G) (k0 q Q n)
        (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)))
    {R : List ℕ} {l : ℕ}
    (hR : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).erase 1 ++ (R ++ [l]) ∈
      columns n) :
    CyclicLeadingRow G q Q n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)
      ([], (R ++ [l]) ++ [n - 1]) := by
  obtain ⟨hne, hnd, hTb, h1T⟩ := anchored_block_facts (n := n) (u := u) (v := v) huv
  obtain ⟨hr0, hrx⟩ := relab_anchored (n := n) (u := u) (v := v) hn4 huv
  have hN := lowerN_anchored (n := n) (u := u) (v := v) huv
  have herase := anchored_erase (n := n) (u := u) (v := v) huv
  have hLW := lowerWord_anchored (n := n) (u := u) (v := v) hn4 huv
  have hR' : [] ++ (List.range' (n - 1 - u) u ++ List.range' 2 v) ++ (R ++ [l]) ∈ columns n := by
    rw [List.nil_append, ← herase]
    exact hR
  obtain ⟨hcolb, -, hRT⟩ := column_letters hR'
  have hRrange : ∀ x ∈ R ++ [l], v + 2 ≤ x ∧ x ≤ n - 2 - u := by
    intro x hx
    have hb := hcolb x (List.mem_append_right _ hx)
    have hn := hRT x hx
    simp only [List.mem_append, List.mem_range'_1, not_or] at hn
    omega
  obtain ⟨hl1, hl2⟩ := hRrange l (by simp)
  have hndUV : (List.range' (n - 1 - u) u ++ List.range' 2 v).Nodup := by
    rw [← herase]
    exact hnd.erase 1
  set T := List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v with hTdef
  have hlw : ∀ x, v + 2 ≤ x → x ≤ n - 2 - u → x ∈ lowerWord n T := by
    intro x h1 h2
    rw [hLW, List.mem_cons, List.mem_range'_1]
    omega
  unfold CyclicLeadingRow
  have hsum := KLTRowDictionary241.sum_blockPerms_anchored (n := n) (R := R ++ [l]) hnd h1T hR
    (fun t τ => K1row n (s0 G q Q n) t *
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
  beta_reduce at hsum
  rw [herase] at hsum
  have e1 : ((List.range' (n - 1 - u) u ++ List.range' 2 v).permutations'.map fun τ =>
      K1row n (s0 G q Q n) (τ ++ (R ++ [l])) *
        CayleyTrees.numer (Matrix.toBilin' G) ((1 :: τ).map (k0 q Q n))) =
      ((List.range' (n - 1 - u) u ++ List.range' 2 v).permutations'.map fun τ =>
        K1row n (s0 G q Q n) ([] ++ τ ++ R ++ [l]) *
          (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n))) τ) :=
    List.map_congr_left fun τ _ => by simp
  rw [hsum, e1, leadingBlockSumF_eq n (s0 G q Q n)
      (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n)))
      _ hndUV [] R l,
    low_anchored,
    show (R ++ [l]).map (relab n T) = R.map (relab n T) ++ [relab n T l] by simp,
    HardRowIdentities232.K1row_snoc,
    q_low_eq G q Q hn4 hne hnd hTb (hlw l hl1 hl2) (by omega)]
  have hlo : lowerBlock l = List.range' 2 v ++ List.range' (v + 2) (l - 2 - v) := by
    show List.range' 2 (l - 2) = _
    rw [rangeFrom_append_eq (s := 2) (x := v) (t := v + 2) (y := l - 2 - v) (z := l - 2)
      (by omega) (by omega)]
  have hup : upperBlock n l = (List.range' (n - 1 - u) u).reverse ++
      (List.range' (l + 1) (n - 2 - u - l)).reverse := by
    rw [upperBlock, ← List.reverse_append,
      rangeFrom_append_eq (s := l + 1) (x := n - 2 - u - l) (t := n - 1 - u) (y := u)
        (z := n - 2 - l) (by omega) (by omega)]
  have hlp : HardRowIdentities232.lowerPart (List.range' (n - 1 - u) u ++ List.range' 2 v) l =
      List.range' 2 v := by
    rw [HardRowIdentities232.lowerPart, hlo, List.filter_append,
      filter_mem_self (fun x hx => List.mem_append_right _ hx),
      filter_mem_nil (fun x hx => by
        rw [List.mem_range'_1] at hx
        simp only [List.mem_append, List.mem_range'_1]
        omega), List.append_nil]
  have hupp : HardRowIdentities232.upperPart n
      (List.range' (n - 1 - u) u ++ List.range' 2 v) l = (List.range' (n - 1 - u) u).reverse := by
    rw [HardRowIdentities232.upperPart, hup, List.filter_append,
      filter_mem_self (fun x hx => List.mem_append_left _ (List.mem_reverse.mp hx)),
      filter_mem_nil (fun x hx => by
        rw [List.mem_reverse, List.mem_range'_1] at hx
        simp only [List.mem_append, List.mem_range'_1]
        omega), List.append_nil]
  have hTeq : List.range' (n - 1 - u) u ++ [1] ++ List.range' 2 v = T := by
    rw [hTdef]
    simp
  have hkk := kk_anchor (Matrix.toBilin' G) (k0 q Q n) T hprim (List.range' (n - 1 - u) u)
    (List.range' 2 v) 1 (by rw [hTeq])
  rw [hTeq, List.length_range'] at hkk
  have hval : ((shuffles (HardRowIdentities232.lowerPart
      (List.range' (n - 1 - u) u ++ List.range' 2 v) l)
      (HardRowIdentities232.upperPart n (List.range' (n - 1 - u) u ++ List.range' 2 v) l)).map
        fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n))).sum =
      (-1 : K) ^ u * CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) := by
    rw [hlp, hupp, hkk]
  have hcond : (l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ,
      σ₀.Perm (List.range' (n - 1 - u) u ++ List.range' 2 v) ∧
        [] ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)) ↔
      (relab n T l ∈ hardLabels (lowerN n T) ∧
        R.map (relab n T) ∈ shuffles (lowerBlock (relab n T l))
          (upperBlock (lowerN n T) (relab n T l))) := by
    have hlh : l ∈ hardLabels n := by
      simp only [hardLabels, List.mem_range'_1]
      omega
    have hlh' : l - v ∈ hardLabels (lowerN n T) := by
      rw [hN]
      simp only [hardLabels, List.mem_range'_1]
      omega
    have hlb' : lowerBlock (l - v) = (List.range' (v + 2) (l - 2 - v)).map (relab n T) := by
      rw [map_rangeFrom_shift (s := 2) fun x h1 h2 => by
        rw [hrx x h1 (by omega)]
        omega]
      show List.range' 2 (l - v - 2) = _
      rw [show l - v - 2 = l - 2 - v by omega]
    have hub' : upperBlock (lowerN n T) (l - v) =
        ((List.range' (l + 1) (n - 2 - u - l)).reverse).map (relab n T) := by
      rw [List.map_reverse, map_rangeFrom_shift (s := l + 1 - v) fun x h1 h2 => by
          rw [hrx x (by omega) (by omega)]
          omega,
        upperBlock, hN, show l - v + 1 = l + 1 - v by omega,
        show n - u - v - 2 - (l - v) = n - 2 - u - l by omega]
    have hRlow : ∀ x ∈ R, x ∈ lowerWord n T := fun x hx => by
      obtain ⟨h1, h2⟩ := hRrange x (List.mem_append_left _ hx)
      exact hlw x h1 h2
    rw [hrx l hl1 hl2, hlo, hup, hlb', hub', relab_shuffles_iff hn4
      (fun x hx => by
        rw [List.mem_range'_1] at hx
        exact hlw x (by omega) (by omega))
      (fun x hx => by
        rw [List.mem_reverse, List.mem_range'_1] at hx
        exact hlw x (by omega) (by omega)) hRlow]
    simp only [hlh, hlh', true_and]
    refine prefix_block_iff ?_ ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      exact (perm_of_mem_shuffles _ _ _ hσ).trans
        (List.perm_append_comm.trans ((List.reverse_perm _).append_right _))
    · exact fun x hx => List.mem_append_right _ hx
    · exact fun x hx => List.mem_append_left _ (List.mem_reverse.mp hx)
    · intro x hx
      rw [List.mem_range'_1] at hx
      simp only [List.mem_append, List.mem_range'_1]
      omega
    · intro x hx
      rw [List.mem_reverse, List.mem_range'_1] at hx
      simp only [List.mem_append, List.mem_range'_1]
      omega
    · exact fun x hx => hRT x (List.mem_append_left _ hx)
  have heta : (eta n l : K) * (-1 : K) ^ u = (eta (lowerN n T) (relab n T l) : K) :=
    eta_mul_sign (by
      rw [hrx l hl1 hl2, hN]
      omega)
  by_cases hC : l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ,
      σ₀.Perm (List.range' (n - 1 - u) u ++ List.range' 2 v) ∧
        [] ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hC),
      ite_eq_left_of_eq_true _ _ (eq_true (hcond.mp hC)), hval, ← heta]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hC),
      ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mpr hC)), mul_zero]

end

/-! ### L. The cyclic block `T₀ = cseg (stdWord n) c₀` and the headline (AC1) -/

section

theorem rangeFrom_one_cons {w : ℕ} (hw : 1 ≤ w) : List.range' 1 w = 1 :: List.range' 2 (w - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact List.range'_succ

/-- **Shape of an odd cyclic block for even `n`.** `cseg (stdWord n) c₀` of odd length is either an
interior interval `[a, a + m)` (`2 ≤ a`, `a + m ≤ n − 1`) or an anchored block
`[n − 1 − u, n − 1) ++ 1 :: [2, 2 + v)` with `u + v + 4 ≤ n` (in particular `|T₀| ≤ n − 3`). -/
theorem cseg_shape {n : ℕ} (c₀ : ℕ × ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hTodd : Odd (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length) :
    (∃ a m : ℕ, 2 ≤ a ∧ a + m ≤ n - 1 ∧
        SourceDenominator.cseg (DiskSource.stdWord n) c₀ = List.range' a m) ∨
      (∃ u v : ℕ, u + v + 4 ≤ n ∧
        SourceDenominator.cseg (DiskSource.stdWord n) c₀ =
          List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) := by
  have hlenW : (DiskSource.stdWord n).length = n - 2 := length_stdWord n
  have hrot := List.rotate_mod (DiskSource.stdWord n) c₀.1
  rw [hlenW] at hrot
  have hseg : SourceDenominator.cseg (DiskSource.stdWord n) c₀ =
      SourceDenominator.cseg (DiskSource.stdWord n) (c₀.1 % (n - 2), c₀.2) := by
    simp only [SourceDenominator.cseg]
    rw [hrot]
  have hlen : (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length = min c₀.2 (n - 2) := by
    rw [SourceDenominator.cseg, List.length_take, List.length_rotate, hlenW]
  have hj : c₀.1 % (n - 2) < n - 2 := Nat.mod_lt _ (by omega)
  rw [hlen] at hTodd
  have hm : c₀.2 < n - 2 := by
    by_contra h
    rw [min_eq_right (by omega)] at hTodd
    obtain ⟨k, hk⟩ := hTodd
    obtain ⟨r, hr⟩ := hn
    omega
  have hm1 : 1 ≤ c₀.2 := by
    obtain ⟨k, hk⟩ := hTodd
    rw [min_eq_left (by omega)] at hk
    omega
  rw [hseg]
  generalize c₀.1 % (n - 2) = j at hj ⊢
  generalize c₀.2 = m at hm hm1 ⊢
  by_cases hjm : j + m ≤ n - 2
  · rw [HardRowIdentities232.cseg_std_linear n j m hjm]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · refine Or.inr ⟨0, m - 1, by omega, ?_⟩
      rw [Nat.add_zero, rangeFrom_one_cons hm1, Nat.sub_zero, List.range'_zero, List.nil_append]
    · exact Or.inl ⟨1 + j, m, by omega, by omega, rfl⟩
  · rw [HardRowIdentities232.cseg_std_wrap n j m (by omega) (by omega) (by omega)]
    refine Or.inr ⟨n - 2 - j, m - (n - 2 - j) - 1, by omega, ?_⟩
    rw [show n - 1 - (n - 2 - j) = 1 + j by omega, rangeFrom_one_cons (w := m - (n - 2 - j)) (by omega)]

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AC1: 234's `CyclicLeadingRow` on every contracted word of the cyclic block.** For even `n`,
the cyclic block `T₀ = cseg (stdWord n) c₀` of odd length `≥ 3`, and the 229/233 endpoint
hypotheses (symmetric form, null hard legs, `HardGenericExcept` off `T₀`, the cut `K_{T₀}² = 0`),
`Σ_σ K₁(col c σ) numer(σ) = numer(T₀) K₁_low(low c)` for every `c ∈ cwords n T₀` — interior
(non-wrapping, `1 ∉ T₀`) and anchored (`1 ∈ T₀`, including the wrapping segments). -/
theorem cyclicLeadingRow_of_cut (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hTodd : Odd (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hT3 : 3 ≤ (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum = 0) :
    ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      CyclicLeadingRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) c := by
  intro c hc
  rcases cseg_shape c₀ hn hn4 hTodd with ⟨a, m, ha, ham, hT⟩ | ⟨u, v, huv, hT⟩
  · rw [hT] at hc hTodd hT3 hhard hTcut ⊢
    rw [List.length_range'] at hTodd hT3
    obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham (by omega)
    have hprim := endpoint_primitive G q Q n (List.range' a m) hnd hTb
      (by rw [List.length_range']; exact hTodd) (by rw [List.length_range']; exact hT3)
      hsymm hKnull hhard hTcut
    rcases KLTRowDictionary241.cwords_cases hn4 hne hTb hc with ⟨-, L, R, rfl, hL⟩ | ⟨h1, -⟩
    · rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
      · exact leadingRow_interior_last G q Q hn4 ha ham hTodd hprim hL
      · rw [List.concat_eq_append] at hL ⊢
        exact leadingRow_interior_notlast G q Q hn4 ha ham hTodd hL
    · rw [List.mem_range'_1] at h1
      omega
  · rw [hT] at hc hTodd hT3 hhard hTcut ⊢
    obtain ⟨hne, hnd, hTb, h1T⟩ := anchored_block_facts (n := n) (u := u) (v := v) (by omega)
    have hprim := endpoint_primitive G q Q n _ hnd hTb hTodd hT3 hsymm hKnull hhard hTcut
    rcases KLTRowDictionary241.cwords_cases hn4 hne hTb hc with ⟨h1, -⟩ | ⟨-, R, rfl, hR⟩
    · exact absurd h1T h1
    · rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
      · exfalso
        have hl := (List.mem_permutations'.mp hR).length_eq
        rw [anchored_erase (n := n) (u := u) (v := v) (by omega), List.append_nil, List.length_append, List.length_range',
          List.length_range', hardLabels, List.length_range'] at hl
        omega
      · rw [List.concat_eq_append] at hR ⊢
        exact leadingRow_anchored G q Q hn4 (by omega) hprim hR

end

/-! ### M. Inversion sums of words; 133's Θ sum on a column; collapse of a contiguous block -/

section

variable {K : Type*} [Field K]

/-- **Inversion sum** of a word: `Σ_{x before y, y < x} s y x` (auxiliary function). -/
def invSum (s : ℕ → ℕ → K) : List ℕ → K
  | [] => 0
  | x :: r => (r.map fun y => if y < x then s y x else 0).sum + invSum s r

/-- Cross inversions between a word `A` and a later word `C` (auxiliary function). -/
def crossInv (s : ℕ → ℕ → K) (A C : List ℕ) : K :=
  (A.map fun x => (C.map fun y => if y < x then s y x else 0).sum).sum

theorem invSum_cons (s : ℕ → ℕ → K) (x : ℕ) (r : List ℕ) :
    invSum s (x :: r) = (r.map fun y => if y < x then s y x else 0).sum + invSum s r := rfl

theorem crossInv_append_left (s : ℕ → ℕ → K) (A B C : List ℕ) :
    crossInv s (A ++ B) C = crossInv s A C + crossInv s B C := by
  simp only [crossInv, List.map_append, List.sum_append]

theorem crossInv_append_right (s : ℕ → ℕ → K) (A C D : List ℕ) :
    crossInv s A (C ++ D) = crossInv s A C + crossInv s A D := by
  simp only [crossInv, List.map_append, List.sum_append, List.sum_map_add]

theorem invSum_append (s : ℕ → ℕ → K) (A C : List ℕ) :
    invSum s (A ++ C) = invSum s A + invSum s C + crossInv s A C := by
  induction A with
  | nil => simp [invSum, crossInv]
  | cons x A ih =>
    rw [List.cons_append, invSum_cons, invSum_cons, ih, List.map_append, List.sum_append]
    simp only [crossInv, List.map_cons, List.sum_cons]
    ring

theorem sum_comm_lists (A C : List ℕ) (g : ℕ → ℕ → K) :
    (A.map fun x => (C.map fun y => g x y).sum).sum =
      (C.map fun y => (A.map fun x => g x y).sum).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]
    simp only [List.map_cons, List.sum_cons]

/-- An order-preserving relabelling that transports the table preserves the inversion sum. -/
theorem invSum_map {s s' : ℕ → ℕ → K} {f : ℕ → ℕ} {A : List ℕ}
    (hord : ∀ x ∈ A, ∀ y ∈ A, (f y < f x ↔ y < x))
    (hs : ∀ x ∈ A, ∀ y ∈ A, s' (f y) (f x) = s y x) :
    invSum s' (A.map f) = invSum s A := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [List.map_cons, invSum_cons, invSum_cons, List.map_map,
      ih (fun a ha b hb => hord a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        (fun a ha b hb => hs a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    simp only [Function.comp_apply, hord x List.mem_cons_self y (List.mem_cons_of_mem _ hy),
      hs x List.mem_cons_self y (List.mem_cons_of_mem _ hy)]

theorem crossInv_map {s s' : ℕ → ℕ → K} {f : ℕ → ℕ} {A C : List ℕ}
    (hord : ∀ x ∈ A, ∀ y ∈ C, (f y < f x ↔ y < x))
    (hs : ∀ x ∈ A, ∀ y ∈ C, s' (f y) (f x) = s y x) :
    crossInv s' (A.map f) (C.map f) = crossInv s A C := by
  unfold crossInv
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  rw [Function.comp_apply, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
  simp only [Function.comp_apply, hord x hx y hy, hs x hx y hy]

/-- An increasing word has no inversions. -/
theorem invSum_of_increasing (s : ℕ → ℕ → K) {A : List ℕ} (hA : A.Pairwise (· < ·)) :
    invSum s A = 0 := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [List.pairwise_cons] at hA
    rw [invSum_cons, ih hA.2, add_zero]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact ite_eq_right (show ¬ y < x by have := hA.1 y hy; omega)

theorem bilin_map_sum_left {W : Type*} [AddCommGroup W] [Module K W]
    (B : LinearMap.BilinForm K W) (A : List ℕ) (k : ℕ → W) (v : W) :
    B (A.map k).sum v = (A.map fun y => B (k y) v).sum := by
  induction A with
  | nil => simp
  | cons a A ih => simp [ih]

/-- A decreasing word of null vectors: the inversion sum of `s = 2 B` is `B(Σ, Σ)`. -/
theorem invSum_of_decreasing {W : Type*} [AddCommGroup W] [Module K W]
    (B : LinearMap.BilinForm K W) (hsymm : ∀ v w, B v w = B w v) (k : ℕ → W)
    (s : ℕ → ℕ → K) {A : List ℕ} (hA : A.Pairwise (· > ·))
    (hs : ∀ x ∈ A, ∀ y ∈ A, s y x = 2 * B (k y) (k x))
    (hnull : ∀ x ∈ A, B (k x) (k x) = 0) :
    invSum s A = B (A.map k).sum (A.map k).sum := by
  induction A with
  | nil => simp [invSum]
  | cons x A ih =>
    rw [List.pairwise_cons] at hA
    rw [invSum_cons, ih hA.2 (fun a ha b hb => hs a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)) (fun a ha => hnull a (List.mem_cons_of_mem _ ha)),
      List.map_cons, List.sum_cons]
    have hrow : (A.map fun y => if y < x then s y x else 0).sum =
        2 * B (A.map k).sum (k x) := by
      rw [bilin_map_sum_left, ← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun y hy => by
        rw [ite_eq_left (hA.1 y hy), hs x List.mem_cons_self y (List.mem_cons_of_mem _ hy)])
    rw [hrow]
    simp only [map_add, LinearMap.add_apply]
    rw [hnull x List.mem_cons_self, hsymm (k x) (A.map k).sum]
    ring

theorem pos_cons_self (x : ℕ) (r : List ℕ) : pos (x :: r) x = 1 := by
  simp [pos]

theorem pos_cons_of_ne {x y : ℕ} (r : List ℕ) (h : x ≠ y) : pos (x :: r) y = pos r y + 1 := by
  simp [pos, h]

theorem one_le_pos (r : List ℕ) (y : ℕ) : 1 ≤ pos r y := by
  simp [pos]

theorem theta_cast_of_le {z : ℤ} (h : z ≤ 0) : (theta z : K) = 0 := by
  simp [theta, not_lt.mpr h]

theorem theta_cast_of_pos {z : ℤ} (h : 0 < z) : (theta z : K) = 1 := by
  simp [theta, h]

theorem flatMap_pairs_sum (S U : List ℕ) (G : ℕ → ℕ → K) :
    ((S.flatMap fun i => (U.filter fun j => decide (i < j)).map fun j => (i, j)).map
        fun p => G p.1 p.2).sum =
      (S.map fun i => (U.map fun j => if i < j then G i j else 0).sum).sum := by
  induction S with
  | nil => simp
  | cons i S ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, List.map_map, Function.comp_def, HardRowIdentities232.sum_map_ite_filter]

/-- The double sum over a label list `S` of the Θ terms of the column `w`. -/
theorem dsum_perm (w : List ℕ) (s : ℕ → ℕ → K) {S S' : List ℕ} (h : S.Perm S') :
    (S.map fun i => (S.map fun j => if i < j then
        (theta ((pos w i : ℤ) - (pos w j : ℤ)) : K) * s i j else 0).sum).sum =
      (S'.map fun i => (S'.map fun j => if i < j then
        (theta ((pos w i : ℤ) - (pos w j : ℤ)) : K) * s i j else 0).sum).sum := by
  rw [(h.map _).sum_eq]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  exact (h.map _).sum_eq

theorem dsum_self (s : ℕ → ℕ → K) : ∀ w : List ℕ, w.Nodup →
    (w.map fun i => (w.map fun j => if i < j then
        (theta ((pos w i : ℤ) - (pos w j : ℤ)) : K) * s i j else 0).sum).sum = invSum s w
  | [], _ => rfl
  | x :: r, hnd => by
    have hx : x ∉ r := (List.nodup_cons.mp hnd).1
    have ih := dsum_self s r (List.nodup_cons.mp hnd).2
    have hne : ∀ y ∈ r, x ≠ y := fun y hy h => hx (h ▸ hy)
    have hrow : (r.map fun j => if x < j then
        (theta ((pos (x :: r) x : ℤ) - (pos (x :: r) j : ℤ)) : K) * s x j else 0).sum = 0 := by
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      rw [pos_cons_self, pos_cons_of_ne r (hne j hj), theta_cast_of_le, zero_mul, ite_self]
      push_cast
      omega
    have hcol : ∀ i ∈ r, (if i < x then
        (theta ((pos (x :: r) i : ℤ) - (pos (x :: r) x : ℤ)) : K) * s i x else 0) =
          if i < x then s i x else 0 := by
      intro i hi
      have h1 := one_le_pos r i
      rw [pos_cons_self, pos_cons_of_ne r (hne i hi), theta_cast_of_pos, one_mul]
      push_cast
      omega
    have hin : ∀ i ∈ r, (r.map fun j => if i < j then
        (theta ((pos (x :: r) i : ℤ) - (pos (x :: r) j : ℤ)) : K) * s i j else 0) =
        (r.map fun j => if i < j then
          (theta ((pos r i : ℤ) - (pos r j : ℤ)) : K) * s i j else 0) := by
      intro i hi
      refine List.map_congr_left fun j hj => ?_
      rw [pos_cons_of_ne r (hne i hi), pos_cons_of_ne r (hne j hj)]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
    rw [invSum_cons, ← ih]
    simp only [List.map_cons, List.sum_cons, lt_irrefl, ↓reduceIte, hrow, zero_add]
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    rw [hcol i hi, hin i hi]

/-- **133's Θ sum of a column is its inversion sum.** -/
theorem thetaSum_eq_invSum (n : ℕ) (s : ℕ → ℕ → K) (w : List ℕ)
    (hw : w.Perm (hardLabels n)) :
    CanonicalIntervalPhase133.thetaSum n s w = invSum s w := by
  unfold CanonicalIntervalPhase133.thetaSum hardPairs
  rw [flatMap_pairs_sum (hardLabels n) (hardLabels n)
      (fun i j => (theta ((pos w i : ℤ) - (pos w j : ℤ)) : K) * s i j),
    dsum_perm w s hw.symm]
  exact dsum_self s w (hw.nodup_iff.mpr List.nodup_range')

/-- **Collapse of a contiguous block.** Relabelling the letters outside the block `ρ ~ T` in order
and replacing the block by one marker `0` (with the summed table) removes exactly the internal
inversions of `ρ`. -/
theorem invSum_collapse (s s' : ℕ → ℕ → K) (f : ℕ → ℕ) {T L ρ R : List ℕ} (hρ : ρ.Perm T)
    (hord : ∀ x ∈ L ++ R, ∀ y ∈ L ++ R, (f y < f x ↔ y < x))
    (hs : ∀ x ∈ L ++ R, ∀ y ∈ L ++ R, s' (f y) (f x) = s y x)
    (hside : ∀ x ∈ L ++ R,
      ((∀ t ∈ T, x < t) ∧ f x < f 0) ∨ ((∀ t ∈ T, t < x) ∧ f 0 < f x))
    (hs0 : ∀ x ∈ L ++ R, s' (f 0) (f x) = (T.map fun t => s t x).sum ∧
      s' (f x) (f 0) = (T.map fun t => s x t).sum) :
    invSum s (L ++ ρ ++ R) = invSum s' ((L ++ [0] ++ R).map f) + invSum s ρ := by
  have hL : ∀ x ∈ L, x ∈ L ++ R := fun x hx => List.mem_append_left _ hx
  have hR : ∀ x ∈ R, x ∈ L ++ R := fun x hx => List.mem_append_right _ hx
  rw [invSum_append, invSum_append, crossInv_append_left, List.map_append, List.map_append,
    invSum_append, invSum_append, crossInv_append_left,
    invSum_map (fun x hx y hy => hord x (hL x hx) y (hL y hy))
      (fun x hx y hy => hs x (hL x hx) y (hL y hy)),
    invSum_map (fun x hx y hy => hord x (hR x hx) y (hR y hy))
      (fun x hx y hy => hs x (hR x hx) y (hR y hy)),
    crossInv_map (fun x hx y hy => hord x (hL x hx) y (hR y hy))
      (fun x hx y hy => hs x (hL x hx) y (hR y hy))]
  have hLρ : crossInv s' (L.map f) ([0].map f) = crossInv s L ρ := by
    unfold crossInv
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    rw [Function.comp_apply, (hρ.map _).sum_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rcases hside x (hL x hx) with ⟨hlt, hf⟩ | ⟨hgt, hf⟩
    · rw [ite_eq_right (show ¬ f 0 < f x by omega)]
      exact (List.sum_eq_zero fun z hz => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
        exact ite_eq_right (show ¬ t < x by have := hlt t ht; omega)).symm
    · rw [ite_eq_left hf, (hs0 x (hL x hx)).1]
      exact congrArg List.sum (List.map_congr_left fun t ht => by rw [ite_eq_left (hgt t ht)])
  have hρR : crossInv s' ([0].map f) (R.map f) = crossInv s ρ R := by
    unfold crossInv
    rw [sum_comm_lists ρ R]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    rw [Function.comp_apply, (hρ.map _).sum_eq]
    rcases hside y (hR y hy) with ⟨hlt, hf⟩ | ⟨hgt, hf⟩
    · rw [ite_eq_left hf, (hs0 y (hR y hy)).2]
      exact congrArg List.sum (List.map_congr_left fun t ht => by rw [ite_eq_left (hlt t ht)])
    · rw [ite_eq_right (show ¬ f y < f 0 by omega)]
      exact (List.sum_eq_zero fun z hz => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
        exact ite_eq_right (show ¬ y < t by have := hgt t ht; omega)).symm
  have h0 : invSum s' ([0].map f) = 0 := by simp [invSum]
  rw [hLρ, hρR, h0]
  ring

end

/-! ### N. Support conditions of the contracted words (extracted from H, I, K for reuse) -/

section

/-- The chain of `ℓ` containing an interior block that is followed by `ℓ` in its column: the
upper (decreasing) chain if `ℓ < a`, the lower (increasing) chain if `a + m ≤ ℓ`. -/
theorem interior_notlast_parts {n a m : ℕ} (ha : 2 ≤ a) (ham : a + m ≤ n - 1) {L R : List ℕ}
    {l : ℕ} (hL : L ++ List.range' a m ++ (R ++ [l]) ∈ columns n) :
    l ∈ hardLabels n ∧
      ((l < a ∧ HardRowIdentities232.lowerPart (List.range' a m) l = [] ∧
          HardRowIdentities232.upperPart n (List.range' a m) l = (List.range' a m).reverse) ∨
        (a + m ≤ l ∧ HardRowIdentities232.lowerPart (List.range' a m) l = List.range' a m ∧
          HardRowIdentities232.upperPart n (List.range' a m) l = [])) := by
  obtain ⟨hcolb, -, hRT⟩ := column_letters hL
  have hlT : l ∉ List.range' a m := hRT l (by simp)
  have hlb : 2 ≤ l ∧ l ≤ n - 2 := hcolb l (by simp)
  refine ⟨by simp only [hardLabels, List.mem_range'_1]; omega, ?_⟩
  rcases (show l < a ∨ a + m ≤ l by rw [List.mem_range'_1] at hlT; omega) with hlt | hge
  · -- upper chain
    have hup : upperBlock n l = (List.range' (a + m) (n - 1 - a - m)).reverse ++
        (List.range' a m).reverse ++ (List.range' (l + 1) (a - l - 1)).reverse := by
      rw [upperBlock, ← List.reverse_append, ← List.reverse_append, ← List.append_assoc,
        rangeFrom_append_eq (s := l + 1) (x := a - l - 1) (t := a) (y := m) (z := a - l - 1 + m)
          (by omega) rfl,
        rangeFrom_append_eq (s := l + 1) (x := a - l - 1 + m) (t := a + m) (y := n - 1 - a - m)
          (z := n - 2 - l) (by omega) (by omega)]
    have hlp : HardRowIdentities232.lowerPart (List.range' a m) l = [] :=
      filter_mem_nil fun x hx => by
        rw [List.mem_range'_1]
        simp only [lowerBlock, List.mem_range'_1] at hx
        omega
    have hupp : HardRowIdentities232.upperPart n (List.range' a m) l = (List.range' a m).reverse := by
      rw [HardRowIdentities232.upperPart, hup, List.filter_append, List.filter_append,
        filter_mem_nil (fun x hx => by
          rw [List.mem_range'_1]
          rw [List.mem_reverse, List.mem_range'_1] at hx
          omega),
        filter_mem_self (fun x hx => List.mem_reverse.mp hx),
        filter_mem_nil (fun x hx => by
          rw [List.mem_range'_1]
          rw [List.mem_reverse, List.mem_range'_1] at hx
          omega), List.nil_append, List.append_nil]
    exact Or.inl ⟨hlt, hlp, hupp⟩
  · -- lower chain
    have hlo : lowerBlock l = List.range' 2 (a - 2) ++ List.range' a m ++
        List.range' (a + m) (l - a - m) := by
      show List.range' 2 (l - 2) = _
      rw [rangeFrom_append_eq (s := 2) (x := a - 2) (t := a) (y := m) (z := a - 2 + m)
          (by omega) rfl,
        rangeFrom_append_eq (s := 2) (x := a - 2 + m) (t := a + m) (y := l - a - m)
          (z := l - 2) (by omega) (by omega)]
    have hlp : HardRowIdentities232.lowerPart (List.range' a m) l = List.range' a m := by
      rw [HardRowIdentities232.lowerPart, hlo, List.filter_append, List.filter_append,
        filter_mem_nil (fun x hx => by
          rw [List.mem_range'_1]
          rw [List.mem_range'_1] at hx
          omega),
        filter_mem_self (fun x hx => hx),
        filter_mem_nil (fun x hx => by
          rw [List.mem_range'_1]
          rw [List.mem_range'_1] at hx
          omega), List.nil_append, List.append_nil]
    have hupp : HardRowIdentities232.upperPart n (List.range' a m) l = [] :=
      filter_mem_nil fun x hx => by
        rw [List.mem_range'_1]
        simp only [upperBlock, List.mem_reverse, List.mem_range'_1] at hx
        omega
    exact Or.inr ⟨hge, hlp, hupp⟩

/-- Support of an interior contracted word whose column ends with a letter `ℓ ∉ T`: upper form
⇔ lower form (extracted from `leadingRow_interior_notlast`). -/
theorem interior_notlast_cond {n a m : ℕ} (hn4 : 4 ≤ n) (ha : 2 ≤ a) (ham : a + m ≤ n - 1)
    (hm : 1 ≤ m) {L R : List ℕ} {l : ℕ} (hL : L ++ List.range' a m ++ (R ++ [l]) ∈ columns n) :
    (l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ, σ₀.Perm (List.range' a m) ∧
        L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)) ↔
      (relab n (List.range' a m) l ∈ hardLabels (lowerN n (List.range' a m)) ∧
        (L ++ [0] ++ R).map (relab n (List.range' a m)) ∈
          shuffles (lowerBlock (relab n (List.range' a m) l))
            (upperBlock (lowerN n (List.range' a m)) (relab n (List.range' a m) l))) := by
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  obtain ⟨hrlo, hr0, hrhi⟩ := relab_interior hn4 ha ham hm
  obtain ⟨hcolb, hLT, hRT⟩ := column_letters hL
  have hN := lowerN_rangeFrom n a m
  have hlT : l ∉ List.range' a m := hRT l (by simp)
  have hlb : 2 ≤ l ∧ l ≤ n - 2 := hcolb l (by simp)
  have hlw : ∀ x, (x = 0 ∨ (2 ≤ x ∧ x ≤ n - 2 ∧ x ∉ List.range' a m)) →
      x ∈ lowerWord n (List.range' a m) := by
    rintro x (rfl | ⟨h1, h2, h3⟩)
    · exact (mem_lowerWord hne hTb).mpr (Or.inl rfl)
    · exact mem_lowerWord_of_hard hne hTb (by omega) h2 h3
  have hLlow : ∀ x ∈ L, x ∈ lowerWord n (List.range' a m) := fun x hx =>
    hlw x (Or.inr ⟨(hcolb x (by simp [hx])).1, (hcolb x (by simp [hx])).2, hLT x hx⟩)
  have hRlow : ∀ x ∈ R, x ∈ lowerWord n (List.range' a m) := fun x hx =>
    hlw x (Or.inr ⟨(hcolb x (by simp [hx])).1, (hcolb x (by simp [hx])).2,
      hRT x (by simp [hx])⟩)
  have hMlow : ∀ x ∈ L ++ [0] ++ R, x ∈ lowerWord n (List.range' a m) := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact hLlow x hx
    · exact hlw 0 (Or.inl rfl)
    · exact hRlow x hx
  have hLR0 : ∀ x ∈ L, x ∉ List.range' a m ∧ x ≠ 0 := fun x hx =>
    ⟨hLT x hx, by have := (hcolb x (by simp [hx])).1; omega⟩
  have hRR0 : ∀ x ∈ R, x ∉ List.range' a m ∧ x ≠ 0 := fun x hx =>
    ⟨hRT x (by simp [hx]), by have := (hcolb x (by simp [hx])).1; omega⟩
  have hlh : l ∈ hardLabels n := by
    simp only [hardLabels, List.mem_range'_1]
    omega
  rcases (show l < a ∨ a + m ≤ l by rw [List.mem_range'_1] at hlT; omega) with hlt | hge
  · -- the block lies in the upper chain of `l` (decreasing order)
    have hrl : relab n (List.range' a m) l = l := hrlo l (by omega) hlt
    have hup : upperBlock n l = (List.range' (a + m) (n - 1 - a - m)).reverse ++
        (List.range' a m).reverse ++ (List.range' (l + 1) (a - l - 1)).reverse := by
      rw [upperBlock, ← List.reverse_append, ← List.reverse_append, ← List.append_assoc,
        rangeFrom_append_eq (s := l + 1) (x := a - l - 1) (t := a) (y := m) (z := a - l - 1 + m)
          (by omega) rfl,
        rangeFrom_append_eq (s := l + 1) (x := a - l - 1 + m) (t := a + m) (y := n - 1 - a - m)
          (z := n - 2 - l) (by omega) (by omega)]
    have hlh' : l ∈ hardLabels (lowerN n (List.range' a m)) := by
      rw [hN]
      simp only [hardLabels, List.mem_range'_1]
      omega
    have hlb' : lowerBlock l = (lowerBlock l).map (relab n (List.range' a m)) :=
      (map_rangeFrom_shift fun x h1 h2 => by
        rw [hrlo x (by omega) (by omega)]
        omega).symm
    have hub' : upperBlock (lowerN n (List.range' a m)) l =
        ((List.range' (a + m) (n - 1 - a - m)).reverse ++ [0] ++
          (List.range' (l + 1) (a - l - 1)).reverse).map (relab n (List.range' a m)) := by
      have e1 : (List.range' (a + m) (n - 1 - a - m)).map (relab n (List.range' a m)) =
          List.range' (a + 1) (n - 1 - a - m) :=
        map_rangeFrom_shift (fun x h1 h2 => by
          rw [hrhi x h1 (by omega)]
          omega)
      have e2 : (List.range' (l + 1) (a - l - 1)).map (relab n (List.range' a m)) =
          List.range' (l + 1) (a - l - 1) :=
        map_rangeFrom_shift (fun x h1 h2 => by
          rw [hrlo x (by omega) (by omega)]
          omega)
      rw [List.map_append, List.map_append, List.map_reverse, List.map_reverse, e1, e2,
        List.map_cons, List.map_nil, hr0, upperBlock, hN,
        show [a] = (List.range' a 1).reverse by simp, ← List.reverse_append,
        ← List.reverse_append, ← List.append_assoc,
        rangeFrom_append_eq (s := l + 1) (x := a - l - 1) (t := a) (y := 1) (z := a - l)
          (by omega) (by omega),
        rangeFrom_append_eq (s := l + 1) (x := a - l) (t := a + 1) (y := n - 1 - a - m)
          (z := n - m + 1 - 2 - l) (by omega) (by omega)]
    rw [hrl, hup]
    simp only [hlh, hlh', true_and]
    rw [collapse_right_iff hnd hne (List.reverse_perm _)
      (fun x hx => by
        rw [List.mem_reverse, List.mem_range'_1] at hx
        refine ⟨by rw [List.mem_range'_1]; omega, by omega⟩)
      (fun x hx => by
        rw [List.mem_reverse, List.mem_range'_1] at hx
        refine ⟨by rw [List.mem_range'_1]; omega, by omega⟩)
      (fun x hx => by
        simp only [lowerBlock, List.mem_range'_1] at hx
        refine ⟨by rw [List.mem_range'_1]; omega, by omega⟩) hLR0 hRR0]
    rw [hub']
    conv_rhs => rw [hlb']
    rw [relab_shuffles_iff hn4
      (fun x hx => by
        simp only [lowerBlock, List.mem_range'_1] at hx
        exact hlw x (Or.inr ⟨by omega, by omega, by rw [List.mem_range'_1]; omega⟩))
      (fun x hx => by
        simp only [List.mem_append, List.mem_reverse, List.mem_range'_1,
          List.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · exact hlw x (Or.inr ⟨by omega, by omega, by rw [List.mem_range'_1]; omega⟩)
        · exact hlw 0 (Or.inl rfl)
        · exact hlw x (Or.inr ⟨by omega, by omega, by rw [List.mem_range'_1]; omega⟩))
      hMlow]
  · -- the block lies in the lower chain of `l` (increasing order)
    have hrl : relab n (List.range' a m) l = l + 1 - m := hrhi l hge hlb.2
    have hlo : lowerBlock l = List.range' 2 (a - 2) ++ List.range' a m ++
        List.range' (a + m) (l - a - m) := by
      show List.range' 2 (l - 2) = _
      rw [rangeFrom_append_eq (s := 2) (x := a - 2) (t := a) (y := m) (z := a - 2 + m)
          (by omega) rfl,
        rangeFrom_append_eq (s := 2) (x := a - 2 + m) (t := a + m) (y := l - a - m)
          (z := l - 2) (by omega) (by omega)]
    have hlh' : l + 1 - m ∈ hardLabels (lowerN n (List.range' a m)) := by
      rw [hN]
      simp only [hardLabels, List.mem_range'_1]
      omega
    have hlb' : lowerBlock (l + 1 - m) = (List.range' 2 (a - 2) ++ [0] ++
        List.range' (a + m) (l - a - m)).map (relab n (List.range' a m)) := by
      have e1 : (List.range' 2 (a - 2)).map (relab n (List.range' a m)) =
          List.range' 2 (a - 2) :=
        map_rangeFrom_shift (fun x h1 h2 => by
          rw [hrlo x (by omega) (by omega)]
          omega)
      have e2 : (List.range' (a + m) (l - a - m)).map (relab n (List.range' a m)) =
          List.range' (a + 1) (l - a - m) :=
        map_rangeFrom_shift (fun x h1 h2 => by
          rw [hrhi x h1 (by omega)]
          omega)
      show List.range' 2 (l + 1 - m - 2) = _
      rw [List.map_append, List.map_append, e1, e2, List.map_cons, List.map_nil, hr0,
        show [a] = List.range' a 1 by simp,
        rangeFrom_append_eq (s := 2) (x := a - 2) (t := a) (y := 1) (z := a - 1)
          (by omega) (by omega),
        rangeFrom_append_eq (s := 2) (x := a - 1) (t := a + 1) (y := l - a - m)
          (z := l + 1 - m - 2) (by omega) (by omega)]
    have hub' : upperBlock (lowerN n (List.range' a m)) (l + 1 - m) =
        (upperBlock n l).map (relab n (List.range' a m)) := by
      have e3 : (List.range' (l + 1) (n - 2 - l)).map (relab n (List.range' a m)) =
          List.range' (l + 2 - m) (n - 2 - l) :=
        map_rangeFrom_shift (fun x h1 h2 => by
          rw [hrhi x (by omega) (by omega)]
          omega)
      rw [upperBlock, upperBlock, List.map_reverse, e3, hN,
        show l + 1 - m + 1 = l + 2 - m by omega,
        show n - m + 1 - 2 - (l + 1 - m) = n - 2 - l by omega]
    rw [hrl, hlo]
    simp only [hlh, hlh', true_and]
    rw [collapse_left_iff hnd hne (List.Perm.refl _)
      (fun x hx => by
        rw [List.mem_range'_1] at hx
        refine ⟨by rw [List.mem_range'_1]; omega, by omega⟩)
      (fun x hx => by
        rw [List.mem_range'_1] at hx
        refine ⟨by rw [List.mem_range'_1]; omega, by omega⟩)
      (fun x hx => by
        simp only [upperBlock, List.mem_reverse, List.mem_range'_1] at hx
        refine ⟨by rw [List.mem_range'_1]; omega, by omega⟩) hLR0 hRR0]
    rw [hlb', hub', relab_shuffles_iff hn4
      (fun x hx => by
        simp only [List.mem_append, List.mem_range'_1, List.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · exact hlw x (Or.inr ⟨by omega, by omega, by rw [List.mem_range'_1]; omega⟩)
        · exact hlw 0 (Or.inl rfl)
        · exact hlw x (Or.inr ⟨by omega, by omega, by rw [List.mem_range'_1]; omega⟩))
      (fun x hx => by
        simp only [upperBlock, List.mem_reverse, List.mem_range'_1] at hx
        exact hlw x (Or.inr ⟨by omega, by omega, by rw [List.mem_range'_1]; omega⟩))
      hMlow]

/-- The block-last interior word, per last letter `ℓ ∈ T`: the two chain parts of `T ∖ {ℓ}` and
the support condition (extracted from `leadingRow_interior_last`). -/
theorem interior_last_data {n a m : ℕ} (ha : 2 ≤ a) (ham : a + m ≤ n - 1)
    {L : List ℕ} (hL : L ++ List.range' a m ++ [] ∈ columns n) {l : ℕ}
    (hl : l ∈ List.range' a m) :
    HardRowIdentities232.lowerPart ((List.range' a m).erase l) l = List.range' a (l - a) ∧
      HardRowIdentities232.upperPart n ((List.range' a m).erase l) l =
        (List.range' (l + 1) (a + m - 1 - l)).reverse ∧
      ((l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ, σ₀.Perm ((List.range' a m).erase l) ∧
          L ++ σ₀ ++ [] ∈ shuffles (lowerBlock l) (upperBlock n l)) ↔
        L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + m) (n - 1 - a - m)).reverse) := by
  obtain ⟨-, hLT, -⟩ := column_letters hL
  have hl' := List.mem_range'_1.mp hl
  have herase := interval_erase hl'.1 hl'.2
  have hmemE : ∀ x, x ∈ (List.range' a m).erase l ↔
      (a ≤ x ∧ x < l) ∨ (l + 1 ≤ x ∧ x < a + m) := by
    intro x
    rw [herase, List.mem_append, List.mem_range'_1, List.mem_range'_1]
    omega
  have hlo : lowerBlock l = List.range' 2 (a - 2) ++ List.range' a (l - a) :=
    (rangeFrom_append_eq (s := 2) (x := a - 2) (t := a) (y := l - a) (z := l - 2)
      (by omega) (by omega)).symm
  have hup : upperBlock n l = (List.range' (a + m) (n - 1 - a - m)).reverse ++
      (List.range' (l + 1) (a + m - 1 - l)).reverse := by
    rw [upperBlock, ← List.reverse_append,
      rangeFrom_append_eq (s := l + 1) (x := a + m - 1 - l) (t := a + m) (y := n - 1 - a - m)
        (z := n - 2 - l) (by omega) (by omega)]
  have hlp : HardRowIdentities232.lowerPart ((List.range' a m).erase l) l =
      List.range' a (l - a) := by
    rw [HardRowIdentities232.lowerPart, hlo, List.filter_append,
      filter_mem_nil (fun x hx => by
        rw [hmemE]
        rw [List.mem_range'_1] at hx
        omega),
      filter_mem_self (fun x hx => by
        rw [hmemE]
        rw [List.mem_range'_1] at hx
        omega), List.nil_append]
  have hupp : HardRowIdentities232.upperPart n ((List.range' a m).erase l) l =
      (List.range' (l + 1) (a + m - 1 - l)).reverse := by
    rw [HardRowIdentities232.upperPart, hup, List.filter_append,
      filter_mem_nil (fun x hx => by
        rw [hmemE]
        rw [List.mem_reverse, List.mem_range'_1] at hx
        omega),
      filter_mem_self (fun x hx => by
        rw [hmemE]
        rw [List.mem_reverse, List.mem_range'_1] at hx
        omega), List.nil_append]
  have hcond : (l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ, σ₀.Perm ((List.range' a m).erase l) ∧
      L ++ σ₀ ++ [] ∈ shuffles (lowerBlock l) (upperBlock n l)) ↔
      L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + m) (n - 1 - a - m)).reverse := by
    have hlh : l ∈ hardLabels n := by
      simp only [hardLabels, List.mem_range'_1]
      omega
    rw [hlo, hup]
    simp only [hlh, true_and]
    refine suffix_block_iff ?_ ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      refine (perm_of_mem_shuffles _ _ _ hσ).trans ?_
      rw [herase]
      exact (List.reverse_perm _).append_left _
    · intro x hx
      rw [hmemE]
      rw [List.mem_range'_1] at hx
      omega
    · intro x hx
      rw [hmemE]
      rw [List.mem_reverse, List.mem_range'_1] at hx
      omega
    · intro x hx
      rw [hmemE]
      rw [List.mem_range'_1] at hx
      omega
    · intro x hx
      rw [hmemE]
      rw [List.mem_reverse, List.mem_range'_1] at hx
      omega
    · intro x hx hxE
      exact hLT x hx (List.mem_of_mem_erase hxE)
  exact ⟨hlp, hupp, hcond⟩

/-- The lower support condition of a block-last interior word (extracted). -/
theorem interior_last_condL {n a m : ℕ} (hn4 : 4 ≤ n) (ha : 2 ≤ a) (ham : a + m ≤ n - 1)
    (hm : 1 ≤ m) {L : List ℕ} (hL : L ++ List.range' a m ++ [] ∈ columns n) :
    (a ∈ hardLabels (lowerN n (List.range' a m)) ∧
        L.map (relab n (List.range' a m)) ∈ shuffles (lowerBlock a)
          (upperBlock (lowerN n (List.range' a m)) a)) ↔
      L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + m) (n - 1 - a - m)).reverse := by
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  obtain ⟨hrlo, hr0, hrhi⟩ := relab_interior hn4 ha ham hm
  obtain ⟨hcolb, hLT, -⟩ := column_letters hL
  have hN := lowerN_rangeFrom n a m
  have hLlow : ∀ x ∈ L, x ∈ lowerWord n (List.range' a m) := fun x hx => by
    have hb := hcolb x (by simp [hx])
    exact mem_lowerWord_of_hard hne hTb (by omega) hb.2 (hLT x hx)
  have hah : a ∈ hardLabels (lowerN n (List.range' a m)) := by
    rw [hN]
    simp only [hardLabels, List.mem_range'_1]
    omega
  have hlb : lowerBlock a = (List.range' 2 (a - 2)).map (relab n (List.range' a m)) :=
    (map_rangeFrom_shift fun x h1 h2 => by
      rw [hrlo x (by omega) (by omega)]
      omega).symm
  have hub : upperBlock (lowerN n (List.range' a m)) a =
      ((List.range' (a + m) (n - 1 - a - m)).reverse).map (relab n (List.range' a m)) := by
    rw [List.map_reverse, map_rangeFrom_shift (s := a + 1) fun x h1 h2 => by
      rw [hrhi x h1 (by omega)]
      omega, upperBlock, hN, show n - m + 1 - 2 - a = n - 1 - a - m by omega]
  rw [hlb, hub, relab_shuffles_iff hn4 (fun x hx => by
      rw [List.mem_range'_1] at hx
      exact mem_lowerWord_of_hard hne hTb (by omega) (by omega) (by
        rw [List.mem_range'_1]
        omega))
    (fun x hx => by
      rw [List.mem_reverse, List.mem_range'_1] at hx
      exact mem_lowerWord_of_hard hne hTb (by omega) (by omega) (by
        rw [List.mem_range'_1]
        omega)) hLlow]
  simp only [hah, true_and]

/-- An anchored contracted word: position of `ℓ`, the two chain parts of `T ∖ {1}` and the
support condition (extracted from `leadingRow_anchored`). -/
theorem anchored_data {n u v : ℕ} (hn4 : 4 ≤ n) (huv : u + v + 3 ≤ n) {R : List ℕ} {l : ℕ}
    (hR : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).erase 1 ++ (R ++ [l]) ∈
      columns n) :
    v + 2 ≤ l ∧ l ≤ n - 2 - u ∧
      HardRowIdentities232.lowerPart (List.range' (n - 1 - u) u ++ List.range' 2 v) l =
        List.range' 2 v ∧
      HardRowIdentities232.upperPart n (List.range' (n - 1 - u) u ++ List.range' 2 v) l =
        (List.range' (n - 1 - u) u).reverse ∧
      ((l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ,
          σ₀.Perm (List.range' (n - 1 - u) u ++ List.range' 2 v) ∧
            [] ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)) ↔
        (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l ∈
            hardLabels (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∧
          R.map (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∈
            shuffles (lowerBlock (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l))
              (upperBlock (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
                (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l)))) := by
  obtain ⟨hne, hnd, hTb, h1T⟩ := anchored_block_facts (n := n) (u := u) (v := v) huv
  obtain ⟨hr0, hrx⟩ := relab_anchored (n := n) (u := u) (v := v) hn4 huv
  have hN := lowerN_anchored (n := n) (u := u) (v := v) huv
  have herase := anchored_erase (n := n) (u := u) (v := v) huv
  have hLW := lowerWord_anchored (n := n) (u := u) (v := v) hn4 huv
  have hR' : [] ++ (List.range' (n - 1 - u) u ++ List.range' 2 v) ++ (R ++ [l]) ∈ columns n := by
    rw [List.nil_append, ← herase]
    exact hR
  obtain ⟨hcolb, -, hRT⟩ := column_letters hR'
  have hRrange : ∀ x ∈ R ++ [l], v + 2 ≤ x ∧ x ≤ n - 2 - u := by
    intro x hx
    have hb := hcolb x (List.mem_append_right _ hx)
    have hn := hRT x hx
    simp only [List.mem_append, List.mem_range'_1, not_or] at hn
    omega
  obtain ⟨hl1, hl2⟩ := hRrange l (by simp)
  have hndUV : (List.range' (n - 1 - u) u ++ List.range' 2 v).Nodup := by
    rw [← herase]
    exact hnd.erase 1
  set T := List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v with hTdef
  have hlw : ∀ x, v + 2 ≤ x → x ≤ n - 2 - u → x ∈ lowerWord n T := by
    intro x h1 h2
    rw [hLW, List.mem_cons, List.mem_range'_1]
    omega
  have hlo : lowerBlock l = List.range' 2 v ++ List.range' (v + 2) (l - 2 - v) := by
    show List.range' 2 (l - 2) = _
    rw [rangeFrom_append_eq (s := 2) (x := v) (t := v + 2) (y := l - 2 - v) (z := l - 2)
      (by omega) (by omega)]
  have hup : upperBlock n l = (List.range' (n - 1 - u) u).reverse ++
      (List.range' (l + 1) (n - 2 - u - l)).reverse := by
    rw [upperBlock, ← List.reverse_append,
      rangeFrom_append_eq (s := l + 1) (x := n - 2 - u - l) (t := n - 1 - u) (y := u)
        (z := n - 2 - l) (by omega) (by omega)]
  have hlp : HardRowIdentities232.lowerPart (List.range' (n - 1 - u) u ++ List.range' 2 v) l =
      List.range' 2 v := by
    rw [HardRowIdentities232.lowerPart, hlo, List.filter_append,
      filter_mem_self (fun x hx => List.mem_append_right _ hx),
      filter_mem_nil (fun x hx => by
        rw [List.mem_range'_1] at hx
        simp only [List.mem_append, List.mem_range'_1]
        omega), List.append_nil]
  have hupp : HardRowIdentities232.upperPart n
      (List.range' (n - 1 - u) u ++ List.range' 2 v) l = (List.range' (n - 1 - u) u).reverse := by
    rw [HardRowIdentities232.upperPart, hup, List.filter_append,
      filter_mem_self (fun x hx => List.mem_append_left _ (List.mem_reverse.mp hx)),
      filter_mem_nil (fun x hx => by
        rw [List.mem_reverse, List.mem_range'_1] at hx
        simp only [List.mem_append, List.mem_range'_1]
        omega), List.append_nil]
  have hcond : (l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ,
      σ₀.Perm (List.range' (n - 1 - u) u ++ List.range' 2 v) ∧
        [] ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)) ↔
      (relab n T l ∈ hardLabels (lowerN n T) ∧
        R.map (relab n T) ∈ shuffles (lowerBlock (relab n T l))
          (upperBlock (lowerN n T) (relab n T l))) := by
    have hlh : l ∈ hardLabels n := by
      simp only [hardLabels, List.mem_range'_1]
      omega
    have hlh' : l - v ∈ hardLabels (lowerN n T) := by
      rw [hN]
      simp only [hardLabels, List.mem_range'_1]
      omega
    have hlb' : lowerBlock (l - v) = (List.range' (v + 2) (l - 2 - v)).map (relab n T) := by
      rw [map_rangeFrom_shift (s := 2) fun x h1 h2 => by
        rw [hrx x h1 (by omega)]
        omega]
      show List.range' 2 (l - v - 2) = _
      rw [show l - v - 2 = l - 2 - v by omega]
    have hub' : upperBlock (lowerN n T) (l - v) =
        ((List.range' (l + 1) (n - 2 - u - l)).reverse).map (relab n T) := by
      rw [List.map_reverse, map_rangeFrom_shift (s := l + 1 - v) fun x h1 h2 => by
          rw [hrx x (by omega) (by omega)]
          omega,
        upperBlock, hN, show l - v + 1 = l + 1 - v by omega,
        show n - u - v - 2 - (l - v) = n - 2 - u - l by omega]
    have hRlow : ∀ x ∈ R, x ∈ lowerWord n T := fun x hx => by
      obtain ⟨h1, h2⟩ := hRrange x (List.mem_append_left _ hx)
      exact hlw x h1 h2
    rw [hrx l hl1 hl2, hlo, hup, hlb', hub', relab_shuffles_iff hn4
      (fun x hx => by
        rw [List.mem_range'_1] at hx
        exact hlw x (by omega) (by omega))
      (fun x hx => by
        rw [List.mem_reverse, List.mem_range'_1] at hx
        exact hlw x (by omega) (by omega)) hRlow]
    simp only [hlh, hlh', true_and]
    refine prefix_block_iff ?_ ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      exact (perm_of_mem_shuffles _ _ _ hσ).trans
        (List.perm_append_comm.trans ((List.reverse_perm _).append_right _))
    · exact fun x hx => List.mem_append_right _ hx
    · exact fun x hx => List.mem_append_left _ (List.mem_reverse.mp hx)
    · intro x hx
      rw [List.mem_range'_1] at hx
      simp only [List.mem_append, List.mem_range'_1]
      omega
    · intro x hx
      rw [List.mem_reverse, List.mem_range'_1] at hx
      simp only [List.mem_append, List.mem_range'_1]
      omega
    · exact fun x hx => hRT x (List.mem_append_left _ hx)
  exact ⟨hl1, hl2, hlp, hupp, hcond⟩

end

/-! ### O. The lower Mandelstam table; `fullIntervalL` and the Θ sum under the collapse -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem bilin_list_sum_right (B : LinearMap.BilinForm K (ι → K)) (l : List ℕ) (f : ℕ → ι → K)
    (y : ι → K) : B y (l.map f).sum = (l.map fun t => B y (f t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

omit [CharZero K] in
/-- Both endpoint legs are `P/2`: `s₀(i, n) = s₀(i, n − 1)`. -/
theorem s0_last (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n i : ℕ) (hn : 2 ≤ n) : s0 G q Q n i n = s0 G q Q n i (n - 1) := by
  have h1 : ¬ (1 ≤ n ∧ n ≤ n - 2) := by omega
  have h2 : ¬ (1 ≤ n - 1 ∧ n - 1 ≤ n - 2) := by omega
  simp only [s0, DiskSource.mandelstam, DiskSource.endpointLegN, h1, h2, ↓reduceIte,
    or_true, true_or]

omit [CharZero K] in
theorem sLow_last (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (i : ℕ) (hn : 2 ≤ lowerN n T) :
    sLow G q Q n T i (lowerN n T) = sLow G q Q n T i (lowerN n T - 1) := by
  have h1 : ¬ (1 ≤ lowerN n T ∧ lowerN n T ≤ lowerN n T - 2) := by omega
  have h2 : ¬ (1 ≤ lowerN n T - 1 ∧ lowerN n T - 1 ≤ lowerN n T - 2) := by omega
  simp only [sLow, DiskSource.mandelstam, DiskSource.endpointLegN, h1, h2, ↓reduceIte,
    or_true, true_or]

omit [CharZero K] in
/-- **The lower table on lower-word letters**: `2 B` of the lower legs (`K_T` at the marker). -/
theorem sLow_relab (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {u v : ℕ} (hu : u ∈ lowerWord n T)
    (hv : v ∈ lowerWord n T) :
    sLow G q Q n T (relab n T u) (relab n T v) =
      2 * Matrix.toBilin' G (if u = 0 then (T.map (k0 q Q n)).sum else k0 q Q n u)
        (if v = 0 then (T.map (k0 q Q n)).sum else k0 q Q n v) := by
  have hlen := lowerWord_length hT hTnd hTb
  have hiu := List.idxOf_lt_length_of_mem hu
  have hiv := List.idxOf_lt_length_of_mem hv
  have hru := relab_of_mem hn4 hu
  have hrv := relab_of_mem hn4 hv
  have h1 : 1 ≤ relab n T u ∧ relab n T u ≤ lowerN n T - 2 := by omega
  have h2 : 1 ≤ relab n T v ∧ relab n T v ≤ lowerN n T - 2 := by omega
  rw [← kOfList_lowerLegs_relab q Q hn4 hu, ← kOfList_lowerLegs_relab q Q hn4 hv]
  simp only [sLow, DiskSource.mandelstam, DiskSource.endpointLegN, h1, h2, and_self, ↓reduceIte]

omit [CharZero K] in
theorem sLow_hard (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {u v : ℕ} (hu : u ∈ lowerWord n T)
    (hv : v ∈ lowerWord n T) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    sLow G q Q n T (relab n T u) (relab n T v) = s0 G q Q n u v := by
  rw [sLow_relab G q Q hn4 hT hTnd hTb hu hv, HardRowIdentities232.s0_eq]
  simp only [hu0, hv0, ↓reduceIte]

omit [CharZero K] in
theorem sLow_zero_left (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {v : ℕ} (hv : v ∈ lowerWord n T) (hv0 : v ≠ 0) :
    sLow G q Q n T (relab n T 0) (relab n T v) = (T.map fun t => s0 G q Q n t v).sum := by
  rw [sLow_relab G q Q hn4 hT hTnd hTb ((mem_lowerWord hT hTb).mpr (Or.inl rfl)) hv]
  simp only [hv0, ↓reduceIte]
  rw [bilin_list_sum_left, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun t _ => (HardRowIdentities232.s0_eq _ _ _ _ _ _).symm)

omit [CharZero K] in
theorem sLow_zero_right (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {u : ℕ} (hu : u ∈ lowerWord n T) (hu0 : u ≠ 0) :
    sLow G q Q n T (relab n T u) (relab n T 0) = (T.map fun t => s0 G q Q n u t).sum := by
  rw [sLow_relab G q Q hn4 hT hTnd hTb hu ((mem_lowerWord hT hTb).mpr (Or.inl rfl))]
  simp only [hu0, ↓reduceIte]
  rw [bilin_list_sum_right, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun t _ => (HardRowIdentities232.s0_eq _ _ _ _ _ _).symm)

omit [CharZero K] in
/-- Lower frequencies summed over relabelled hard letters. -/
theorem sum_q_low (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {A : List ℕ}
    (hA : ∀ x ∈ A, x ∈ lowerWord n T ∧ x ≠ 0) :
    ((A.map (relab n T)).map fun i => DiskKernelRows.q (lowerN n T) (sLow G q Q n T) i).sum =
      (A.map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum := by
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x hx =>
    q_low_eq G q Q hn4 hT hTnd hTb (hA x hx).1 (hA x hx).2)

omit [CharZero K] in
/-- **`fullIntervalL` is unchanged by the collapse of an interior block.** -/
theorem fullIntervalL_interior (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn4 : 4 ≤ n) (ha : 2 ≤ a) (ham : a + m ≤ n - 1)
    (hm : 1 ≤ m) :
    CanonicalIntervalPhase133.fullIntervalL (lowerN n (List.range' a m))
        (sLow G q Q n (List.range' a m)) =
      CanonicalIntervalPhase133.fullIntervalL n (s0 G q Q n) := by
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  obtain ⟨hrlo, hr0, hrhi⟩ := relab_interior hn4 ha ham hm
  have hN := lowerN_rangeFrom n a m
  have hlow : ∀ x, 1 ≤ x → x ≤ n - 2 → x ∉ List.range' a m →
      x ∈ lowerWord n (List.range' a m) ∧ x ≠ 0 := fun x h1 h2 h3 =>
    ⟨mem_lowerWord_of_hard hne hTb h1 h2 h3, by omega⟩
  have h1w := hlow 1 le_rfl (by omega) (by rw [List.mem_range'_1]; omega)
  have e1 : sLow G q Q n (List.range' a m) 1 (lowerN n (List.range' a m)) = s0 G q Q n 1 n := by
    rw [sLow_last _ _ _ _ _ _ (by rw [hN]; omega), s0_last _ _ _ _ _ (by omega)]
    have h := q_low_eq G q Q hn4 hne hnd hTb h1w.1 h1w.2
    rw [hrlo 1 le_rfl (by omega)] at h
    exact h
  have hHL' : hardLabels (lowerN n (List.range' a m)) =
      (List.range' 2 (a - 2) ++ [0] ++ List.range' (a + m) (n - 1 - a - m)).map
        (relab n (List.range' a m)) := by
    have e1 : (List.range' 2 (a - 2)).map (relab n (List.range' a m)) = List.range' 2 (a - 2) :=
      map_rangeFrom_shift (fun x h1 h2 => by rw [hrlo x (by omega) (by omega)]; omega)
    have e2 : (List.range' (a + m) (n - 1 - a - m)).map (relab n (List.range' a m)) =
        List.range' (a + 1) (n - 1 - a - m) :=
      map_rangeFrom_shift (fun x h1 h2 => by rw [hrhi x h1 (by omega)]; omega)
    rw [List.map_append, List.map_append, e1, e2, List.map_cons, List.map_nil, hr0, hardLabels, hN,
      show [a] = List.range' a 1 by simp,
      rangeFrom_append_eq (s := 2) (x := a - 2) (t := a) (y := 1) (z := a - 1) (by omega)
        (by omega),
      rangeFrom_append_eq (s := 2) (x := a - 1) (t := a + 1) (y := n - 1 - a - m)
        (z := n - m + 1 - 3) (by omega) (by omega)]
  have hHL : hardLabels n = List.range' 2 (a - 2) ++ List.range' a m ++
      List.range' (a + m) (n - 1 - a - m) := by
    rw [hardLabels, rangeFrom_append_eq (s := 2) (x := a - 2) (t := a) (y := m)
        (z := a - 2 + m) (by omega) rfl,
      rangeFrom_append_eq (s := 2) (x := a - 2 + m) (t := a + m) (y := n - 1 - a - m)
        (z := n - 3) (by omega) (by omega)]
  unfold CanonicalIntervalPhase133.fullIntervalL
  rw [e1, hHL', hHL]
  simp only [List.map_append, List.sum_append]
  rw [sum_q_low G q Q hn4 hne hnd hTb (A := List.range' 2 (a - 2)) (fun x hx => by
      rw [List.mem_range'_1] at hx
      exact hlow x (by omega) (by omega) (by rw [List.mem_range'_1]; omega)),
    sum_q_low G q Q hn4 hne hnd hTb (A := List.range' (a + m) (n - 1 - a - m)) (fun x hx => by
      rw [List.mem_range'_1] at hx
      exact hlow x (by omega) (by omega) (by rw [List.mem_range'_1]; omega))]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [q_low_zero G q Q hn4 hne hnd hTb]

omit [CharZero K] in
/-- **The Θ sum under the collapse of an interior block**: the upper column's Θ sum is the lower
column's plus the internal inversions of the block ordering. -/
theorem thetaSum_interior (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn4 : 4 ≤ n) (ha : 2 ≤ a) (ham : a + m ≤ n - 1)
    (hm : 1 ≤ m) {L ρ R : List ℕ} (hρ : ρ.Perm (List.range' a m))
    (hcol : L ++ ρ ++ R ∈ columns n)
    (hcol' : (L ++ [0] ++ R).map (relab n (List.range' a m)) ∈
      columns (lowerN n (List.range' a m))) :
    CanonicalIntervalPhase133.thetaSum n (s0 G q Q n) (L ++ ρ ++ R) =
      CanonicalIntervalPhase133.thetaSum (lowerN n (List.range' a m))
          (sLow G q Q n (List.range' a m)) ((L ++ [0] ++ R).map (relab n (List.range' a m))) +
        invSum (s0 G q Q n) ρ := by
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  obtain ⟨hrlo, hr0, hrhi⟩ := relab_interior hn4 ha ham hm
  obtain ⟨hcolb, hLT, hRT⟩ := column_letters hcol
  have hx : ∀ x ∈ L ++ R, 2 ≤ x ∧ x ≤ n - 2 ∧ x ∉ List.range' a m := by
    intro x hx'
    rcases List.mem_append.mp hx' with h | h
    · exact ⟨(hcolb x (by simp [h])).1, (hcolb x (by simp [h])).2,
        fun h' => hLT x h (hρ.symm.subset h')⟩
    · exact ⟨(hcolb x (by simp [h])).1, (hcolb x (by simp [h])).2,
        fun h' => hRT x h (hρ.symm.subset h')⟩
  have hw : ∀ x ∈ L ++ R, x ∈ lowerWord n (List.range' a m) ∧ x ≠ 0 := fun x h =>
    ⟨mem_lowerWord_of_hard hne hTb (by have := (hx x h).1; omega) (hx x h).2.1 (hx x h).2.2,
      by have := (hx x h).1; omega⟩
  have hrv : ∀ x ∈ L ++ R, (x < a ∧ relab n (List.range' a m) x = x) ∨
      (a + m ≤ x ∧ relab n (List.range' a m) x = x + 1 - m) := by
    intro x h
    obtain ⟨h1, h2, h3⟩ := hx x h
    rw [List.mem_range'_1] at h3
    rcases (show x < a ∨ a + m ≤ x by omega) with h4 | h4
    · exact Or.inl ⟨h4, hrlo x (by omega) h4⟩
    · exact Or.inr ⟨h4, hrhi x h4 h2⟩
  rw [thetaSum_eq_invSum _ _ _ (List.mem_permutations'.mp hcol),
    thetaSum_eq_invSum _ _ _ (List.mem_permutations'.mp hcol')]
  refine invSum_collapse (s0 G q Q n) (sLow G q Q n (List.range' a m)) (relab n (List.range' a m))
    hρ ?_ ?_ ?_ ?_
  · intro x hx' y hy
    rcases hrv x hx' with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases hrv y hy with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
      rw [e1, e2] <;> omega
  · intro x hx' y hy
    exact sLow_hard G q Q hn4 hne hnd hTb (hw y hy).1 (hw x hx').1 (hw y hy).2 (hw x hx').2
  · intro x hx'
    rcases hrv x hx' with ⟨h1, e1⟩ | ⟨h1, e1⟩
    · refine Or.inl ⟨fun t ht => ?_, by rw [e1, hr0]; exact h1⟩
      rw [List.mem_range'_1] at ht
      omega
    · refine Or.inr ⟨fun t ht => ?_, by rw [e1, hr0]; omega⟩
      rw [List.mem_range'_1] at ht
      omega
  · intro x hx'
    exact ⟨sLow_zero_left G q Q hn4 hne hnd hTb (hw x hx').1 (hw x hx').2,
      sLow_zero_right G q Q hn4 hne hnd hTb (hw x hx').1 (hw x hx').2⟩

end

/-! ### P. The exponent `E` on the upper and the lower column; the cut-row block sum -/

section

theorem lowerN_even {n a m : ℕ} (hn : Even n) (hmodd : Odd m) (ham : a + m ≤ n - 1) :
    Even (lowerN n (List.range' a m)) := by
  rw [lowerN_rangeFrom]
  obtain ⟨k, hk⟩ := hn
  obtain ⟨j, hj⟩ := hmodd
  exact ⟨k - j, by omega⟩

/-- The lower column of an interior contracted word is a lower basis column (234
`low_mem_columns`). -/
theorem lowCol_interior {n a m : ℕ} (hn4 : 4 ≤ n) (ha : 2 ≤ a) (ham : a + m ≤ n - 1)
    (hm : 1 ≤ m) {L R : List ℕ} (hL : L ++ List.range' a m ++ R ∈ columns n) :
    (L ++ [0] ++ R).map (relab n (List.range' a m)) ∈ columns (lowerN n (List.range' a m)) := by
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  have hc : (1 :: L, R ++ [n - 1]) ∈ cwords n (List.range' a m) :=
    mem_cwords.mpr ⟨List.range' a m, List.mem_permutations'.mpr (List.Perm.refl _),
      L ++ List.range' a m ++ R, hL, by simp⟩
  have h := low_mem_columns hn4 hne hnd hTb hc
  rw [low_interior] at h
  rw [show L ++ [0] ++ R = L ++ 0 :: R by simp]
  exact h

/-- If some ordering of the block is supported, every shuffle of its two chain parts is. -/
theorem support_of_mem_parts {n l : ℕ} {T L R : List ℕ}
    (h : ∃ σ₀ : List ℕ, σ₀.Perm T ∧ L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l))
    {σ : List ℕ} (hσ : σ ∈ shuffles (HardRowIdentities232.lowerPart T l)
      (HardRowIdentities232.upperPart n T l)) :
    L ++ σ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) := by
  obtain ⟨σ₀, hσ₀, h₀⟩ := h
  obtain ⟨U₀, U₁, U₂, V₀, V₁, V₂, hlo, hup, hL, hσ', hR⟩ := HardRowIdentities232.block_split h₀
  obtain ⟨hf1, hf2⟩ := HardRowIdentities232.block_parts (HardRowIdentities232.blocks_nodup n l)
    h₀ hσ₀ hlo hup hL hσ' hR
  rw [HardRowIdentities232.lowerPart, HardRowIdentities232.upperPart, hf1, hf2] at hσ
  have hσT : σ.Perm T := (perm_of_mem_shuffles _ _ _ hσ).trans
    ((HardRowIdentities232.isListShuffle_perm hσ').symm.trans hσ₀)
  exact (HardRowIdentities232.block_iff (HardRowIdentities232.blocks_nodup n l) h₀ hσ₀ hlo hup
    hL hσ' hR σ hσT).mpr hσ

end

section

variable {K : Type*} [Field K]

open Classical in
/-- **The cut-row block sum** (232's block sum for the weight `2 K₃ F + c K₁`): only the
shuffles of the two chain parts of the block contribute, each with its own exponent `E`. -/
theorem cutBlockSum_eq (n : ℕ) (s : ℕ → ℕ → K) (F : List ℕ → K) (c : K)
    (T : List ℕ) (hT : T.Nodup) (L R : List ℕ) (l : ℕ) :
    (T.permutations'.map fun σ => 2 * K3row n s (L ++ σ ++ R ++ [l]) * F σ +
        c * K1row n s (L ++ σ ++ R ++ [l])).sum =
      if l ∈ hardLabels n ∧
          ∃ σ₀, σ₀.Perm T ∧ L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) then
        ((shuffles (HardRowIdentities232.lowerPart T l)
          (HardRowIdentities232.upperPart n T l)).map fun σ =>
            2 * ((eta n l : K) * (-(q n s l) * E n s l (L ++ σ ++ R ++ [l]) ^ 2 / 2 -
              q n s l ^ 3 / 6)) * F σ + c * ((eta n l : K) * q n s l)).sum
      else 0 := by
  have hpt : ∀ σ : List ℕ, 2 * K3row n s (L ++ σ ++ R ++ [l]) * F σ +
      c * K1row n s (L ++ σ ++ R ++ [l]) =
      if l ∈ hardLabels n ∧ L ++ σ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) then
        2 * ((eta n l : K) * (-(q n s l) * E n s l (L ++ σ ++ R ++ [l]) ^ 2 / 2 -
          q n s l ^ 3 / 6)) * F σ + c * ((eta n l : K) * q n s l)
      else 0 := by
    intro σ
    rw [HardRowIdentities232.K3row_snoc, HardRowIdentities232.K1row_snoc]
    split_ifs <;> ring
  rw [List.map_congr_left fun σ _ => hpt σ]
  by_cases h : l ∈ hardLabels n ∧
      ∃ σ₀, σ₀.Perm T ∧ L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    obtain ⟨hl, σ₀, hσ₀, h₀⟩ := h
    simp only [hl, true_and]
    obtain ⟨U₀, U₁, U₂, V₀, V₁, V₂, hlo, hup, hL, hσ, hR⟩ := HardRowIdentities232.block_split h₀
    obtain ⟨hf1, hf2⟩ := HardRowIdentities232.block_parts (HardRowIdentities232.blocks_nodup n l)
      h₀ hσ₀ hlo hup hL hσ hR
    rw [HardRowIdentities232.sum_block hT (HardRowIdentities232.blocks_nodup n l) h₀ hσ₀ hlo hup
      hL hσ hR (fun σ => 2 * ((eta n l : K) * (-(q n s l) * E n s l (L ++ σ ++ R ++ [l]) ^ 2 / 2 -
        q n s l ^ 3 / 6)) * F σ + c * ((eta n l : K) * q n s l)),
      HardRowIdentities232.lowerPart, HardRowIdentities232.upperPart, hf1, hf2]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
    rw [ite_eq_right_iff]
    exact fun h' => absurd ⟨h'.1, σ, List.mem_permutations'.mp hσ, h'.2⟩ h

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- **`E` on a one-sided interior word.** When the block sits in one chain of `ℓ` in its chain
order (`T` or `T` reversed), the literal 029 exponent of the upper column equals that of the lower
column. -/
theorem E_interior_notlast (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (ha : 2 ≤ a)
    (ham : a + m ≤ n - 1) (hmodd : Odd m)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G ((List.range' a m).map (k0 q Q n)).sum
      ((List.range' a m).map (k0 q Q n)).sum = 0)
    {L R : List ℕ} {l : ℕ} (hL : L ++ List.range' a m ++ (R ++ [l]) ∈ columns n)
    {σ₀ : List ℕ} (hσ₀ : σ₀ = List.range' a m ∨ σ₀ = (List.range' a m).reverse)
    (hup : l ∈ hardLabels n ∧ L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l))
    (hlow : relab n (List.range' a m) l ∈ hardLabels (lowerN n (List.range' a m)) ∧
      (L ++ [0] ++ R).map (relab n (List.range' a m)) ∈
        shuffles (lowerBlock (relab n (List.range' a m) l))
          (upperBlock (lowerN n (List.range' a m)) (relab n (List.range' a m) l))) :
    E n (s0 G q Q n) l (L ++ σ₀ ++ R ++ [l]) =
      E (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m))
        (relab n (List.range' a m) l)
        ((L ++ [0] ++ R).map (relab n (List.range' a m)) ++ [relab n (List.range' a m) l]) := by
  have hm : 1 ≤ m := hmodd.pos
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  obtain ⟨hrlo, hr0, hrhi⟩ := relab_interior hn4 ha ham hm
  obtain ⟨hcolb, -, hRT⟩ := column_letters hL
  have hN := lowerN_rangeFrom n a m
  have hlT : l ∉ List.range' a m := hRT l (by simp)
  have hlb : 2 ≤ l ∧ l ≤ n - 2 := hcolb l (by simp)
  have hn' := lowerN_even hn hmodd ham
  have hn4' : 4 ≤ lowerN n (List.range' a m) := by rw [hN]; omega
  have hσp : σ₀.Perm (List.range' a m) := by
    rcases hσ₀ with rfl | rfl
    · exact List.Perm.refl _
    · exact List.reverse_perm _
  have hcol : L ++ σ₀ ++ (R ++ [l]) ∈ columns n :=
    KLTRowDictionary241.mem_columns_of_perm_mem hL ((hσp.append_left L).append_right _)
  have hθ := thetaSum_interior G q Q hn4 ha ham hm hσp hcol (lowCol_interior hn4 ha ham hm hL)
  have hnullr : ∀ x ∈ (List.range' a m).reverse,
      Matrix.toBilin' G (k0 q Q n x) (k0 q Q n x) = 0 := fun x hx => by
    rw [List.mem_reverse] at hx
    rw [HardRowIdentities232.k0_hard q Q (hTb x hx).1 (hTb x hx).2]
    exact hKnull x (hTb x hx).1 (hTb x hx).2
  have hinv : invSum (s0 G q Q n) σ₀ = 0 := by
    rcases hσ₀ with rfl | rfl
    · exact invSum_of_increasing _ List.pairwise_lt_range'
    · rw [invSum_of_decreasing (Matrix.toBilin' G) hsymm (k0 q Q n) (s0 G q Q n)
        (List.pairwise_reverse.mpr List.pairwise_lt_range')
        (fun x _ y _ => HardRowIdentities232.s0_eq _ _ _ _ _ _) hnullr,
        List.map_reverse, List.sum_reverse]
      exact hTcut
  have hql : DiskKernelRows.q (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m))
      (relab n (List.range' a m) l) = DiskKernelRows.q n (s0 G q Q n) l :=
    q_low_eq G q Q hn4 hne hnd hTb (mem_lowerWord_of_hard hne hTb (by omega) hlb.2 hlT)
      (by omega)
  have hlbs : ((lowerBlock (relab n (List.range' a m) l)).map fun i =>
      DiskKernelRows.q (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m)) i).sum =
      ((lowerBlock l).map fun i => DiskKernelRows.q n (s0 G q Q n) i).sum := by
    rcases (show l < a ∨ a + m ≤ l by rw [List.mem_range'_1] at hlT; omega) with hlt | hge
    · rw [hrlo l (by omega) hlt]
      have e : lowerBlock l = (lowerBlock l).map (relab n (List.range' a m)) :=
        (map_rangeFrom_shift fun x h1 h2 => by
          rw [hrlo x (by omega) (by omega)]
          omega).symm
      conv_lhs => rw [e]
      exact sum_q_low G q Q hn4 hne hnd hTb (fun x hx => by
        simp only [lowerBlock, List.mem_range'_1] at hx
        exact ⟨mem_lowerWord_of_hard hne hTb (by omega) (by omega)
          (by rw [List.mem_range'_1]; omega), by omega⟩)
    · rw [hrhi l hge hlb.2]
      have e1 : (List.range' 2 (a - 2)).map (relab n (List.range' a m)) =
          List.range' 2 (a - 2) :=
        map_rangeFrom_shift (fun x h1 h2 => by
          rw [hrlo x (by omega) (by omega)]
          omega)
      have e2 : (List.range' (a + m) (l - a - m)).map (relab n (List.range' a m)) =
          List.range' (a + 1) (l - a - m) :=
        map_rangeFrom_shift (fun x h1 h2 => by
          rw [hrhi x h1 (by omega)]
          omega)
      have hlb' : lowerBlock (l + 1 - m) = (List.range' 2 (a - 2) ++ [0] ++
          List.range' (a + m) (l - a - m)).map (relab n (List.range' a m)) := by
        show List.range' 2 (l + 1 - m - 2) = _
        rw [List.map_append, List.map_append, e1, e2, List.map_cons, List.map_nil, hr0,
          show [a] = List.range' a 1 by simp,
          rangeFrom_append_eq (s := 2) (x := a - 2) (t := a) (y := 1) (z := a - 1)
            (by omega) (by omega),
          rangeFrom_append_eq (s := 2) (x := a - 1) (t := a + 1) (y := l - a - m)
            (z := l + 1 - m - 2) (by omega) (by omega)]
      have hlo : lowerBlock l = List.range' 2 (a - 2) ++ List.range' a m ++
          List.range' (a + m) (l - a - m) := by
        show List.range' 2 (l - 2) = _
        rw [rangeFrom_append_eq (s := 2) (x := a - 2) (t := a) (y := m) (z := a - 2 + m)
            (by omega) rfl,
          rangeFrom_append_eq (s := 2) (x := a - 2 + m) (t := a + m) (y := l - a - m)
            (z := l - 2) (by omega) (by omega)]
      rw [hlb', hlo]
      simp only [List.map_append, List.sum_append]
      rw [sum_q_low G q Q hn4 hne hnd hTb (A := List.range' 2 (a - 2)) (fun x hx => by
          rw [List.mem_range'_1] at hx
          exact ⟨mem_lowerWord_of_hard hne hTb (by omega) (by omega)
            (by rw [List.mem_range'_1]; omega), by omega⟩),
        sum_q_low G q Q hn4 hne hnd hTb (A := List.range' (a + m) (l - a - m)) (fun x hx => by
          rw [List.mem_range'_1] at hx
          exact ⟨mem_lowerWord_of_hard hne hTb (by omega) (by omega)
            (by rw [List.mem_range'_1]; omega), by omega⟩)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [q_low_zero G q Q hn4 hne hnd hTb]
  rw [CanonicalIntervalPhase133.E_on_support_theta_full n l hn hn4 hup.1 (s0 G q Q n) _ hup.2,
    CanonicalIntervalPhase133.E_on_support_theta_full _ _ hn' hn4' hlow.1
      (sLow G q Q n (List.range' a m)) _ hlow.2,
    fullIntervalL_interior G q Q hn4 ha ham hm, hql, hlbs,
    show L ++ σ₀ ++ R ++ [l] = L ++ σ₀ ++ (R ++ [l]) by simp,
    show List.map (relab n (List.range' a m)) (L ++ [0] ++ R) ++ [relab n (List.range' a m) l] =
      List.map (relab n (List.range' a m)) (L ++ [0] ++ (R ++ [l])) by simp, hθ, hinv]
  ring

omit [CharZero K] in
/-- **`E` on a block-last interior word**: with `ρ ++ [ℓ]` an ordering of the block,
`E_up = E_low + Σ_{t > ℓ} q_t − Σ_{t < ℓ} q_t + invSum(ρ ++ [ℓ])` (sums over the block). -/
theorem E_interior_last (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (ha : 2 ≤ a)
    (ham : a + m ≤ n - 1) (hmodd : Odd m)
    {L : List ℕ} (hL : L ++ List.range' a m ++ [] ∈ columns n) {ρ : List ℕ} {l : ℕ}
    (hl : l ∈ List.range' a m) (hρ : (ρ ++ [l]).Perm (List.range' a m))
    (hup : l ∈ hardLabels n ∧ L ++ ρ ∈ shuffles (lowerBlock l) (upperBlock n l))
    (hlow : a ∈ hardLabels (lowerN n (List.range' a m)) ∧
      L.map (relab n (List.range' a m)) ∈ shuffles (lowerBlock a)
        (upperBlock (lowerN n (List.range' a m)) a)) :
    E n (s0 G q Q n) l (L ++ ρ ++ [l]) =
      E (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m)) a
          (L.map (relab n (List.range' a m)) ++ [a]) +
        ((List.range' (l + 1) (a + m - 1 - l)).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum -
        ((List.range' a (l - a)).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum +
        invSum (s0 G q Q n) (ρ ++ [l]) := by
  have hm : 1 ≤ m := hmodd.pos
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  obtain ⟨hrlo, hr0, -⟩ := relab_interior hn4 ha ham hm
  have hN := lowerN_rangeFrom n a m
  have hl' := List.mem_range'_1.mp hl
  have hn' := lowerN_even hn hmodd ham
  have hn4' : 4 ≤ lowerN n (List.range' a m) := by rw [hN]; omega
  have hcol : L ++ (ρ ++ [l]) ++ [] ∈ columns n :=
    KLTRowDictionary241.mem_columns_of_perm_mem hL ((hρ.append_left L).append_right _)
  have hθ := thetaSum_interior G q Q hn4 ha ham hm hρ hcol (lowCol_interior hn4 ha ham hm hL)
  have hqa : DiskKernelRows.q (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m)) a =
      ((List.range' a (l - a)).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum +
        DiskKernelRows.q n (s0 G q Q n) l +
        ((List.range' (l + 1) (a + m - 1 - l)).map fun x =>
          DiskKernelRows.q n (s0 G q Q n) x).sum := by
    have h := q_low_zero G q Q hn4 hne hnd hTb
    rw [hr0] at h
    rw [h, ← interval_split hl'.1 hl'.2]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
  have hla : ((lowerBlock a).map fun i =>
      DiskKernelRows.q (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m)) i).sum =
      ((List.range' 2 (a - 2)).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum := by
    have e : lowerBlock a = (List.range' 2 (a - 2)).map (relab n (List.range' a m)) :=
      (map_rangeFrom_shift fun x h1 h2 => by
        rw [hrlo x (by omega) (by omega)]
        omega).symm
    rw [e]
    exact sum_q_low G q Q hn4 hne hnd hTb (fun x hx => by
      rw [List.mem_range'_1] at hx
      exact ⟨mem_lowerWord_of_hard hne hTb (by omega) (by omega)
        (by rw [List.mem_range'_1]; omega), by omega⟩)
  have hlo : lowerBlock l = List.range' 2 (a - 2) ++ List.range' a (l - a) :=
    (rangeFrom_append_eq (s := 2) (x := a - 2) (t := a) (y := l - a) (z := l - 2)
      (by omega) (by omega)).symm
  rw [CanonicalIntervalPhase133.E_on_support_theta_full n l hn hn4 hup.1 (s0 G q Q n) _ hup.2,
    CanonicalIntervalPhase133.E_on_support_theta_full _ _ hn' hn4' hlow.1
      (sLow G q Q n (List.range' a m)) _ hlow.2,
    fullIntervalL_interior G q Q hn4 ha ham hm, hqa, hla, hlo, List.map_append, List.sum_append,
    show L ++ ρ ++ [l] = L ++ (ρ ++ [l]) ++ [] by simp,
    show List.map (relab n (List.range' a m)) L ++ [a] =
      List.map (relab n (List.range' a m)) (L ++ [0] ++ []) by simp [hr0], hθ]
  ring

end

/-! ### Q. `CyclicCutRow` on the contracted words (AC2; one-sided words for every odd `|T|`) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- `E_interior_last` for every supported ordering `σ ++ [ℓ]` (σ a shuffle of the two chains of
`T ∖ {ℓ}`). -/
theorem E_interior_last_of_mem (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (ha : 2 ≤ a)
    (ham : a + m ≤ n - 1) (hmodd : Odd m) {L : List ℕ}
    (hL : L ++ List.range' a m ++ [] ∈ columns n)
    (hC : L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + m) (n - 1 - a - m)).reverse)
    {l : ℕ} (hl : l ∈ List.range' a m) {σ : List ℕ}
    (hσ : σ ∈ shuffles (List.range' a (l - a)) (List.range' (l + 1) (a + m - 1 - l)).reverse) :
    E n (s0 G q Q n) l (L ++ σ ++ [] ++ [l]) =
      E (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m)) a
          (L.map (relab n (List.range' a m)) ++ [a]) +
        ((List.range' (l + 1) (a + m - 1 - l)).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum -
        ((List.range' a (l - a)).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum +
        invSum (s0 G q Q n) (σ ++ [l]) := by
  have hm : 1 ≤ m := hmodd.pos
  have hl' := List.mem_range'_1.mp hl
  obtain ⟨hlp, hupp, hcond⟩ := interior_last_data ha ham hL hl
  have hcl := hcond.mpr hC
  have hsup := support_of_mem_parts hcl.2 (by rw [hlp, hupp]; exact hσ)
  rw [List.append_nil] at hsup
  have hρ : (σ ++ [l]).Perm (List.range' a m) := by
    have h1 := perm_of_mem_shuffles _ _ _ hσ
    rw [← interval_split hl'.1 hl'.2]
    refine (h1.append_right [l]).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm.trans ((List.reverse_perm _).append_left [l]))
  rw [List.append_nil]
  exact E_interior_last G q Q hn hn4 ha ham hmodd hL hl hρ ⟨hcl.1, hsup⟩
    ((interior_last_condL hn4 ha ham hm hL).mpr hC)

omit [CharZero K] in
/-- **`CyclicCutRow` at an interior contracted word whose column ends with a letter `ℓ ∉ T`**, for
every odd block size and every constant `b`: the only supported ordering is the chain order, whose
exponent equals the lower exponent (`E_interior_notlast`). -/
theorem cutRow_interior_notlast (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (ha : 2 ≤ a)
    (ham : a + m ≤ n - 1) (hmodd : Odd m)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G ((List.range' a m).map (k0 q Q n)).sum
      ((List.range' a m).map (k0 q Q n)).sum = 0) (b : K)
    {L R : List ℕ} {l : ℕ} (hL : L ++ List.range' a m ++ (R ++ [l]) ∈ columns n) :
    CyclicCutRow G q Q n (List.range' a m) b (1 :: L, (R ++ [l]) ++ [n - 1]) := by
  have hm : 1 ≤ m := hmodd.pos
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  obtain ⟨hrlo, -, hrhi⟩ := relab_interior hn4 ha ham hm
  obtain ⟨hcolb, -, hRT⟩ := column_letters hL
  have hN := lowerN_rangeFrom n a m
  have hlT : l ∉ List.range' a m := hRT l (by simp)
  have hlb : 2 ≤ l ∧ l ≤ n - 2 := hcolb l (by simp)
  have hcond := interior_notlast_cond hn4 ha ham hm hL
  obtain ⟨hlh, hparts⟩ := interior_notlast_parts ha ham hL
  unfold CyclicCutRow
  have hsum := KLTRowDictionary241.sum_blockPerms_interior (n := n) (R := R ++ [l]) hnd hL
    (fun t τ => 2 * K3row n (s0 G q Q n) t *
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) + b / 3 * K1row n (s0 G q Q n) t)
  beta_reduce at hsum
  have e1 : ((List.range' a m).permutations'.map fun τ =>
      2 * K3row n (s0 G q Q n) (L ++ τ ++ (R ++ [l])) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) +
        b / 3 * K1row n (s0 G q Q n) (L ++ τ ++ (R ++ [l]))) =
      ((List.range' a m).permutations'.map fun τ =>
        2 * K3row n (s0 G q Q n) (L ++ τ ++ R ++ [l]) *
          (fun σ => CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n))) τ +
          b / 3 * K1row n (s0 G q Q n) (L ++ τ ++ R ++ [l])) :=
    List.map_congr_left fun τ _ => by simp
  rw [hsum, e1, cutBlockSum_eq n (s0 G q Q n)
      (fun σ => CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n))) (b / 3)
      (List.range' a m) hnd L R l,
    low_interior, show L ++ 0 :: (R ++ [l]) = (L ++ [0] ++ R) ++ [l] by simp,
    List.map_append, List.map_cons, List.map_nil, HardRowIdentities232.K3row_snoc,
    HardRowIdentities232.K1row_snoc,
    q_low_eq G q Q hn4 hne hnd hTb (mem_lowerWord_of_hard hne hTb (by omega) hlb.2 hlT) (by omega)]
  by_cases hC : l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ, σ₀.Perm (List.range' a m) ∧
      L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)
  · rw [ite_eq_left hC, ite_eq_left (hcond.mp hC), ite_eq_left (hcond.mp hC)]
    rcases hparts with ⟨hlt, hlp, hupp⟩ | ⟨hge, hlp, hupp⟩
    · have hsupp : L ++ (List.range' a m).reverse ++ R ∈
          shuffles (lowerBlock l) (upperBlock n l) :=
        support_of_mem_parts hC.2 (by rw [hlp, hupp, shuffles_nil_left]; exact List.mem_singleton_self _)
      have heta : (eta n l : K) =
          (eta (lowerN n (List.range' a m)) (relab n (List.range' a m) l) : K) :=
        eta_eq_of_mod (by
          rw [hrlo l (by omega) hlt, hN]
          obtain ⟨k, hk⟩ := hmodd
          omega)
      rw [hlp, hupp, shuffles_nil_left, List.map_singleton, List.sum_singleton,
        E_interior_notlast G q Q hn hn4 ha ham hmodd hsymm hKnull hTcut hL (Or.inr rfl)
          ⟨hlh, hsupp⟩ (hcond.mp hC), List.map_reverse, CayleyShuffleReverse.numer_reverse, heta]
      ring
    · have hsupp : L ++ List.range' a m ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) :=
        support_of_mem_parts hC.2 (by rw [hlp, hupp, shuffles_nil_right]; exact List.mem_singleton_self _)
      have heta : (eta n l : K) =
          (eta (lowerN n (List.range' a m)) (relab n (List.range' a m) l) : K) :=
        eta_eq_of_mod (by
          rw [hrhi l hge hlb.2, hN]
          obtain ⟨k, hk⟩ := hmodd
          omega)
      rw [hlp, hupp, shuffles_nil_right, List.map_singleton, List.sum_singleton,
        E_interior_notlast G q Q hn hn4 ha ham hmodd hsymm hKnull hTcut hL (Or.inl rfl)
          ⟨hlh, hsupp⟩ (hcond.mp hC), heta]
      ring
  · rw [ite_eq_right hC, ite_eq_right (mt hcond.mpr hC), ite_eq_right (mt hcond.mpr hC)]
    ring

end

/-! ### Q2. Start-zero anchored blocks `T = [1, 1 + m)` (`c₀.1 = 0`) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- **`E` on an anchored word of a start-zero block** (`T = [] ++ 1 :: [2, 2 + v)`): the upper and
the lower exponents agree. -/
theorem E_anchored_start (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n v : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (hv3 : v + 3 ≤ n)
    (hveven : Even v) {R : List ℕ} {l : ℕ}
    (hR : (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v).erase 1 ++ (R ++ [l]) ∈
      columns n)
    (hup : l ∈ hardLabels n ∧
      [] ++ List.range' 2 v ++ R ∈ shuffles (lowerBlock l) (upperBlock n l))
    (hlow : relab n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v) l ∈
        hardLabels (lowerN n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v)) ∧
      R.map (relab n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v)) ∈
        shuffles (lowerBlock (relab n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v) l))
          (upperBlock (lowerN n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v))
            (relab n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v) l))) :
    E n (s0 G q Q n) l ([] ++ List.range' 2 v ++ R ++ [l]) =
      E (lowerN n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v))
        (sLow G q Q n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v))
        (relab n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v) l)
        (R.map (relab n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v)) ++
          [relab n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v) l]) := by
  obtain ⟨hne, hnd, hTb, -⟩ := anchored_block_facts (n := n) (u := 0) (v := v) (by omega)
  obtain ⟨hr0, hrx⟩ := relab_anchored (n := n) (u := 0) (v := v) hn4 (by omega)
  have hN := lowerN_anchored (n := n) (u := 0) (v := v) (by omega)
  have herase := anchored_erase (n := n) (u := 0) (v := v) (by omega)
  have hLW := lowerWord_anchored (n := n) (u := 0) (v := v) hn4 (by omega)
  obtain ⟨hl1, hl2, -, -, -⟩ := anchored_data (u := 0) hn4 (by omega) hR
  have hR' : [] ++ (List.range' (n - 1 - 0) 0 ++ List.range' 2 v) ++ (R ++ [l]) ∈ columns n := by
    rw [List.nil_append, ← herase]
    exact hR
  obtain ⟨hcolb, -, hRT⟩ := column_letters hR'
  have hRrange : ∀ x ∈ R ++ [l], v + 2 ≤ x ∧ x ≤ n - 2 - 0 := by
    intro x hx
    have hb := hcolb x (List.mem_append_right _ hx)
    have hnT := hRT x hx
    simp only [List.mem_append, List.mem_range'_1, not_or] at hnT
    omega
  have hc : ([], (R ++ [l]) ++ [n - 1]) ∈
      cwords n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v) :=
    mem_cwords.mpr ⟨_, List.mem_permutations'.mpr (List.Perm.refl _), _, hR, by
      rw [herase]
      simp⟩
  have hcolL := low_mem_columns hn4 hne hnd hTb hc
  rw [low_anchored] at hcolL
  have hcolU : [] ++ List.range' 2 v ++ R ++ [l] ∈ columns n := by
    simpa [List.append_assoc] using hR'
  set T := List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v with hTdef
  have hlw : ∀ x, v + 2 ≤ x → x ≤ n - 2 - 0 → x ∈ lowerWord n T := by
    intro x h1 h2
    rw [hLW, List.mem_cons, List.mem_range'_1]
    omega
  have hw : ∀ x ∈ R ++ [l], x ∈ lowerWord n T ∧ x ≠ 0 := fun x hx =>
    ⟨hlw x (hRrange x hx).1 (hRrange x hx).2, by have := (hRrange x hx).1; omega⟩
  have hn' : Even (lowerN n T) := by
    rw [hN]
    obtain ⟨k, hk⟩ := hn
    obtain ⟨j, hj⟩ := hveven
    exact ⟨k - j, by omega⟩
  have hn4' : 4 ≤ lowerN n T := by rw [hN]; omega
  -- `fullIntervalL`
  have hFI : CanonicalIntervalPhase133.fullIntervalL (lowerN n T) (sLow G q Q n T) =
      CanonicalIntervalPhase133.fullIntervalL n (s0 G q Q n) -
        2 * ((List.range' 2 v).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum := by
    have e1 : sLow G q Q n T 1 (lowerN n T) =
        s0 G q Q n 1 n +
          ((List.range' 2 v).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum := by
      rw [sLow_last _ _ _ _ _ _ (by omega), s0_last _ _ _ _ _ (by omega)]
      have h := q_low_zero G q Q hn4 hne hnd hTb
      rw [hr0] at h
      change DiskKernelRows.q (lowerN n T) (sLow G q Q n T) 1 =
        DiskKernelRows.q n (s0 G q Q n) 1 + _
      rw [h, hTdef]
      simp
    have e2 : (List.range' (v + 2) (n - 3 - v)).map (relab n T) = List.range' 2 (n - 3 - v) :=
      map_rangeFrom_shift (fun x h1 h2 => by rw [hrx x h1 (by omega)]; omega)
    have hHL' : hardLabels (lowerN n T) = (List.range' (v + 2) (n - 3 - v)).map (relab n T) := by
      rw [e2, hardLabels, hN, show n - 0 - v - 3 = n - 3 - v by omega]
    have hHL : hardLabels n = List.range' 2 v ++ List.range' (v + 2) (n - 3 - v) := by
      rw [hardLabels, rangeFrom_append_eq (s := 2) (x := v) (t := v + 2) (y := n - 3 - v)
        (z := n - 3) (by omega) (by omega)]
    unfold CanonicalIntervalPhase133.fullIntervalL
    rw [e1, hHL', hHL, sum_q_low G q Q hn4 hne hnd hTb (A := List.range' (v + 2) (n - 3 - v))
        (fun x hx => by
          rw [List.mem_range'_1] at hx
          exact ⟨hlw x (by omega) (by omega), by omega⟩),
      List.map_append, List.sum_append]
    ring
  -- the lower block of `ℓ`
  have hlbs : ((lowerBlock (relab n T l)).map fun i =>
      DiskKernelRows.q (lowerN n T) (sLow G q Q n T) i).sum =
      ((lowerBlock l).map fun i => DiskKernelRows.q n (s0 G q Q n) i).sum -
        ((List.range' 2 v).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum := by
    have hlb' : lowerBlock (l - v) = (List.range' (v + 2) (l - 2 - v)).map (relab n T) := by
      rw [map_rangeFrom_shift (s := 2) fun x h1 h2 => by
        rw [hrx x h1 (by omega)]
        omega]
      show List.range' 2 (l - v - 2) = _
      rw [show l - v - 2 = l - 2 - v by omega]
    have hlo : lowerBlock l = List.range' 2 v ++ List.range' (v + 2) (l - 2 - v) := by
      show List.range' 2 (l - 2) = _
      rw [rangeFrom_append_eq (s := 2) (x := v) (t := v + 2) (y := l - 2 - v) (z := l - 2)
        (by omega) (by omega)]
    rw [hrx l hl1 hl2, hlb', hlo, sum_q_low G q Q hn4 hne hnd hTb
        (A := List.range' (v + 2) (l - 2 - v)) (fun x hx => by
        rw [List.mem_range'_1] at hx
        exact ⟨hlw x (by omega) (by omega), by omega⟩),
      List.map_append, List.sum_append]
    ring
  have hql : DiskKernelRows.q (lowerN n T) (sLow G q Q n T) (relab n T l) =
      DiskKernelRows.q n (s0 G q Q n) l :=
    q_low_eq G q Q hn4 hne hnd hTb (hw l (by simp)).1 (hw l (by simp)).2
  -- the Θ sums
  have hθU : CanonicalIntervalPhase133.thetaSum n (s0 G q Q n) ([] ++ List.range' 2 v ++ R ++ [l]) =
      invSum (s0 G q Q n) (R ++ [l]) := by
    rw [thetaSum_eq_invSum _ _ _ (List.mem_permutations'.mp hcolU),
      show [] ++ List.range' 2 v ++ R ++ [l] = List.range' 2 v ++ (R ++ [l]) by simp,
      invSum_append, invSum_of_increasing _ List.pairwise_lt_range']
    have hx : crossInv (s0 G q Q n) (List.range' 2 v) (R ++ [l]) = 0 := by
      unfold crossInv
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      refine List.sum_eq_zero fun z' hz' => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz'
      rw [List.mem_range'_1] at hx
      have := (hRrange y hy).1
      exact ite_eq_right (show ¬ y < x by omega)
    rw [hx]
    ring
  have hθL : CanonicalIntervalPhase133.thetaSum (lowerN n T) (sLow G q Q n T)
      (R.map (relab n T) ++ [relab n T l]) = invSum (s0 G q Q n) (R ++ [l]) := by
    rw [show R.map (relab n T) ++ [relab n T l] = (R ++ [l]).map (relab n T) by simp,
      thetaSum_eq_invSum _ _ _ (List.mem_permutations'.mp hcolL)]
    refine invSum_map (fun x hx y hy => ?_) (fun x hx y hy =>
      sLow_hard G q Q hn4 hne hnd hTb (hw y hy).1 (hw x hx).1 (hw y hy).2 (hw x hx).2)
    rw [hrx x (hRrange x hx).1 (hRrange x hx).2, hrx y (hRrange y hy).1 (hRrange y hy).2]
    have := (hRrange x hx).1
    have := (hRrange y hy).1
    omega
  rw [CanonicalIntervalPhase133.E_on_support_theta_full n l hn hn4 hup.1 (s0 G q Q n) _ hup.2,
    CanonicalIntervalPhase133.E_on_support_theta_full _ _ hn' hn4' hlow.1 (sLow G q Q n T) _
      hlow.2, hFI, hlbs, hql, hθU, hθL]
  ring

omit [CharZero K] in
/-- **`CyclicCutRow` at an anchored contracted word of a start-zero block** (`c₀.1 = 0`), for every
odd block size and every constant `b`. -/
theorem cutRow_anchored_start (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n v : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (hv3 : v + 3 ≤ n)
    (hveven : Even v) (b : K) {R : List ℕ} {l : ℕ}
    (hR : (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v).erase 1 ++ (R ++ [l]) ∈
      columns n) :
    CyclicCutRow G q Q n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v) b
      ([], (R ++ [l]) ++ [n - 1]) := by
  obtain ⟨hne, hnd, hTb, h1T⟩ := anchored_block_facts (n := n) (u := 0) (v := v) (by omega)
  obtain ⟨-, hrx⟩ := relab_anchored (n := n) (u := 0) (v := v) hn4 (by omega)
  have hN := lowerN_anchored (n := n) (u := 0) (v := v) (by omega)
  have herase := anchored_erase (n := n) (u := 0) (v := v) (by omega)
  have hLW := lowerWord_anchored (n := n) (u := 0) (v := v) hn4 (by omega)
  obtain ⟨hl1, hl2, hlp, hupp, hcond⟩ := anchored_data (u := 0) hn4 (by omega) hR
  have hndUV : (List.range' (n - 1 - 0) 0 ++ List.range' 2 v).Nodup := by
    rw [← herase]
    exact hnd.erase 1
  have hlw : l ∈ lowerWord n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v) := by
    rw [hLW, List.mem_cons, List.mem_range'_1]
    omega
  unfold CyclicCutRow
  have hsum := KLTRowDictionary241.sum_blockPerms_anchored (n := n) (R := R ++ [l]) hnd h1T hR
    (fun t τ => 2 * K3row n (s0 G q Q n) t *
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) + b / 3 * K1row n (s0 G q Q n) t)
  beta_reduce at hsum
  rw [herase] at hsum
  have e1 : ((List.range' (n - 1 - 0) 0 ++ List.range' 2 v).permutations'.map fun τ =>
      2 * K3row n (s0 G q Q n) (τ ++ (R ++ [l])) *
        CayleyTrees.numer (Matrix.toBilin' G) ((1 :: τ).map (k0 q Q n)) +
        b / 3 * K1row n (s0 G q Q n) (τ ++ (R ++ [l]))) =
      ((List.range' (n - 1 - 0) 0 ++ List.range' 2 v).permutations'.map fun τ =>
        2 * K3row n (s0 G q Q n) ([] ++ τ ++ R ++ [l]) *
          (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n))) τ +
          b / 3 * K1row n (s0 G q Q n) ([] ++ τ ++ R ++ [l])) :=
    List.map_congr_left fun τ _ => by simp
  rw [hsum, e1, cutBlockSum_eq n (s0 G q Q n)
      (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n))) (b / 3)
      _ hndUV [] R l,
    low_anchored,
    show List.map (relab n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v)) (R ++ [l]) =
      List.map (relab n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v)) R ++
        [relab n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v) l] by simp,
    HardRowIdentities232.K3row_snoc, HardRowIdentities232.K1row_snoc,
    q_low_eq G q Q hn4 hne hnd hTb hlw (by omega)]
  by_cases hC : l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ,
      σ₀.Perm (List.range' (n - 1 - 0) 0 ++ List.range' 2 v) ∧
        [] ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)
  · have hsh : shuffles (List.range' 2 v) (List.range' (n - 1 - 0) 0).reverse =
        [List.range' 2 v] := by
      rw [List.range'_zero, List.reverse_nil, shuffles_nil_right]
    have hsupp : [] ++ List.range' 2 v ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) :=
      support_of_mem_parts hC.2 (by rw [hlp, hupp, hsh]; exact List.mem_singleton_self _)
    have hNT : CayleyTrees.numer (Matrix.toBilin' G) ((1 :: List.range' 2 v).map (k0 q Q n)) =
        CayleyTrees.numer (Matrix.toBilin' G)
          ((List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v).map (k0 q Q n)) := by
      simp
    have heta : (eta n l : K) =
        (eta (lowerN n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v))
          (relab n (List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 v) l) : K) :=
      eta_eq_of_mod (by
        rw [hrx l hl1 hl2, hN]
        obtain ⟨j, hj⟩ := hveven
        omega)
    rw [ite_eq_left hC, ite_eq_left (hcond.mp hC), ite_eq_left (hcond.mp hC), hlp, hupp, hsh,
      List.map_singleton, List.sum_singleton,
      E_anchored_start G q Q hn hn4 hv3 hveven hR ⟨hC.1, hsupp⟩ (hcond.mp hC), hNT, heta]
    ring
  · rw [ite_eq_right hC, ite_eq_right (mt hcond.mpr hC), ite_eq_right (mt hcond.mpr hC)]
    ring

end

/-! ### R. Block-last interior words at `|T| = 3`; non-wrapping cyclic blocks (AC2) -/

section

theorem sum_rangeFrom_three {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : ℕ) :
    ((List.range' a 3).map f).sum = f a + f (a + 1) + f (a + 2) := by
  rw [show List.range' a 3 = [a, a + 1, a + 2] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

/-- A non-wrapping cyclic segment of the standard word is an interval. -/
theorem cseg_nonwrap {n : ℕ} (c₀ : ℕ × ℕ) (hnw : c₀.1 % (n - 2) + c₀.2 ≤ n - 2) :
    SourceDenominator.cseg (DiskSource.stdWord n) c₀ =
      List.range' (1 + c₀.1 % (n - 2)) c₀.2 := by
  have hlenW : (DiskSource.stdWord n).length = n - 2 := length_stdWord n
  have hrot := List.rotate_mod (DiskSource.stdWord n) c₀.1
  rw [hlenW] at hrot
  have hseg : SourceDenominator.cseg (DiskSource.stdWord n) c₀ =
      SourceDenominator.cseg (DiskSource.stdWord n) (c₀.1 % (n - 2), c₀.2) := by
    simp only [SourceDenominator.cseg]
    rw [hrot]
  rw [hseg, HardRowIdentities232.cseg_std_linear n _ _ hnw]

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`CyclicCutRow` at an interior block-last word, `|T| = 3`.** For `T = [a, a + 1, a + 2]` and
`c = (1 :: L, [n − 1])`, with 234's constant `b = e3 s₀ a (a+1) (a+2) = s₀(a,a+1) s₀(a+1,a+2) s₀(a+2,a)`:
the four supported orderings `[a+2,a+1,a]`, `[a,a+2,a+1]`, `[a+2,a,a+1]`, `[a,a+1,a+2]` have exponents
`E_low + Δ` (`E_interior_last_of_mem`), and the resulting polynomial identity holds modulo the cut
`s₀(a,a+1) + s₀(a+1,a+2) + s₀(a,a+2) = 0` (the quotient is an explicit polynomial). -/
theorem cutRow_interior_last_three (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (ha : 2 ≤ a)
    (ham : a + 3 ≤ n - 1)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G ((List.range' a 3).map (k0 q Q n)).sum
      ((List.range' a 3).map (k0 q Q n)).sum = 0)
    {L : List ℕ} (hL : L ++ List.range' a 3 ++ [] ∈ columns n) :
    CyclicCutRow G q Q n (List.range' a 3) (e3 (s0 G q Q n) a (a + 1) (a + 2))
      (1 :: L, [] ++ [n - 1]) := by
  have hmodd : Odd 3 := ⟨1, by norm_num⟩
  have hm : 1 ≤ 3 := by norm_num
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  obtain ⟨-, hr0, -⟩ := relab_interior hn4 ha ham hm
  have hN := lowerN_rangeFrom n a 3
  have hcL := interior_last_condL hn4 ha ham hm hL
  -- null legs, the on-shell cut, symmetric table
  have hnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (k0 q Q n i) (k0 q Q n i) = 0 := fun i h1 h2 => by
    rw [HardRowIdentities232.k0_hard q Q h1 h2]
    exact hKnull i h1 h2
  have hnx := hnull a (by omega) (by omega)
  have hny := hnull (a + 1) (by omega) (by omega)
  have hnz := hnull (a + 2) (by omega) (by omega)
  have hB : s0 G q Q n a (a + 1) + s0 G q Q n (a + 1) (a + 2) + s0 G q Q n a (a + 2) = 0 := by
    have h3 : CayleyTrees.prop (Matrix.toBilin' G)
        [k0 q Q n a, k0 q Q n (a + 1), k0 q Q n (a + 2)] = 0 := hTcut
    rw [HardRowIdentities232.prop_three_null _ hsymm hnx hny hnz] at h3
    rw [HardRowIdentities232.s0_eq, HardRowIdentities232.s0_eq, HardRowIdentities232.s0_eq]
    linear_combination h3
  have hsym20 : s0 G q Q n (a + 2) a = s0 G q Q n a (a + 2) := by
    rw [HardRowIdentities232.s0_eq, HardRowIdentities232.s0_eq, hsymm]
  -- the Cayley numerators of the four orderings and of `T`
  have hn1 : CayleyTrees.numer (Matrix.toBilin' G)
      [k0 q Q n (a + 2), k0 q Q n (a + 1), k0 q Q n a] = -s0 G q Q n a (a + 2) := by
    rw [HardRowIdentities232.numer_three_null _ hsymm hnz hnx, ← hsym20,
      HardRowIdentities232.s0_eq]
  have hn2 : CayleyTrees.numer (Matrix.toBilin' G)
      [k0 q Q n a, k0 q Q n (a + 2), k0 q Q n (a + 1)] = -s0 G q Q n a (a + 1) := by
    rw [HardRowIdentities232.numer_three_null _ hsymm hnx hny, HardRowIdentities232.s0_eq]
  have hn3 : CayleyTrees.numer (Matrix.toBilin' G)
      [k0 q Q n (a + 2), k0 q Q n a, k0 q Q n (a + 1)] = -s0 G q Q n (a + 1) (a + 2) := by
    rw [HardRowIdentities232.numer_three_null _ hsymm hnz hny, HardRowIdentities232.s0_eq,
      hsymm (k0 q Q n (a + 2)) (k0 q Q n (a + 1))]
  have hn4' : CayleyTrees.numer (Matrix.toBilin' G)
      [k0 q Q n a, k0 q Q n (a + 1), k0 q Q n (a + 2)] = -s0 G q Q n a (a + 2) := by
    rw [HardRowIdentities232.numer_three_null _ hsymm hnx hnz, HardRowIdentities232.s0_eq]
  have hnT : CayleyTrees.numer (Matrix.toBilin' G) ((List.range' a 3).map (k0 q Q n)) =
      -s0 G q Q n a (a + 2) := hn4'
  -- inversion sums of the four orderings
  have hlt1 : a + 1 < a + 2 := by omega
  have hlt2 : a < a + 2 := by omega
  have hlt3 : a < a + 1 := by omega
  have hnl1 : ¬ a + 2 < a := by omega
  have hnl2 : ¬ a + 1 < a := by omega
  have hnl3 : ¬ a + 2 < a + 1 := by omega
  have hi1 : invSum (s0 G q Q n) [a + 2, a + 1, a] =
      s0 G q Q n (a + 1) (a + 2) + s0 G q Q n a (a + 2) + s0 G q Q n a (a + 1) := by
    simp only [invSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlt1, hlt2,
      hlt3, ↓reduceIte]
    ring
  have hi2 : invSum (s0 G q Q n) [a, a + 2, a + 1] = s0 G q Q n (a + 1) (a + 2) := by
    simp only [invSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlt1, hnl1,
      hnl2, ↓reduceIte]
    ring
  have hi3 : invSum (s0 G q Q n) [a + 2, a, a + 1] =
      s0 G q Q n a (a + 2) + s0 G q Q n (a + 1) (a + 2) := by
    simp only [invSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlt1, hlt2,
      hnl2, ↓reduceIte]
    ring
  have hi4 : invSum (s0 G q Q n) [a, a + 1, a + 2] = 0 := by
    simp only [invSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hnl1, hnl2,
      hnl3, ↓reduceIte]
    ring
  -- the 029 signs
  have hηa : (eta n a : K) = (eta (lowerN n (List.range' a 3)) a : K) :=
    eta_eq_of_mod (by rw [hN]; omega)
  have hηb : (eta n (a + 1) : K) = -(eta (lowerN n (List.range' a 3)) a : K) := by
    rw [← eta_mul_sign (K := K) (n := n) (l := a + 1) (j := 1)
      (n' := lowerN n (List.range' a 3)) (l' := a) (by rw [hN]; omega)]
    ring
  have hηc : (eta n (a + 2) : K) = (eta (lowerN n (List.range' a 3)) a : K) :=
    eta_eq_of_mod (by rw [hN]; omega)
  -- the group of orderings ending with `l`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → K, ∀ l, Φ l =
      ((shuffles (List.range' a (l - a)) (List.range' (l + 1) (a + 3 - 1 - l)).reverse).map
        fun σ => 2 * ((eta n l : K) * (-(DiskKernelRows.q n (s0 G q Q n) l) *
            (E (lowerN n (List.range' a 3)) (sLow G q Q n (List.range' a 3)) a
                (L.map (relab n (List.range' a 3)) ++ [a]) +
              ((List.range' (l + 1) (a + 3 - 1 - l)).map fun x =>
                DiskKernelRows.q n (s0 G q Q n) x).sum -
              ((List.range' a (l - a)).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum +
              invSum (s0 G q Q n) (σ ++ [l])) ^ 2 / 2 -
            DiskKernelRows.q n (s0 G q Q n) l ^ 3 / 6)) *
          CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n)) +
        e3 (s0 G q Q n) a (a + 1) (a + 2) / 3 *
          ((eta n l : K) * DiskKernelRows.q n (s0 G q Q n) l)).sum :=
    ⟨_, fun l => rfl⟩
  have key : ∀ l ∈ List.range' a 3,
      (((List.range' a 3).erase l).permutations'.map fun σ =>
        2 * K3row n (s0 G q Q n) (L ++ (σ ++ [l]) ++ []) *
            CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n)) +
          e3 (s0 G q Q n) a (a + 1) (a + 2) / 3 *
            K1row n (s0 G q Q n) (L ++ (σ ++ [l]) ++ [])).sum =
      if L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + 3) (n - 1 - a - 3)).reverse then
        Φ l else 0 := by
    intro l hl
    obtain ⟨hlp, hupp, hcond⟩ := interior_last_data ha ham hL hl
    have e1 : (((List.range' a 3).erase l).permutations'.map fun σ =>
        2 * K3row n (s0 G q Q n) (L ++ (σ ++ [l]) ++ []) *
            CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n)) +
          e3 (s0 G q Q n) a (a + 1) (a + 2) / 3 *
            K1row n (s0 G q Q n) (L ++ (σ ++ [l]) ++ [])) =
        (((List.range' a 3).erase l).permutations'.map fun σ =>
          2 * K3row n (s0 G q Q n) (L ++ σ ++ [] ++ [l]) *
              (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n))) σ +
            e3 (s0 G q Q n) a (a + 1) (a + 2) / 3 *
              K1row n (s0 G q Q n) (L ++ σ ++ [] ++ [l])) :=
      List.map_congr_left fun σ _ => by simp
    rw [e1, cutBlockSum_eq n (s0 G q Q n)
      (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n)))
      (e3 (s0 G q Q n) a (a + 1) (a + 2) / 3) _ (hnd.erase l) L [] l]
    by_cases hC : L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + 3) (n - 1 - a - 3)).reverse
    · rw [ite_eq_left hC, ite_eq_left (hcond.mpr hC), hlp, hupp, hΦ]
      refine congrArg List.sum (List.map_congr_left fun σ hσ => ?_)
      rw [E_interior_last_of_mem G q Q hn hn4 ha ham hmodd hL hC hl hσ]
    · rw [ite_eq_right hC, ite_eq_right (mt hcond.mp hC)]
  unfold CyclicCutRow
  have hsum := KLTRowDictionary241.sum_blockPerms_interior (n := n) (R := []) hnd hL
    (fun t τ => 2 * K3row n (s0 G q Q n) t *
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) +
      e3 (s0 G q Q n) a (a + 1) (a + 2) / 3 * K1row n (s0 G q Q n) t)
  beta_reduce at hsum
  rw [hsum, sum_perms_last _ hnd hne, List.map_congr_left key, low_interior, List.map_append,
    List.map_cons, List.map_nil, hr0, HardRowIdentities232.K3row_snoc,
    HardRowIdentities232.K1row_snoc]
  have hq := q_low_zero G q Q hn4 hne hnd hTb
  rw [hr0] at hq
  rw [hq]
  by_cases hC : L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + 3) (n - 1 - a - 3)).reverse
  · rw [ite_eq_left (hcL.mpr hC), ite_eq_left (hcL.mpr hC)]
    simp only [hC, ↓reduceIte, sum_rangeFrom_three]
    rw [hΦ a, hΦ (a + 1), hΦ (a + 2)]
    rw [show a - a = 0 from Nat.sub_self a, show a + 3 - 1 - a = 2 by omega,
      show a + 1 - a = 1 by omega, show a + 3 - 1 - (a + 1) = 1 by omega,
      show a + 2 - a = 2 by omega, show a + 3 - 1 - (a + 2) = 0 by omega,
      List.range'_zero, List.range'_zero,
      show List.range' (a + 1) 2 = [a + 1, a + 2] from rfl, show List.range' a 1 = [a] from rfl,
      show List.range' (a + 1 + 1) 1 = [a + 2] from rfl,
      show List.range' a 2 = [a, a + 1] from rfl,
      show ([a + 1, a + 2] : List ℕ).reverse = [a + 2, a + 1] from rfl,
      show ([a + 2] : List ℕ).reverse = [a + 2] from rfl, List.reverse_nil,
      shuffles_nil_left, shuffles_nil_right,
      show shuffles [a] [a + 2] = [[a, a + 2], [a + 2, a]] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
      List.nil_append, hi1, hi2, hi3, hi4, hn1, hn2, hn3, hn4']
    rw [hηa, hηb, hηc, hnT]
    simp only [e3]
    rw [hsym20]
    set E0 := E (lowerN n (List.range' a 3)) (sLow G q Q n (List.range' a 3)) a
      (L.map (relab n (List.range' a 3)) ++ [a]) with hE0
    set et := (eta (lowerN n (List.range' a 3)) a : K) with het
    set qx := DiskKernelRows.q n (s0 G q Q n) a with hqx
    set qy := DiskKernelRows.q n (s0 G q Q n) (a + 1) with hqy
    set qz := DiskKernelRows.q n (s0 G q Q n) (a + 2) with hqz
    set sxy := s0 G q Q n a (a + 1) with hsxy
    set syz := s0 G q Q n (a + 1) (a + 2) with hsyz
    set sxz := s0 G q Q n a (a + 2) with hsxz
    linear_combination (-et * (3 * E0 ^ 2 * qy - 6 * E0 * qx * qy - 6 * E0 * qx * sxz +
      6 * E0 * qy * qz + 6 * E0 * qy * syz + 3 * qx ^ 2 * qy - 6 * qx * qy * qz -
      6 * qx * qy * sxz - 6 * qx * qy * syz - 6 * qx * qz * sxz - 3 * qx * sxy * sxz -
      3 * qx * sxz ^ 2 - 3 * qx * sxz * syz + qy ^ 3 + 3 * qy * qz ^ 2 + 6 * qy * qz * syz +
      3 * qy * sxz * syz + 3 * qy * syz ^ 2) / 3) * hB
  · rw [ite_eq_right (mt hcL.mp hC), ite_eq_right (mt hcL.mp hC)]
    simp only [hC, ↓reduceIte, sum_rangeFrom_three, add_zero, mul_zero]

omit [CharZero K] in
/-- **AC2 (every word except the block-last interior words), non-wrapping blocks, every odd
`|T₀|`, every `b`.** For a non-wrapping cyclic block (`c₀.1 mod (n − 2) + c₀.2 ≤ n − 2`), 234's
`CyclicCutRow` holds at every contracted word `c` with `c.2 ≠ [n − 1]` (interior words whose
column continues after the block, and all anchored words, which then have `c₀.1 ≡ 0`). -/
theorem cyclicCutRow_of_cut_offLast (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hTodd : Odd (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hnw : c₀.1 % (n - 2) + c₀.2 ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum = 0) (b : K) :
    ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀), c.2 ≠ [n - 1] →
      CyclicCutRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) b c := by
  rw [cseg_nonwrap c₀ hnw] at hTodd hTcut ⊢
  generalize c₀.1 % (n - 2) = j at hTodd hTcut hnw ⊢
  generalize c₀.2 = m at hTodd hTcut hnw ⊢
  rw [List.length_range'] at hTodd
  have hm1 : 1 ≤ m := hTodd.pos
  intro c hc hcl
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hA : List.range' (1 + 0) m = List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 (m - 1) :=
      (rangeFrom_one_cons hm1).trans rfl
    rw [hA] at hc ⊢
    obtain ⟨hne, -, hTb, h1T⟩ := anchored_block_facts (n := n) (u := 0) (v := m - 1) (by omega)
    rcases KLTRowDictionary241.cwords_cases hn4 hne hTb hc with ⟨h1, -⟩ | ⟨-, R, rfl, hR⟩
    · exact absurd h1T h1
    · rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
      · exact (hcl (by simp)).elim
      · rw [List.concat_eq_append] at hR ⊢
        have hveven : Even (m - 1) := by
          obtain ⟨k, hk⟩ := hTodd
          exact ⟨k, by omega⟩
        exact cutRow_anchored_start G q Q hn hn4 (by omega) hveven b hR
  · obtain ⟨hne, -, hTb⟩ := interior_block_facts (n := n) (a := 1 + j) (m := m) (by omega)
      (by omega) hm1
    rcases KLTRowDictionary241.cwords_cases hn4 hne hTb hc with ⟨-, L, R, rfl, hL⟩ | ⟨h1, -⟩
    · rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
      · exact (hcl (by simp)).elim
      · rw [List.concat_eq_append] at hL ⊢
        exact cutRow_interior_notlast G q Q hn hn4 (by omega) (by omega) hTodd hsymm hKnull hTcut
          b hL
    · rw [List.mem_range'_1] at h1
      omega

/-- **AC2 at `|T₀| = 3`: 234's `CyclicCutRow` on every contracted word of a non-wrapping block**,
with 234's constant `b = e3 s₀ a₁ a₂ a₃` (`T₀ = [a₁, a₂, a₃]`). -/
theorem cyclicCutRow_of_cut_three (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hnw : c₀.1 % (n - 2) + c₀.2 ≤ n - 2) {a₁ a₂ a₃ : ℕ}
    (hT : SourceDenominator.cseg (DiskSource.stdWord n) c₀ = [a₁, a₂, a₃])
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum = 0) :
    ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      CyclicCutRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀)
        (e3 (s0 G q Q n) a₁ a₂ a₃) c := by
  rw [cseg_nonwrap c₀ hnw] at hT hTcut ⊢
  generalize c₀.1 % (n - 2) = j at hT hTcut hnw ⊢
  generalize c₀.2 = m at hT hTcut hnw ⊢
  have hm : m = 3 := by simpa using congrArg List.length hT
  subst hm
  rw [show List.range' (1 + j) 3 = [1 + j, 1 + j + 1, 1 + j + 2] from rfl, List.cons.injEq,
    List.cons.injEq, List.cons.injEq] at hT
  obtain ⟨rfl, rfl, rfl, -⟩ := hT
  intro c hc
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hA : List.range' (1 + 0) 3 = List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 2 := rfl
    rw [hA] at hc ⊢
    obtain ⟨hne, -, hTb, h1T⟩ := anchored_block_facts (n := n) (u := 0) (v := 2) (by omega)
    rcases KLTRowDictionary241.cwords_cases hn4 hne hTb hc with ⟨h1, -⟩ | ⟨-, R, rfl, hR⟩
    · exact absurd h1T h1
    · rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
      · exfalso
        have hl := (List.mem_permutations'.mp hR).length_eq
        rw [anchored_erase (n := n) (u := 0) (v := 2) (by omega), List.append_nil,
          List.length_append, List.length_range', List.length_range', hardLabels,
          List.length_range'] at hl
        obtain ⟨k, hk⟩ := hn
        omega
      · rw [List.concat_eq_append] at hR ⊢
        exact cutRow_anchored_start G q Q hn hn4 (by omega) ⟨1, rfl⟩ _ hR
  · obtain ⟨hne, -, hTb⟩ := interior_block_facts (n := n) (a := 1 + j) (m := 3) (by omega)
      (by omega) (by norm_num)
    rcases KLTRowDictionary241.cwords_cases hn4 hne hTb hc with ⟨-, L, R, rfl, hL⟩ | ⟨h1, -⟩
    · rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
      · exact cutRow_interior_last_three G q Q hn hn4 (by omega) (by omega) hsymm hKnull hTcut hL
      · rw [List.concat_eq_append] at hL ⊢
        exact cutRow_interior_notlast G q Q hn hn4 (by omega) (by omega) ⟨1, by norm_num⟩ hsymm
          hKnull hTcut _ hL
    · rw [List.mem_range'_1] at h1
      omega

end

end

end YMEYM.CyclicRowFactorisation243
