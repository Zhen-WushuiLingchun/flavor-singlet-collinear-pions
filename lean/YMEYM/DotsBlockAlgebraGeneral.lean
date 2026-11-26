import YMEYM.FunctionalRowDefs246
import YMEYM.ShuffleBridge126
import YMEYM.CanonicalIntervalPhase133

/-!
# 248 (helper) — block algebra of the 079/081 recursion for a general block

Pure field algebra of the division-free recursion of 240 (`linearRec`, `Bv`, `Cv`, `Pv`), for a block
`T` of arbitrary length inserted at a marker letter `κ` of a lower word. The block weight `f` is an
arbitrary shuffle-primitive function (`DiskShufflePrimitive.Primitive`); no kinematics, no
genericity, no BG residue.

Theorem 1 remains OPEN. Author-side development, not accepted. No paper statement is proved.
-/

set_option autoImplicit false

namespace YMEYM.DotsBlockAlgebraGeneral

noncomputable section

open DiskTwoCurrentLinear DiskKernelRows DiskShufflePrimitive
open TDomainFactorisation240.BlockAlgebra

variable {K : Type*} [Field K]

/-! ### A. Sums over the orderings of a block -/

theorem permsNodup {S : List ℕ} (hS : S.Nodup) : S.permutations'.Nodup :=
  (List.permutations_perm_permutations' S).nodup_iff.mp (List.nodup_permutations S hS)

/-- Weighted sum over the fillings `τ` of the block `T`. -/
def WS (T : List ℕ) (f : List ℕ → K) (F : List ℕ → K) : K :=
  (T.permutations'.map fun τ => F τ * f τ).sum

section
variable (T : List ℕ) (f : List ℕ → K)

theorem WS_add (F G : List ℕ → K) : WS T f (fun τ => F τ + G τ) = WS T f F + WS T f G := by
  unfold WS
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro τ _
  ring

theorem WS_sub (F G : List ℕ → K) : WS T f (fun τ => F τ - G τ) = WS T f F - WS T f G := by
  unfold WS
  induction T.permutations' with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem WS_mul (c : K) (F : List ℕ → K) : WS T f (fun τ => c * F τ) = c * WS T f F := by
  unfold WS
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro τ _
  ring

theorem WS_neg (F : List ℕ → K) : WS T f (fun τ => -F τ) = -WS T f F := by
  have h := WS_mul T f (-1) F
  simp only [neg_one_mul] at h
  exact h

theorem WS_ite (P : Prop) [Decidable P] (F : List ℕ → K) :
    WS T f (fun τ => if P then F τ else 0) = if P then WS T f F else 0 := by
  by_cases h : P
  · simp [h]
  · simp [h, WS]

theorem WS_congr (F G : List ℕ → K) (h : ∀ τ, τ.Perm T → F τ = G τ) :
    WS T f F = WS T f G := by
  unfold WS
  congr 1
  apply List.map_congr_left
  intro τ hτ
  rw [h τ (List.mem_permutations'.mp hτ)]

theorem WS_zero (F : List ℕ → K) (h : ∀ τ, τ.Perm T → F τ = 0) : WS T f F = 0 := by
  rw [WS_congr T f F (fun _ => 0) h]
  simp [WS]

theorem WS_point (hT : T.Nodup) {σ : List ℕ} (hσ : σ.Perm T) (c : K) :
    WS T f (fun τ => if σ = τ then c else 0) = c * f σ := by
  unfold WS
  rw [← List.sum_toFinset _ (permsNodup hT)]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (List.mem_toFinset.mpr (List.mem_permutations'.mpr hσ))]

end

theorem sum_flatMap_map {α β : Type*} (S : List α) (h : α → List β) (F : β → K) :
    ((S.flatMap h).map F).sum = (S.map fun y => ((h y).map F).sum).sum := by
  induction S with
  | nil => simp
  | cons a S ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; simp

/-- Head decomposition of the orderings of a duplicate-free nonempty block. -/
theorem perms_head_perm {S : List ℕ} (hS : S.Nodup) (hne : S ≠ []) :
    S.permutations'.Perm (S.flatMap fun y => (S.erase y).permutations'.map (y :: ·)) := by
  have hnd : (S.flatMap fun y => (S.erase y).permutations'.map (y :: ·)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun y _ => (permsNodup (hS.erase y)).map List.cons_injective, ?_⟩
    refine hS.imp ?_
    intro a b hab w hw1 hw2
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw1
    obtain ⟨v, _, e⟩ := List.mem_map.mp hw2
    exact hab (List.cons.inj e).1.symm
  rw [List.perm_ext_iff_of_nodup (permsNodup hS) hnd]
  intro τ
  rw [List.mem_permutations', List.mem_flatMap]
  constructor
  · intro h
    cases τ with
    | nil => exact absurd (List.Perm.nil_eq h).symm hne
    | cons y u =>
      refine ⟨y, h.subset List.mem_cons_self, List.mem_map.mpr ⟨u, ?_, rfl⟩⟩
      rw [List.mem_permutations']
      simpa using h.erase y
  · rintro ⟨y, hy, hm⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    exact ((List.mem_permutations'.mp hu).cons y).trans (List.perm_cons_erase hy).symm

theorem sum_perms_head {S : List ℕ} (hS : S.Nodup) (hne : S ≠ []) (F : List ℕ → K) :
    (S.permutations'.map F).sum =
      (S.map fun y => ((S.erase y).permutations'.map fun u => F (y :: u)).sum).sum := by
  rw [((perms_head_perm hS hne).map F).sum_eq, sum_flatMap_map]
  congr 1
  apply List.map_congr_left
  intro y _
  rw [List.map_map]
  rfl

/-- The indicator of a duplicate-free list of orderings, summed over all orderings. -/
theorem sum_perms_ind {S : List ℕ} (hS : S.Nodup) {L : List (List ℕ)} (hL : L.Nodup)
    (hLS : ∀ u ∈ L, u.Perm S) (F : List ℕ → K) :
    (S.permutations'.map fun τ => if τ ∈ L then F τ else 0).sum = (L.map F).sum := by
  rw [← List.sum_toFinset _ (permsNodup hS), ← List.sum_toFinset _ hL, ← Finset.sum_filter]
  congr 1
  ext τ
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations']
  exact ⟨fun h => h.2, fun h => ⟨hLS τ h, h⟩⟩

theorem sum_perms_perm {S S' : List ℕ} (h : S.Perm S') (F : List ℕ → K) :
    (S.permutations'.map F).sum = (S'.permutations'.map F).sum :=
  (h.permutations'.map F).sum_eq

/-! ### B. Shuffles: cons and snoc membership, reversal -/

theorem mem_shuffles_cons (A B w : List ℕ) (r : ℕ) :
    r :: w ∈ shuffles A B ↔
      (∃ A', A = r :: A' ∧ w ∈ shuffles A' B) ∨ (∃ B', B = r :: B' ∧ w ∈ shuffles A B') := by
  cases A with
  | nil =>
    cases B with
    | nil => simp
    | cons b B =>
      rw [shuffles_nil_left, List.mem_singleton]
      constructor
      · intro e
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact Or.inr ⟨w, rfl, by simp⟩
      · rintro (⟨A', h, _⟩ | ⟨B', e, h⟩)
        · exact absurd h (List.cons_ne_nil _ _).symm
        · obtain ⟨rfl, rfl⟩ := List.cons.inj e
          rw [shuffles_nil_left, List.mem_singleton] at h
          rw [h]
  | cons a A =>
    cases B with
    | nil =>
      rw [shuffles_nil_right, List.mem_singleton]
      constructor
      · intro e
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact Or.inl ⟨w, rfl, by simp⟩
      · rintro (⟨A', e, h⟩ | ⟨B', h, _⟩)
        · obtain ⟨rfl, rfl⟩ := List.cons.inj e
          rw [shuffles_nil_right, List.mem_singleton] at h
          rw [h]
        · exact absurd h (List.cons_ne_nil _ _).symm
    | cons b B =>
      rw [shuffles_cons_cons, List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨u, hu, e⟩ | ⟨u, hu, e⟩)
        · obtain ⟨rfl, rfl⟩ := List.cons.inj e
          exact Or.inl ⟨A, rfl, hu⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj e
          exact Or.inr ⟨B, rfl, hu⟩
      · rintro (⟨A', e, hu⟩ | ⟨B', e, hu⟩)
        · obtain ⟨rfl, rfl⟩ := List.cons.inj e
          exact Or.inl ⟨w, hu, rfl⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj e
          exact Or.inr ⟨w, hu, rfl⟩

open BraidedShuffleCoefficient102 in
theorem isListShuffle_reverse {U V P : List ℕ} (h : IsListShuffle U V P) :
    IsListShuffle U.reverse V.reverse P.reverse := by
  induction h with
  | nil => exact IsListShuffle.nil
  | takeLeft x _ ih =>
    simpa using CanonicalIntervalPhase133.shuffle_append ih
      (IsListShuffle.takeLeft x IsListShuffle.nil)
  | takeRight x _ ih =>
    simpa using CanonicalIntervalPhase133.shuffle_append ih
      (IsListShuffle.takeRight x IsListShuffle.nil)

theorem mem_shuffles_reverse (A B w : List ℕ) :
    w ∈ shuffles A B ↔ w.reverse ∈ shuffles A.reverse B.reverse := by
  rw [← ActualBGFolded126.listShuffle_iff_mem, ← ActualBGFolded126.listShuffle_iff_mem]
  constructor
  · exact isListShuffle_reverse
  · intro h
    simpa using isListShuffle_reverse h

theorem mem_shuffles_snoc (A B w : List ℕ) (r : ℕ) :
    w ++ [r] ∈ shuffles A B ↔
      (∃ A', A = A' ++ [r] ∧ w ∈ shuffles A' B) ∨ (∃ B', B = B' ++ [r] ∧ w ∈ shuffles A B') := by
  rw [mem_shuffles_reverse, List.reverse_append, List.reverse_singleton, List.singleton_append,
    mem_shuffles_cons]
  constructor
  · rintro (⟨A', e, h⟩ | ⟨B', e, h⟩)
    · refine Or.inl ⟨A'.reverse, ?_, ?_⟩
      · rw [← List.reverse_reverse A, e]
        simp
      · rw [mem_shuffles_reverse]
        simpa using h
    · refine Or.inr ⟨B'.reverse, ?_, ?_⟩
      · rw [← List.reverse_reverse B, e]
        simp
      · rw [mem_shuffles_reverse]
        simpa using h
  · rintro (⟨A', rfl, h⟩ | ⟨B', rfl, h⟩)
    · refine Or.inl ⟨A'.reverse, by simp, ?_⟩
      rw [mem_shuffles_reverse] at h
      exact h
    · refine Or.inr ⟨B'.reverse, by simp, ?_⟩
      rw [mem_shuffles_reverse] at h
      exact h

theorem shuffles_nodup_disj {A B : List ℕ} (h : (A ++ B).Nodup) : (shuffles A B).Nodup :=
  CanonicalRowSupport132.shuffles_nodup_of_disjoint A B fun _ hx hy =>
    List.disjoint_of_nodup_append h hx hy

/-! ### C. Letter maps avoiding a general block -/

/-- The letter map `g` fixes the anchor `1 ≠ κ`, is injective off the marker `κ`, and avoids the
block letters `T` there. -/
structure GoodB (g : ℕ → ℕ) (κ : ℕ) (T : List ℕ) : Prop where
  one : g 1 = 1
  one_ne : 1 ≠ κ
  inj : ∀ i j, i ≠ κ → j ≠ κ → g i = g j → i = j
  avoid : ∀ i, i ≠ κ → g i ∉ T

section
variable {g : ℕ → ℕ} {κ : ℕ} {T : List ℕ}

namespace GoodB

theorem toGood (G : GoodB g κ T) {w : ℕ} (hw : w ∈ T) : Good g κ w w w := by
  have h : ∀ i, i ≠ κ → g i ≠ w := fun i hi e => G.avoid i hi (by rw [e]; exact hw)
  exact ⟨G.one, G.one_ne, G.inj, h, h, h⟩

theorem ne_of_mem (G : GoodB g κ T) {i : ℕ} (hi : i ≠ κ) {r : ℕ} (hr : r ∈ T) : g i ≠ r :=
  fun e => G.avoid i hi (by rw [e]; exact hr)

theorem free (G : GoodB g κ T) {W : List ℕ} (hW : κ ∉ W) {r : ℕ} (hr : r ∈ T) :
    r ∉ W.map g := by
  intro h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact G.avoid a (fun e => hW (e ▸ ha)) hr

theorem map_inj (G : GoodB g κ T) {A B : List ℕ} (hA : κ ∉ A) (hB : κ ∉ B) :
    A.map g = B.map g ↔ A = B := by
  constructor
  · intro h
    induction A generalizing B with
    | nil => cases B with
      | nil => rfl
      | cons b B => simp at h
    | cons a A ih =>
      cases B with
      | nil => simp at h
      | cons b B =>
        simp only [List.map_cons, List.cons.injEq] at h
        have ha : a ≠ κ := fun e => hA (e ▸ List.mem_cons_self)
        have hb : b ≠ κ := fun e => hB (e ▸ List.mem_cons_self)
        rw [G.inj a b ha hb h.1, ih (fun m => hA (List.mem_cons_of_mem _ m))
          (fun m => hB (List.mem_cons_of_mem _ m)) h.2]
  · rintro rfl
    rfl

theorem E_getLast (G : GoodB g κ T) {σ : List ℕ} (hσ0 : σ ≠ []) (hσT : ∀ a ∈ σ, a ∈ T)
    {U : List ℕ} {a : ℕ} (ha : a ≠ κ) :
    (E g κ σ U).getLast? = some (g a) ↔ U.getLast? = some a := by
  cases U using List.reverseRecOn with
  | nil => rw [E_nil]; simp
  | append_singleton U b =>
    by_cases hb : b = κ
    · subst hb
      obtain ⟨σ', z, rfl⟩ : ∃ σ' z, σ = σ' ++ [z] :=
        ⟨σ.dropLast, σ.getLast hσ0, (List.dropLast_append_getLast hσ0).symm⟩
      rw [E_snoc_k, ← List.append_assoc, List.getLast?_concat, List.getLast?_concat]
      simp only [Option.some.injEq]
      exact ⟨fun e => absurd e.symm (G.ne_of_mem ha (hσT z (by simp))),
        fun e => absurd e.symm ha⟩
    · rw [E_snoc_ne hb]
      simp only [List.getLast?_concat, Option.some.injEq]
      exact ⟨G.inj b a hb ha, fun e => e ▸ rfl⟩

theorem E_head (G : GoodB g κ T) {σ : List ℕ} (hσ0 : σ ≠ []) (hσT : ∀ a ∈ σ, a ∈ T)
    {V : List ℕ} {a : ℕ} (ha : a ≠ κ) :
    (E g κ σ V).head? = some (g a) ↔ V.head? = some a := by
  cases V with
  | nil => rw [E_nil]; simp
  | cons b W =>
    by_cases hb : b = κ
    · subst hb
      obtain ⟨z, σ', rfl⟩ := List.exists_cons_of_ne_nil hσ0
      rw [E_cons_k]
      simp only [List.cons_append, List.head?_cons, Option.some.injEq]
      exact ⟨fun e => absurd e.symm (G.ne_of_mem ha (hσT z List.mem_cons_self)),
        fun e => absurd e.symm ha⟩
    · rw [E_cons_ne hb]
      simp only [List.head?_cons, Option.some.injEq]
      exact ⟨G.inj b a hb ha, fun e => e ▸ rfl⟩

theorem E_single (G : GoodB g κ T) {σ : List ℕ} (hσ0 : σ ≠ []) (hσT : ∀ a ∈ σ, a ∈ T)
    {V : List ℕ} {a : ℕ} (ha : a ≠ κ) : E g κ σ V = [g a] ↔ V = [a] := by
  cases V with
  | nil => rw [E_nil]; simp
  | cons b W =>
    by_cases hb : b = κ
    · subst hb
      obtain ⟨z, σ', rfl⟩ := List.exists_cons_of_ne_nil hσ0
      rw [E_cons_k]
      constructor
      · intro h
        simp only [List.cons_append, List.cons.injEq] at h
        exact absurd h.1.symm (G.ne_of_mem ha (hσT z List.mem_cons_self))
      · intro h
        simp only [List.cons.injEq] at h
        exact absurd h.1.symm ha
    · rw [E_cons_ne hb]
      simp only [List.cons.injEq]
      rw [E_eq_nil_iff hσ0]
      exact ⟨fun h => ⟨G.inj b a hb ha h.1, h.2⟩, fun h => ⟨h.1 ▸ rfl, h.2⟩⟩

/-- Injectivity of the block expansion for fillings of equal length; a marker in the source forces
equal fillings. -/
theorem E_inj (G : GoodB g κ T) {σ τ : List ℕ} (hl : σ.length = τ.length) (hσ0 : σ ≠ [])
    (hσT : ∀ a ∈ σ, a ∈ T) (hτT : ∀ a ∈ τ, a ∈ T) :
    ∀ A B : List ℕ, E g κ σ A = E g κ τ B → A = B ∧ (κ ∈ A → σ = τ) := by
  have hτ0 : τ ≠ [] := by
    rintro rfl
    exact hσ0 (List.eq_nil_of_length_eq_zero (by simpa using hl))
  intro A
  induction A with
  | nil =>
    intro B h
    rw [E_nil] at h
    have hB := (E_eq_nil_iff hτ0).mp h.symm
    exact ⟨hB.symm, fun m => absurd m List.not_mem_nil⟩
  | cons a A ih =>
    intro B h
    cases B with
    | nil =>
      rw [E_nil, E_eq_nil_iff hσ0] at h
      exact absurd h (List.cons_ne_nil _ _)
    | cons b B =>
      by_cases ha : a = κ <;> by_cases hb : b = κ
      · rw [ha, hb, E_cons_k, E_cons_k] at h
        obtain ⟨h1, h2⟩ := List.append_inj h hl
        obtain ⟨h3, -⟩ := ih B h2
        exact ⟨by rw [ha, hb, h3], fun _ => h1⟩
      · rw [ha, E_cons_k, E_cons_ne hb] at h
        obtain ⟨c, σ', rfl⟩ := List.exists_cons_of_ne_nil hσ0
        simp only [List.cons_append, List.cons.injEq] at h
        exact absurd h.1 (G.ne_of_mem hb (hσT c List.mem_cons_self)).symm
      · rw [hb, E_cons_ne ha, E_cons_k] at h
        obtain ⟨c, τ', rfl⟩ := List.exists_cons_of_ne_nil hτ0
        simp only [List.cons_append, List.cons.injEq] at h
        exact absurd h.1 (G.ne_of_mem ha (hτT c List.mem_cons_self))
      · rw [E_cons_ne ha, E_cons_ne hb] at h
        simp only [List.cons.injEq] at h
        have hab := G.inj a b ha hb h.1
        obtain ⟨h3, h4⟩ := ih B h.2
        refine ⟨by rw [hab, h3], fun m => ?_⟩
        rcases List.mem_cons.mp m with e | m
        · exact absurd e.symm ha
        · exact h4 m

end GoodB

theorem E_dropLastB {σ U : List ℕ} {a : ℕ} (ha : a ≠ κ) (h : U.getLast? = some a) :
    (E g κ σ U).dropLast = E g κ σ U.dropLast := by
  obtain ⟨W, rfl⟩ := List.getLast?_eq_some_iff.mp h
  rw [E_snoc_ne ha, List.dropLast_concat, List.dropLast_concat]

theorem E_tailB {σ V : List ℕ} {a : ℕ} (ha : a ≠ κ) (h : V.head? = some a) :
    (E g κ σ V).tail = E g κ σ V.tail := by
  obtain ⟨W, rfl⟩ := List.head?_eq_some_iff.mp h
  rw [E_cons_ne ha]
  rfl

/-- One step of the recursion off the marker, uniformly in the filling `τ` of the column. -/
theorem L_stepB (t : ℕ → ℕ → K) (G : GoodB g κ T) {σ : List ℕ} (hσ0 : σ ≠ [])
    (hσT : ∀ a ∈ σ, a ∈ T) {a : ℕ} (ha : a ≠ κ) (U V D : List ℕ) (hk : κ ∈ U ++ V)
    {τ : List ℕ} (hτl : σ.length = τ.length) (hτT : ∀ b ∈ τ, b ∈ T) :
    linearRec t (E g κ σ U) (E g κ σ V) (E g κ τ (D ++ [a])) =
      (if U.getLast? = some a then
          linearRec t (E g κ σ U.dropLast) (E g κ σ V) (E g κ τ D) else 0) +
        (if V.getLast? = some a then
          linearRec t (E g κ σ U) (E g κ σ V.dropLast) (E g κ τ D) else 0) -
        (if V.head? = some a then
          linearRec t (E g κ σ U) (E g κ σ V.tail) (E g κ τ D) else 0) +
        (if V = [a] ∧ U = D then
          (if σ = τ then wt (ctab t g κ σ) a U else 0) else 0) := by
  have hw : σ.head hσ0 ∈ T := hσT _ (List.head_mem hσ0)
  rw [E_snoc_ne ha, L_snoc]
  have e1 : (if (E g κ σ U).getLast? = some (g a) then
      linearRec t (E g κ σ U).dropLast (E g κ σ V) (E g κ τ D) else 0) =
      (if U.getLast? = some a then
        linearRec t (E g κ σ U.dropLast) (E g κ σ V) (E g κ τ D) else 0) := by
    by_cases h : U.getLast? = some a
    · rw [ite_eq_left ((G.E_getLast hσ0 hσT ha).mpr h), ite_eq_left h, E_dropLastB ha h]
    · rw [ite_eq_right (fun h' => h ((G.E_getLast hσ0 hσT ha).mp h')), ite_eq_right h]
  have e2 : (if (E g κ σ V).getLast? = some (g a) then
      linearRec t (E g κ σ U) (E g κ σ V).dropLast (E g κ τ D) else 0) =
      (if V.getLast? = some a then
        linearRec t (E g κ σ U) (E g κ σ V.dropLast) (E g κ τ D) else 0) := by
    by_cases h : V.getLast? = some a
    · rw [ite_eq_left ((G.E_getLast hσ0 hσT ha).mpr h), ite_eq_left h, E_dropLastB ha h]
    · rw [ite_eq_right (fun h' => h ((G.E_getLast hσ0 hσT ha).mp h')), ite_eq_right h]
  have e3 : (if (E g κ σ V).head? = some (g a) then
      linearRec t (E g κ σ U) (E g κ σ V).tail (E g κ τ D) else 0) =
      (if V.head? = some a then
        linearRec t (E g κ σ U) (E g κ σ V.tail) (E g κ τ D) else 0) := by
    by_cases h : V.head? = some a
    · rw [ite_eq_left ((G.E_head hσ0 hσT ha).mpr h), ite_eq_left h, E_tailB ha h]
    · rw [ite_eq_right (fun h' => h ((G.E_head hσ0 hσT ha).mp h')), ite_eq_right h]
  have hiff : (E g κ σ V = [g a] ∧ E g κ σ U = E g κ τ D) ↔ (V = [a] ∧ U = D ∧ σ = τ) := by
    constructor
    · rintro ⟨hV, hU⟩
      have hV' := (G.E_single hσ0 hσT ha).mp hV
      have hkU : κ ∈ U := by
        rcases List.mem_append.mp hk with h | h
        · exact h
        · rw [hV'] at h
          exact absurd (List.mem_singleton.mp h) (Ne.symm ha)
      obtain ⟨h1, h2⟩ := G.E_inj hτl hσ0 hσT hτT U D hU
      exact ⟨hV', h1, h2 hkU⟩
    · rintro ⟨hV, h1, h2⟩
      rw [h1, ← h2]
      exact ⟨(G.E_single hσ0 hσT ha).mpr hV, rfl⟩
  have e4 : (if E g κ σ V = [g a] ∧ E g κ σ U = E g κ τ D then
      wt t (g a) (E g κ σ U) else 0) =
      (if V = [a] ∧ U = D then (if σ = τ then wt (ctab t g κ σ) a U else 0) else 0) := by
    by_cases hc : V = [a] ∧ U = D ∧ σ = τ
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left ⟨hc.1, hc.2.1⟩, ite_eq_left hc.2.2,
        wt_E t _ (G.toGood hw) ha]
    · rw [ite_eq_right (fun h => hc (hiff.mp h))]
      by_cases h1 : V = [a] ∧ U = D
      · rw [ite_eq_left h1, ite_eq_right (fun h2 => hc ⟨h1.1, h1.2, h2⟩)]
      · rw [ite_eq_right h1]
  rw [e1, e2, e3, e4]

/-! ### D. The collapsed table at the marker, general block -/

theorem ctab_k_leftB (t : ℕ → ℕ → K) (σ : List ℕ) {j : ℕ} (hj : j ≠ κ) :
    ctab t g κ σ κ j = (σ.map fun v => t v (g j)).sum := by
  simp [ctab, ex, hj]

theorem ctab_k_rightB (t : ℕ → ℕ → K) (σ : List ℕ) {i : ℕ} (hi : i ≠ κ) :
    ctab t g κ σ i κ = (σ.map fun v => t (g i) v).sum := by
  simp [ctab, ex, hi]

theorem kd_kB (t : ℕ → ℕ → K) (σ : List ℕ) {V : List ℕ} (hV : κ ∉ V) :
    kd (ctab t g κ σ) κ V = (σ.map fun y => kd t y (V.map g)).sum := by
  induction V with
  | nil => simp [kd]
  | cons a V ih =>
    have ha : a ≠ κ := fun e => hV (e ▸ List.mem_cons_self)
    rw [kd_cons, ctab_k_rightB t σ ha, ih (fun m => hV (List.mem_cons_of_mem _ m)),
      ← List.sum_map_add]
    simp only [List.map_cons, kd_cons]

theorem wt_kB (t : ℕ → ℕ → K) (G : GoodB g κ T) (σ : List ℕ) {U : List ℕ} (hU : κ ∉ U) :
    wt (ctab t g κ σ) κ U = (σ.map fun y => wt t y (U.map g)).sum := by
  induction U using List.reverseRecOn with
  | nil =>
    simp only [wt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ctab_k_leftB t σ G.one_ne, G.one]
  | append_singleton U a ih =>
    have ha : a ≠ κ := fun e => hU (e ▸ List.mem_append_right _ List.mem_cons_self)
    rw [wt_snoc, ih (fun m => hU (List.mem_append_left _ m)), ctab_k_leftB t σ ha]
    simp only [List.map_append, List.map_singleton, wt_snoc, List.sum_map_add]

theorem splitSum_listSum (σ : List ℕ) (h : ℕ → List ℕ → List ℕ → K) (X : List ℕ) :
    splitSum (fun U V => (σ.map fun y => h y U V).sum) X =
      (σ.map fun y => splitSum (h y) X).sum := by
  induction σ with
  | nil => simp [splitSum_zero]
  | cons y σ ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [splitSum_add, ih]

theorem Bv_free_kB (t : ℕ → ℕ → K) (G : GoodB g κ T) {σ : List ℕ} (hσ0 : σ ≠ [])
    (hσT : ∀ a ∈ σ, a ∈ T) {U D : List ℕ} (hU : κ ∉ U) (hD : κ ∉ D) :
    Bv (ctab t g κ σ) κ U D = (σ.map fun y => Bv t y (U.map g) (D.map g)).sum := by
  have hw : σ.head hσ0 ∈ T := hσT _ (List.head_mem hσ0)
  unfold Bv
  have e : ∀ y, splitSum (fun A B => kd t y B * linearRec t A B (D.map g)) (U.map g) =
      splitSum (fun A B => kd t y (B.map g) * linearRec t (A.map g) (B.map g) (D.map g)) U :=
    fun y => splitSum_map g U _
  simp only [e]
  rw [← splitSum_listSum]
  apply splitSum_congr
  intro A B hAB _
  have hA : κ ∉ A := fun m => hU (hAB ▸ List.mem_append_left _ m)
  have hB : κ ∉ B := fun m => hU (hAB ▸ List.mem_append_right _ m)
  rw [kd_kB t σ hB, L_free t σ (G.toGood hw) D A B hD hA hB, List.sum_map_mul_right]

end

/-! ### E. Closed forms of the recursion against a block at the end of the column word -/

theorem getLast_append_ne {Y : List ℕ} (hY : Y ≠ []) {r : ℕ} (hr : r ∉ Y) (Z : List ℕ) :
    (Z ++ Y).getLast? ≠ some r := by
  obtain ⟨Y₀, y₀, rfl⟩ : ∃ Y₀ y₀, Y = Y₀ ++ [y₀] :=
    ⟨Y.dropLast, Y.getLast hY, (List.dropLast_append_getLast hY).symm⟩
  rw [← List.append_assoc, List.getLast?_concat]
  intro e
  exact hr (by rw [← Option.some.inj e]; simp)

theorem mem_shuffles_snoc_left_only (A B w : List ℕ) (b r : ℕ) (hA : A.getLast? ≠ some r) :
    w ++ [r] ∈ shuffles A (B ++ [b]) ↔ b = r ∧ w ∈ shuffles A B := by
  rw [mem_shuffles_snoc]
  constructor
  · rintro (⟨A', rfl, _⟩ | ⟨B', e, h⟩)
    · exact absurd List.getLast?_concat hA
    · obtain ⟨rfl, rfl⟩ := snoc_inj.mp e
      exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact Or.inr ⟨B, rfl, h⟩

theorem mem_shuffles_snoc_right_only (A B w : List ℕ) (a r : ℕ) (hB : B.getLast? ≠ some r) :
    w ++ [r] ∈ shuffles (A ++ [a]) B ↔ a = r ∧ w ∈ shuffles A B := by
  rw [mem_shuffles_snoc]
  constructor
  · rintro (⟨A', e, h⟩ | ⟨B', rfl, _⟩)
    · obtain ⟨rfl, rfl⟩ := snoc_inj.mp e
      exact ⟨rfl, h⟩
    · exact absurd List.getLast?_concat hB
  · rintro ⟨rfl, h⟩
    exact Or.inl ⟨A, rfl, h⟩

theorem mem_shuffles_snoc_both (A B w : List ℕ) (a b r : ℕ) :
    w ++ [r] ∈ shuffles (A ++ [a]) (B ++ [b]) ↔
      (a = r ∧ w ∈ shuffles A (B ++ [b])) ∨ (b = r ∧ w ∈ shuffles (A ++ [a]) B) := by
  rw [mem_shuffles_snoc]
  constructor
  · rintro (⟨A', e, h⟩ | ⟨B', e, h⟩)
    · obtain ⟨rfl, rfl⟩ := snoc_inj.mp e
      exact Or.inl ⟨rfl, h⟩
    · obtain ⟨rfl, rfl⟩ := snoc_inj.mp e
      exact Or.inr ⟨rfl, h⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨A, rfl, h⟩
    · exact Or.inr ⟨B, rfl, h⟩

theorem perm_snoc_cancel {τ L : List ℕ} {r : ℕ} (h : (τ ++ [r]).Perm (L ++ [r])) : τ.Perm L :=
  List.perm_append_right_iff _ |>.mp h

theorem perm_cancel_mid {τ L₁ L₂ : List ℕ} {r : ℕ} (h : (τ ++ [r]).Perm (L₁ ++ r :: L₂)) :
    τ.Perm (L₁ ++ L₂) :=
  perm_snoc_cancel (h.trans (List.perm_middle.trans (List.perm_append_singleton r (L₁ ++ L₂)).symm))

/-- **Closed form C1.** A block at the end of the column word, against a row block split as the end
`A` of the first word and the head `W` of the second word (both around block-free words). -/
theorem cf_C1 (t : ℕ → ℕ → K) (X Y D : List ℕ) (hY : Y ≠ []) :
    ∀ τ A W : List ℕ, τ.Perm (A ++ W) → τ.Nodup → (∀ r ∈ τ, r ∉ X ∧ r ∉ Y) →
      linearRec t (X ++ A) (W ++ Y) (D ++ τ) =
        if τ ∈ shuffles A W.reverse then (-1 : K) ^ W.length * linearRec t X Y D else 0 := by
  intro τ
  induction τ using List.reverseRecOn with
  | nil =>
    intro A W hp _ _
    have h0 := hp.length_eq
    simp only [List.length_nil, List.length_append] at h0
    have hA : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hW : W = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA
    subst hW
    simp
  | append_singleton τ r ih =>
    intro A W hp hnd hfr
    obtain ⟨hrX, hrY⟩ := hfr r (by simp)
    have hnd' : τ.Nodup := hnd.sublist (List.sublist_append_left _ _)
    have hfr' : ∀ r' ∈ τ, r' ∉ X ∧ r' ∉ Y := fun r' h => hfr r' (by simp [h])
    rw [← List.append_assoc]
    cases A using List.reverseRecOn with
    | nil =>
      cases W with
      | nil => simpa using hp.length_eq
      | cons w W =>
        rw [List.append_nil, List.cons_append,
          peel_Vl t X (W ++ Y) (D ++ τ) w r (getLast_ne_of_not_mem hrX)
            (getLast_append_ne hY hrY W) (by simp [hY]), List.reverse_cons]
        have hmem := mem_shuffles_snoc_left_only [] W.reverse τ w r (by simp)
        by_cases hwr : w = r
        · subst hwr
          have ih1 := ih [] W (perm_cancel_mid hp) hnd' hfr'
          simp only [List.append_nil] at ih1
          rw [ite_eq_left (rfl : w = w), ih1, List.length_cons, pow_succ]
          by_cases hm : τ ∈ shuffles [] W.reverse
          · rw [ite_eq_left hm, ite_eq_left (hmem.mpr ⟨rfl, hm⟩)]
            ring
          · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmem.mp h).2)]
            ring
        · rw [ite_eq_right hwr, ite_eq_right (fun h => hwr (hmem.mp h).1)]
          ring
    | append_singleton A a _ =>
      cases W with
      | nil =>
        rw [List.append_nil] at hp
        rw [← List.append_assoc, List.nil_append,
          peel_U t (X ++ A) Y (D ++ τ) a r hrY, List.reverse_nil]
        have hmem := mem_shuffles_snoc_right_only A [] τ a r (by simp)
        by_cases har : a = r
        · subst har
          have ih1 := ih A [] (perm_cancel_mid hp) hnd' hfr'
          rw [List.nil_append, List.reverse_nil] at ih1
          rw [ite_eq_left (rfl : a = a), ih1]
          by_cases hm : τ ∈ shuffles A []
          · rw [ite_eq_left hm, ite_eq_left (hmem.mpr ⟨rfl, hm⟩)]
          · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmem.mp h).2)]
        · rw [ite_eq_right har, ite_eq_right (fun h => har (hmem.mp h).1)]
      | cons w W =>
        have haw : a ≠ w := by
          intro e
          subst e
          have h1 := hp.nodup_iff.mp hnd
          simp [List.nodup_append] at h1
        rw [← List.append_assoc, List.cons_append,
          peel_UVl t (X ++ A) (W ++ Y) (D ++ τ) a w r (getLast_append_ne hY hrY W)
            (by simp [hY]), List.reverse_cons]
        have hmem := mem_shuffles_snoc_both A W.reverse τ a w r
        by_cases har : a = r
        · subst har
          have hwa : w ≠ a := Ne.symm haw
          rw [List.append_assoc, List.singleton_append] at hp
          have ih1 := ih A (w :: W) (perm_cancel_mid hp) hnd' hfr'
          rw [List.cons_append, List.reverse_cons] at ih1
          rw [ite_eq_left (rfl : a = a), ite_eq_right hwa, ih1]
          by_cases hm : τ ∈ shuffles A (W.reverse ++ [w])
          · rw [ite_eq_left hm, ite_eq_left (hmem.mpr (Or.inl ⟨rfl, hm⟩))]
            ring
          · rw [ite_eq_right hm, ite_eq_right (fun h => (hmem.mp h).elim (fun h' => hm h'.2)
              (fun h' => hwa h'.1))]
            ring
        · by_cases hwr : w = r
          · subst hwr
            have ih2 := ih (A ++ [a]) W (perm_cancel_mid hp) hnd' hfr'
            rw [← List.append_assoc] at ih2
            rw [ite_eq_right har, ite_eq_left (rfl : w = w), ih2, List.length_cons, pow_succ]
            by_cases hm : τ ∈ shuffles (A ++ [a]) W.reverse
            · rw [ite_eq_left hm, ite_eq_left (hmem.mpr (Or.inr ⟨rfl, hm⟩))]
              ring
            · rw [ite_eq_right hm, ite_eq_right (fun h => (hmem.mp h).elim (fun h' => har h'.1)
                (fun h' => hm h'.2))]
              ring
          · rw [ite_eq_right har, ite_eq_right hwr,
              ite_eq_right (fun h => (hmem.mp h).elim (fun h' => har h'.1) (fun h' => hwr h'.1))]
            ring

/-- **Closed form (row block at the end of the second word).** -/
theorem cf_Vr (t : ℕ → ℕ → K) (X Y D : List ℕ) (hY : Y ≠ []) :
    ∀ τ A : List ℕ, A.length = τ.length → (∀ r ∈ τ, r ∉ X ∧ Y.head? ≠ some r) →
      linearRec t X (Y ++ A) (D ++ τ) = if A = τ then linearRec t X Y D else 0 := by
  intro τ
  induction τ using List.reverseRecOn with
  | nil =>
    intro A hl _
    have hA : A = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hA
    simp
  | append_singleton τ r ih =>
    intro A hl hfr
    cases A using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton A a _ =>
      obtain ⟨hrX, hrY⟩ := hfr r (by simp)
      rw [← List.append_assoc, ← List.append_assoc,
        peel_Vr t X (Y ++ A) (D ++ τ) a r (getLast_ne_of_not_mem hrX)
          (by rw [head_append_ne_nil hY]; exact hrY) (by simp [hY]),
        ih A (by simpa using hl) (fun r' hr' => hfr r' (by simp [hr']))]
      simp only [snoc_inj]
      by_cases h1 : A = τ <;> by_cases h2 : a = r <;> simp [h1, h2]

/-- **Closed form of the left-normed bracket.** The whole row block as the second word, against a
block at the end of the column word whose first letter is `y`. -/
theorem cf_lb (t : ℕ → ℕ → K) (X D : List ℕ) (y : ℕ) (hyX : y ∉ X) :
    ∀ τ A B : List ℕ, τ.Perm (A ++ B) → τ.Nodup → y ∉ τ → (∀ r ∈ τ, r ∉ X) →
      linearRec t X (A ++ y :: B) (D ++ y :: τ) =
        if τ ∈ shuffles A.reverse B then
          (-1 : K) ^ A.length * (if X = D then wt t y X else 0) else 0 := by
  intro τ
  induction τ using List.reverseRecOn with
  | nil =>
    intro A B hp _ _ _
    have h0 := hp.length_eq
    simp only [List.length_nil, List.length_append] at h0
    have hA : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hB : B = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA
    subst hB
    rw [List.nil_append, peel_V1 t X D y y (getLast_ne_of_not_mem hyX)]
    by_cases hXD : X = D
    · rw [ite_eq_left (show y = y ∧ X = D from ⟨rfl, hXD⟩), ite_eq_left hXD]
      simp
    · rw [ite_eq_right (show ¬(y = y ∧ X = D) from fun h => hXD h.2), ite_eq_right hXD]
      simp
  | append_singleton τ r ih =>
    intro A B hp hnd hyτ hfr
    have hrX : r ∉ X := hfr r (by simp)
    have hry : y ≠ r := fun e => hyτ (by rw [e]; simp)
    have hnd' : τ.Nodup := hnd.sublist (List.sublist_append_left _ _)
    have hyτ' : y ∉ τ := fun m => hyτ (List.mem_append_left _ m)
    have hfr' : ∀ r' ∈ τ, r' ∉ X := fun r' h => hfr r' (by simp [h])
    rw [show D ++ y :: (τ ++ [r]) = (D ++ y :: τ) ++ [r] by simp]
    cases A with
    | nil =>
      cases B using List.reverseRecOn with
      | nil => simpa using hp.length_eq
      | append_singleton B b _ =>
        rw [List.nil_append, peel_V2 t X B (D ++ y :: τ) y b r (getLast_ne_of_not_mem hrX),
          ite_eq_right hry, sub_zero, List.reverse_nil]
        have hmem := mem_shuffles_snoc_left_only [] B τ b r (by simp)
        by_cases hbr : b = r
        · subst hbr
          rw [List.nil_append] at hp
          have hp' : τ.Perm ([] ++ B) := by simpa using perm_cancel_mid (L₂ := []) hp
          have ih1 := ih [] B hp' hnd' hyτ' hfr'
          rw [List.nil_append, List.reverse_nil] at ih1
          rw [ite_eq_left (rfl : b = b), ih1]
          by_cases hm : τ ∈ shuffles [] B
          · rw [ite_eq_left hm, ite_eq_left (hmem.mpr ⟨rfl, hm⟩)]
          · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmem.mp h).2)]
        · rw [ite_eq_right hbr, ite_eq_right (fun h => hbr (hmem.mp h).1)]
    | cons a A =>
      cases B using List.reverseRecOn with
      | nil =>
        rw [List.cons_append, peel_V2 t X A (D ++ y :: τ) a y r (getLast_ne_of_not_mem hrX),
          ite_eq_right hry, zero_sub, List.reverse_cons]
        have hmem := mem_shuffles_snoc_right_only A.reverse [] τ a r (by simp)
        by_cases har : a = r
        · subst har
          have hp' : τ.Perm (A ++ []) := perm_cancel_mid (L₁ := []) (L₂ := A ++ []) hp
          have ih1 := ih A [] hp' hnd' hyτ' hfr'
          rw [ite_eq_left (rfl : a = a), ih1, List.length_cons, pow_succ]
          by_cases hm : τ ∈ shuffles A.reverse []
          · rw [ite_eq_left hm, ite_eq_left (hmem.mpr ⟨rfl, hm⟩)]
            ring
          · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmem.mp h).2)]
            ring
        · rw [ite_eq_right har, ite_eq_right (fun h => har (hmem.mp h).1)]
          ring
      | append_singleton B b _ =>
        have hab : a ≠ b := by
          intro e
          subst e
          have h1 := hp.nodup_iff.mp hnd
          simp [List.nodup_append] at h1
        rw [show a :: A ++ y :: (B ++ [b]) = a :: ((A ++ y :: B) ++ [b]) by simp,
          peel_V2 t X (A ++ y :: B) (D ++ y :: τ) a b r (getLast_ne_of_not_mem hrX),
          List.reverse_cons]
        have hmem := mem_shuffles_snoc_both A.reverse B τ a b r
        by_cases har : a = r
        · subst har
          have hba : b ≠ a := Ne.symm hab
          have hp' : τ.Perm (A ++ (B ++ [b])) :=
            perm_cancel_mid (L₁ := []) (L₂ := A ++ (B ++ [b])) hp
          have ih2 := ih A (B ++ [b]) hp' hnd' hyτ' hfr'
          rw [show A ++ y :: B ++ [b] = A ++ y :: (B ++ [b]) by simp]
          rw [ite_eq_right hba, zero_sub, ite_eq_left (rfl : a = a), ih2, List.length_cons,
            pow_succ]
          by_cases hm : τ ∈ shuffles A.reverse (B ++ [b])
          · rw [ite_eq_left hm, ite_eq_left (hmem.mpr (Or.inl ⟨rfl, hm⟩))]
            ring
          · rw [ite_eq_right hm, ite_eq_right (fun h => (hmem.mp h).elim (fun h' => hm h'.2)
              (fun h' => hba h'.1))]
            ring
        · by_cases hbr : b = r
          · subst hbr
            rw [← List.append_assoc] at hp
            have hp' : τ.Perm ((a :: A) ++ B) := by
              simpa using perm_cancel_mid (L₁ := a :: A ++ B) (L₂ := []) hp
            have ih1 := ih (a :: A) B hp' hnd' hyτ' hfr'
            rw [List.cons_append, List.reverse_cons] at ih1
            rw [ite_eq_left (rfl : b = b), ite_eq_right har, sub_zero, ih1]
            by_cases hm : τ ∈ shuffles (A.reverse ++ [a]) B
            · rw [ite_eq_left hm, ite_eq_left (hmem.mpr (Or.inr ⟨rfl, hm⟩))]
            · rw [ite_eq_right hm, ite_eq_right (fun h => (hmem.mp h).elim (fun h' => har h'.1)
                (fun h' => hm h'.2))]
          · rw [ite_eq_right hbr, ite_eq_right har,
              ite_eq_right (fun h => (hmem.mp h).elim (fun h' => har h'.1) (fun h' => hbr h'.1))]
            ring

/-- Block-free prefixes of words whose remaining letters lie in the block agree. -/
theorem block_prefix_eq {T P Q X Z : List ℕ} (hP : ∀ u ∈ P, u ∉ T) (hQ : ∀ u ∈ Q, u ∉ T)
    (hX : ∀ x ∈ X, x ∈ T) (hZ : ∀ z ∈ Z, z ∈ T) (h : P ++ X = Q ++ Z) : P = Q := by
  induction P generalizing Q with
  | nil =>
    cases Q with
    | nil => rfl
    | cons q Q =>
      exfalso
      cases X with
      | nil => simp at h
      | cons x X =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact hQ q List.mem_cons_self (by rw [← h.1]; exact hX x List.mem_cons_self)
  | cons p P ih =>
    cases Q with
    | nil =>
      exfalso
      cases Z with
      | nil => simp at h
      | cons z Z =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact hP p List.mem_cons_self (by rw [h.1]; exact hZ z List.mem_cons_self)
    | cons q Q =>
      simp only [List.cons_append, List.cons.injEq] at h
      rw [h.1, ih (fun u hu => hP u (List.mem_cons_of_mem _ hu))
        (fun u hu => hQ u (List.mem_cons_of_mem _ hu)) h.2]

/-- The recursion vanishes when the block-free prefixes of the first word and the column word
differ and everything else lies in the block. -/
theorem L_zero_prefix (t : ℕ → ℕ → K) {T P Q : List ℕ} (hPQ : P ≠ Q) (hP : ∀ u ∈ P, u ∉ T)
    (hQ : ∀ u ∈ Q, u ∉ T) :
    ∀ Z X Y : List ℕ, (∀ x ∈ X, x ∈ T) → (∀ z ∈ Z, z ∈ T) → Z.length = X.length + Y.length →
      linearRec t (P ++ X) Y (Q ++ Z) = 0 := by
  intro Z
  induction Z using List.reverseRecOn with
  | nil =>
    intro X Y _ _ hl
    have hX : X = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
    have hY : Y = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
    subst hX
    subst hY
    simp [L_nil_V]
  | append_singleton Z r ih =>
    intro X Y hX hZ hl
    have hrT : r ∈ T := hZ r (by simp)
    have hZ' : ∀ z ∈ Z, z ∈ T := fun z hz => hZ z (by simp [hz])
    simp only [List.length_append, List.length_singleton] at hl
    rw [← List.append_assoc, L_snoc]
    have h1 : (if (P ++ X).getLast? = some r then
        linearRec t (P ++ X).dropLast Y (Q ++ Z) else 0) = 0 := by
      split_ifs with h
      · cases X using List.reverseRecOn with
        | nil =>
          rw [List.append_nil] at h
          exact absurd (List.mem_of_getLast? h) (fun m => hP r m hrT)
        | append_singleton X x _ =>
          rw [← List.append_assoc, List.dropLast_concat]
          exact ih X Y (fun x' hx' => hX x' (by simp [hx'])) hZ' (by simp at hl ⊢; omega)
      · rfl
    have h2 : (if Y.getLast? = some r then
        linearRec t (P ++ X) Y.dropLast (Q ++ Z) else 0) = 0 := by
      split_ifs with h
      · have hne : Y ≠ [] := by
          rintro rfl
          simp at h
        have := List.length_pos_iff.mpr hne
        exact ih X Y.dropLast hX hZ' (by rw [List.length_dropLast]; omega)
      · rfl
    have h3 : (if Y.head? = some r then
        linearRec t (P ++ X) Y.tail (Q ++ Z) else 0) = 0 := by
      split_ifs with h
      · have hne : Y ≠ [] := by
          rintro rfl
          simp at h
        have := List.length_pos_iff.mpr hne
        exact ih X Y.tail hX hZ' (by rw [List.length_tail]; omega)
      · rfl
    have h4 : (if Y = [r] ∧ P ++ X = Q ++ Z then wt t r (P ++ X) else 0) = 0 := by
      split_ifs with h
      · exact absurd (block_prefix_eq hP hQ hX hZ' h.2) hPQ
      · rfl
    rw [h1, h2, h3, h4]
    ring

/-- **The boundary sum off the diagonal**, against blocks at the ends of both words. -/
theorem Bv_off (t : ℕ → ℕ → K) {T P Q : List ℕ} (hPQ : P ≠ Q) (hP : ∀ u ∈ P, u ∉ T)
    (hQ : ∀ u ∈ Q, u ∉ T) (y : ℕ) {A B : List ℕ} (hA : ∀ x ∈ A, x ∈ T) (hB : ∀ x ∈ B, x ∈ T)
    (hl : A.length = B.length) :
    Bv t y (P ++ A) (Q ++ B) =
      if A = B then Bv t y P Q + kd t y A * splitSum (fun U V => linearRec t U V Q) P
      else 0 := by
  unfold Bv
  rw [splitSum_append]
  have h2 : splitSum (fun U V => kd t y V * linearRec t (P ++ U) V (Q ++ B)) A = 0 := by
    rw [← splitSum_zero A]
    apply splitSum_congr
    intro U V hUV _
    rw [L_zero_prefix t hPQ hP hQ B U V (fun x hx => hA x (hUV ▸ List.mem_append_left _ hx)) hB
      (by rw [← hl, ← hUV, List.length_append]), mul_zero]
  have hfr : ∀ U V : List ℕ, U ++ V = P → ∀ r ∈ B, r ∉ U ∧ V.head? ≠ some r := by
    intro U V hUV r hr
    refine ⟨fun m => hP r (hUV ▸ List.mem_append_left _ m) (hB r hr), fun e => ?_⟩
    exact hP r (hUV ▸ List.mem_append_right _ (List.mem_of_head? e)) (hB r hr)
  have h1 : splitSum (fun U V => kd t y (V ++ A) * linearRec t U (V ++ A) (Q ++ B)) P =
      if A = B then splitSum (fun U V => kd t y V * linearRec t U V Q) P +
        kd t y A * splitSum (fun U V => linearRec t U V Q) P else 0 := by
    by_cases hAB : A = B
    · rw [ite_eq_left hAB, ← splitSum_mul, ← splitSum_add]
      apply splitSum_congr
      intro U V hUV hV
      rw [cf_Vr t U V Q hV B A hl (hfr U V hUV), ite_eq_left hAB, kd_append]
      ring
    · rw [ite_eq_right hAB, ← splitSum_zero P]
      apply splitSum_congr
      intro U V hUV hV
      rw [cf_Vr t U V Q hV B A hl (hfr U V hUV), ite_eq_right hAB, mul_zero]
  rw [h1, h2, add_zero]

/-- The pair sum `Σ_{i<j} t (A i) (A j)` (240 `sA` for `t = sp s`). -/
def pairSum (t : ℕ → ℕ → K) : List ℕ → K
  | [] => 0
  | a :: A => (A.map fun b => t a b).sum + pairSum t A

theorem pairSum_snoc (t : ℕ → ℕ → K) (A : List ℕ) (z : ℕ) :
    pairSum t (A ++ [z]) = pairSum t A + kd t z A := by
  induction A with
  | nil => simp [pairSum, kd]
  | cons a A ih =>
    simp only [List.cons_append, pairSum, ih, List.map_append, List.sum_append, kd_cons,
      List.map_singleton, List.sum_singleton]
    ring

/-- **The correction off the diagonal**, against blocks at the ends of both words. -/
theorem Cv_off (t : ℕ → ℕ → K) {T P Q : List ℕ} (hPQ : P ≠ Q) (hP : ∀ u ∈ P, u ∉ T)
    (hQ : ∀ u ∈ Q, u ∉ T) :
    ∀ B A : List ℕ, (∀ x ∈ A, x ∈ T) → (∀ x ∈ B, x ∈ T) → A.length = B.length →
      Cv t (P ++ A) (Q ++ B) =
        if A = B then Cv t P Q - (A.map fun y => Bv t y P Q).sum -
          pairSum t A * splitSum (fun U V => linearRec t U V Q) P else 0 := by
  intro B
  induction B using List.reverseRecOn with
  | nil =>
    intro A _ _ hl
    have hA : A = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hA
    simp [pairSum]
  | append_singleton B b ih =>
    intro A hA hB hl
    cases A using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton A a _ =>
      have hA' : ∀ x ∈ A, x ∈ T := fun x hx => hA x (by simp [hx])
      have hB' : ∀ x ∈ B, x ∈ T := fun x hx => hB x (by simp [hx])
      have hl' : A.length = B.length := by simpa using hl
      rw [← List.append_assoc, ← List.append_assoc, Cv_snoc, ih A hA' hB' hl',
        Bv_off t hPQ hP hQ b hA' hB' hl']
      simp only [snoc_inj]
      by_cases hab : a = b
      · subst hab
        by_cases h : A = B
        · subst h
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩,
            List.map_append, List.sum_append, pairSum_snoc]
          simp only [List.map_singleton, List.sum_singleton]
          ring
        · rw [ite_eq_left rfl, ite_eq_right h, ite_eq_right h, ite_eq_right (fun e => h e.1)]
          ring
      · rw [ite_eq_right hab, ite_eq_right (fun e => hab e.2)]

end

end YMEYM.DotsBlockAlgebraGeneral
