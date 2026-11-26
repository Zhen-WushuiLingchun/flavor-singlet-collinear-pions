import YMEYM.BraidedDynkin099

/-! Finite permutation extension and both actual deletion Ward identities. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace YMEYM.BraidedExtension101
open YMEYM.BraidedDynkin099
noncomputable section

variable {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]

/-- The actual finite q-Dynkin extension, indexed by every permutation of
`T`. Repetitions are retained by the list sum. -/
def extension (q : α → α → Rˣ) (a : α) (f : List α → R)
    (T : List α) : WordPoly R α :=
  ((T.permutations').map fun σ => f (σ ++ [a]) • Dq q a σ).sum

/-- Literal insertion sum. The recursive call moves the current head into the
prefix, so every insertion position and its prefix q-weight occur once. -/
def insertionSum (q : α → α → Rˣ) (positive : Bool)
    (i : α) (f : List α → R) : List α → List α → R
  | P, [] => (qSignWord q positive i P : R) * f (P ++ [i])
  | P, x :: C =>
      (qSignWord q positive i P : R) * f (P ++ [i] ++ x :: C) +
        insertionSum q positive i f (P ++ [x]) C

/-- The B3 coefficient sum before the fixed final anchor. -/
def betaSum (q : α → α → Rˣ) (i a : α)
    (f : List α → R) : List α → List α → R
  | P, [] =>
      ((qWord q i P : R) * (1 - (qWord q i [a] : R)^2)) *
        f (P ++ [i, a])
  | P, x :: C =>
      ((qWord q i P : R) *
        (1 - (qWord q i ((x :: C) ++ [a]) : R)^2)) *
          f (P ++ [i] ++ x :: C ++ [a]) +
        betaSum q i a f (P ++ [x]) C

theorem sum_map_flatMap {β γ : Type*} [AddCommMonoid γ]
    (xs : List α) (k : α → List β) (F : β → γ) :
    ((xs.flatMap k).map F).sum =
      (xs.map fun x => ((k x).map F).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem sum_map_apply {β : Type*} (xs : List β) (F : β → WordPoly R α)
    (w : List α) :
    ((xs.map F).sum) w = (xs.map fun x => F x w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem sum_map_if_eq {β : Type*} [DecidableEq β] (xs : List β)
    (hN : xs.Nodup) (v : β) (c : R) :
    (xs.map fun x => if x = v then c else 0).sum =
      if v ∈ xs then c else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : x ∉ xs := (List.nodup_cons.mp hN).1
      have hxs : xs.Nodup := (List.nodup_cons.mp hN).2
      by_cases hxv : x = v
      · subst x
        simp [hx, ih hxs]
      · have hvx : v ≠ x := Ne.symm hxv
        simp [hxv, hvx, ih hxs]

theorem extension_ending_anchor (q : α → α → Rˣ) (a : α)
    (f : List α → R) (T V : List α) (hT : T.Nodup) (ha : a ∉ T) :
    extension q a f T (V ++ [a]) =
      if V.Perm T then f (V ++ [a]) else 0 := by
  have hp : T.permutations'.Nodup := by
    exact (List.permutations_perm_permutations' T).nodup_iff.mp
      (List.nodup_permutations T hT)
  rw [extension, sum_map_apply]
  have ht : (T.permutations'.map fun σ =>
      (f (σ ++ [a]) • Dq q a σ) (V ++ [a])).sum =
      (T.permutations'.map fun σ => if σ = V then f (V ++ [a]) else 0).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro σ hσ
    have hσT : σ.Perm T := List.mem_permutations'.mp hσ
    have haσ : a ∉ σ := by simpa only [hσT.mem_iff] using ha
    rw [Finsupp.smul_apply, smul_eq_mul, Dq_ending_anchor q a σ V haσ]
    by_cases h : σ = V
    · subst σ; simp
    · simp [h, Ne.symm h]
  rw [ht, sum_map_if_eq T.permutations' hp V (f (V ++ [a]))]
  simp only [List.mem_permutations']

theorem phase_coeff (q : α → α → Rˣ) (i : α) (P S : List α) :
    (qWord q i P : R) * (1 - (qWord q i S : R)^2) =
      (qSignWord q true i P : R) -
        (qWord q i (P ++ S) : R)^2 *
          (qSignWord q false i P : R) := by
  rw [qSignWord_pos, qSignWord_neg, qWord_append]
  have hu : (qWord q i P * qWord q i S)^2 * (qWord q i P)⁻¹ =
      qWord q i P * (qWord q i S)^2 := by
    simp [pow_two, mul_comm, mul_left_comm, mul_assoc]
  have hv : (↑(qWord q i P * qWord q i S) : R)^2 *
      (↑(qWord q i P)⁻¹ : R) =
        (↑(qWord q i P) : R) * (↑(qWord q i S) : R)^2 := by
    exact_mod_cast hu
  rw [hv]
  ring

/-- The insertion after the final anchor has zero B4 coefficient:
`q(d) - q(d)^2 q(d)^{-1} = 0`. -/
theorem after_anchor_phase_zero (q : α → α → Rˣ) (i : α) (W : List α) :
    (qWord q i W : R) -
      (qWord q i W : R)^2 * (qSignWord q false i W : R) = 0 := by
  have h := phase_coeff q i W []
  simpa [qWord, qSignWord_pos, qSignWord_neg] using h.symm

theorem betaSum_eq_ward (q : α → α → Rˣ) (i a : α)
    (f : List α → R) (P C : List α) :
    betaSum q i a f P C =
      insertionSum q true i f P (C ++ [a]) -
        (qWord q i (P ++ C ++ [a]) : R)^2 *
          insertionSum q false i f P (C ++ [a]) := by
  induction C generalizing P with
  | nil =>
      simp only [betaSum, insertionSum, List.nil_append, List.append_nil]
      rw [phase_coeff q i P [a]]
      have hterm : (qSignWord q true i (P ++ [a]) : R) =
          (qWord q i (P ++ [a]) : R)^2 *
            (qSignWord q false i (P ++ [a]) : R) := by
        have h := phase_coeff q i (P ++ [a]) []
        apply sub_eq_zero.mp
        simpa [qWord] using h.symm
      rw [hterm]
      simp only [List.append_assoc, List.singleton_append]
      ring
  | cons x xs ih =>
      simp only [betaSum, insertionSum, List.cons_append]
      rw [ih (P ++ [x])]
      rw [phase_coeff q i P (x :: (xs ++ [a]))]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      ring

theorem betaSum_zero_of_ward (q : α → α → Rˣ) (i a : α)
    (f : List α → R) (W : List α)
    (hp : insertionSum q true i f [] (W ++ [a]) = 0)
    (hm : insertionSum q false i f [] (W ++ [a]) = 0) :
    betaSum q i a f [] W = 0 := by
  rw [betaSum_eq_ward, hp, hm]
  ring

theorem nodup_insert_at (i a : α) (P C : List α)
    (hN : (P ++ C ++ [a]).Nodup) (hi : i ∉ P ++ C ++ [a]) :
    (P ++ [i] ++ C ++ [a]).Nodup := by
  have hbase : (i :: (P ++ C ++ [a])).Nodup := by
    exact List.nodup_cons.mpr ⟨hi, hN⟩
  have hp : (P ++ [i] ++ C ++ [a]).Perm (i :: (P ++ C ++ [a])) := by
    have hp0 : ((P ++ [i]) ++ (C ++ [a])).Perm
        (([i] ++ P) ++ (C ++ [a])) :=
      List.Perm.append_right _ (List.perm_append_comm (l₁ := P) (l₂ := [i]))
    simpa only [List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append] using hp0
  exact hp.nodup_iff.mpr hbase

theorem aux_delete_pos (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x)
    (i a : α) (f : List α → R) (P C : List α)
    (hN : (P ++ C ++ [a]).Nodup) (hi : i ∉ P ++ C ++ [a]) :
    ((C.permutations'Aux i).map fun τ =>
      f ((P ++ τ) ++ [a]) • delete q true i (Dq q a (P ++ τ))).sum =
        betaSum q i a f P C • Dq q a (P ++ C) := by
  induction C generalizing P with
  | nil =>
      have hNi := nodup_insert_at i a P [] hN hi
      have hB := (deletion_B3 q hsym i a P [] hNi).2
      simp only [List.permutations'Aux, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      have hB' : delete q true i (Dq q a (P ++ [i])) =
          ((qWord q i P : R) * (1 - (qWord q i [a] : R)^2)) • Dq q a P := by
        simpa only [List.append_nil, List.nil_append] using hB
      rw [hB']
      simp [betaSum, smul_smul, mul_comm, mul_left_comm, mul_assoc]
  | cons x xs ih =>
      have hNi := nodup_insert_at i a P (x :: xs) hN hi
      have hB := (deletion_B3 q hsym i a P (x :: xs) hNi).2
      have hNtail : ((P ++ [x]) ++ xs ++ [a]).Nodup := by
        simpa only [List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append] using hN
      have hitail : i ∉ (P ++ [x]) ++ xs ++ [a] := by
        simpa only [List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append] using hi
      have htail := ih (P ++ [x]) hNtail hitail
      simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons]
      have hB' : delete q true i (Dq q a (P ++ i :: x :: xs)) =
          ((qWord q i P : R) *
            (1 - (qWord q i ((x :: xs) ++ [a]) : R)^2)) •
              Dq q a (P ++ x :: xs) := by
        simpa only [List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append] using hB
      rw [hB']
      have htail' : ((xs.permutations'Aux i).map
          ((fun τ => f ((P ++ τ) ++ [a]) •
            delete q true i (Dq q a (P ++ τ))) ∘ List.cons x)).sum =
          betaSum q i a f (P ++ [x]) xs • Dq q a ((P ++ [x]) ++ xs) := by
        change ((xs.permutations'Aux i).map fun τ =>
          f ((P ++ x :: τ) ++ [a]) •
            delete q true i (Dq q a (P ++ x :: τ))).sum =
              betaSum q i a f (P ++ [x]) xs • Dq q a ((P ++ [x]) ++ xs)
        simpa only [List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append] using htail
      rw [htail']
      simp [betaSum, add_smul, smul_smul, mul_comm, mul_left_comm, mul_assoc]

theorem linearMap_list_sum {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (F : M →+ N) (xs : List M) :
    F xs.sum = (xs.map F).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem sum_map_zero_of_forall {β M : Type*} [AddCommMonoid M]
    (xs : List β) (F : β → M) (h : ∀ x ∈ xs, F x = 0) :
    (xs.map F).sum = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      have hxs : ∀ y ∈ xs, F y = 0 := by
        intro y hy
        exact h y (by simp [hy])
      simp [hx, ih hxs]

theorem delete_extension_terms (q : α → α → Rˣ)
    (positive : Bool) (i a : α) (f : List α → R) (T : List α) :
    delete q positive i (extension q a f T) =
      (T.permutations'.map fun σ =>
        f (σ ++ [a]) • delete q positive i (Dq q a σ)).sum := by
  rw [extension]
  have h : ∀ xs : List (List α),
      delete q positive i ((xs.map fun σ => f (σ ++ [a]) • Dq q a σ).sum) =
      (xs.map fun σ => f (σ ++ [a]) • delete q positive i (Dq q a σ)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons σ ys ih => simp [ih, map_smul]
  exact h _

theorem extension_delete_pos (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x)
    (i a : α) (f : List α → R) (T : List α)
    (hT : T.Nodup) (ha : a ∉ T) (hi : i ∈ T)
    (hWard : ∀ W, W.Perm (T.erase i) →
      insertionSum q true i f [] (W ++ [a]) = 0 ∧
      insertionSum q false i f [] (W ++ [a]) = 0) :
    delete q true i (extension q a f T) = 0 := by
  let U := T.erase i
  have hperm : T.Perm (i :: U) := List.perm_cons_erase hi
  have hUcons : (i :: U).Nodup := hperm.nodup_iff.mp hT
  have hU : U.Nodup := (List.nodup_cons.mp hUcons).2
  have hiU : i ∉ U := (List.nodup_cons.mp hUcons).1
  have haU : a ∉ U := by
    intro h
    exact ha (List.mem_of_mem_erase h)
  have hia : i ≠ a := by
    intro h
    exact ha (h ▸ hi)
  let F : List α → WordPoly R α := fun σ =>
    f (σ ++ [a]) • delete q true i (Dq q a σ)
  have hlocal : ∀ W ∈ U.permutations',
      ((W.permutations'Aux i).map F).sum = 0 := by
    intro W hW
    have hWU : W.Perm U := List.mem_permutations'.mp hW
    have hWN : W.Nodup := hWU.nodup_iff.mpr hU
    have haW : a ∉ W := by simpa only [hWU.mem_iff] using haU
    have hiW : i ∉ W := by simpa only [hWU.mem_iff] using hiU
    have hNW : (W ++ [a]).Nodup := by
      simp only [List.nodup_append]
      refine ⟨hWN, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst y
      exact fun heq => haW (heq ▸ hx)
    have hiWa : i ∉ W ++ [a] := by simp [hiW, hia]
    have haux := aux_delete_pos q hsym i a f [] W
      (by simpa using hNW) (by simpa using hiWa)
    have haux' : ((W.permutations'Aux i).map F).sum =
        betaSum q i a f [] W • Dq q a W := by
      simpa only [F, List.nil_append] using haux
    have hw := hWard W hWU
    change ((W.permutations'Aux i).map fun σ =>
      f (σ ++ [a]) • delete q true i (Dq q a σ)).sum = 0
    rw [haux', betaSum_zero_of_ward q i a f W hw.1 hw.2]
    simp
  rw [delete_extension_terms]
  have hsum : (T.permutations'.map F).sum =
      ((i :: U).permutations'.map F).sum :=
    ((hperm.permutations').map F).sum_eq
  rw [hsum]
  change (((U.permutations').flatMap (List.permutations'Aux i)).map F).sum = 0
  rw [sum_map_flatMap]
  exact sum_map_zero_of_forall U.permutations' _ hlocal

theorem extension_delete_neg (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x)
    (i a : α) (f : List α → R) (T : List α)
    (hT : T.Nodup) (ha : a ∉ T) (hi : i ∈ T) :
    delete q false i (extension q a f T) = 0 := by
  rw [delete_extension_terms]
  apply sum_map_zero_of_forall
  intro σ hσ
  have hσT : σ.Perm T := List.mem_permutations'.mp hσ
  have hiσ : i ∈ σ := hσT.mem_iff.mpr hi
  obtain ⟨P, C, hσeq⟩ := List.mem_iff_append.mp hiσ
  have hσN : σ.Nodup := hσT.nodup_iff.mpr hT
  have haσ : a ∉ σ := by simpa only [hσT.mem_iff] using ha
  have hσa : (σ ++ [a]).Nodup := by
    simp only [List.nodup_append]
    refine ⟨hσN, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst y
    exact fun heq => haσ (heq ▸ hx)
  have hN : (P ++ [i] ++ C ++ [a]).Nodup := by
    simpa only [hσeq, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using hσa
  have hB := (deletion_B3 q hsym i a P C hN).1
  rw [hσeq]
  simp only [List.append_assoc, List.singleton_append,
    List.cons_append, List.nil_append] at hB ⊢
  rw [hB]
  simp

/-- The fixed-anchor extension required by the 096 packet. -/
def g (q : α → α → Rˣ) (a : α) (f : List α → R)
    (L : List α) : WordPoly R α :=
  extension q a f (L.erase a)

theorem g_ending_anchor (q : α → α → Rˣ) (a : α)
    (f : List α → R) (L V : List α) (hL : L.Nodup) :
    g q a f L (V ++ [a]) =
      if V.Perm (L.erase a) then f (V ++ [a]) else 0 := by
  exact extension_ending_anchor q a f (L.erase a) V
    (hL.erase a) hL.not_mem_erase

theorem g_ward (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x)
    (i a : α) (f : List α → R) (L : List α)
    (hL : L.Nodup) (ha : a ∈ L) (hi : i ∈ L) (hia : i ≠ a)
    (hWard : ∀ W, W.Perm ((L.erase a).erase i) →
      insertionSum q true i f [] (W ++ [a]) = 0 ∧
      insertionSum q false i f [] (W ++ [a]) = 0) :
    delete q false i (g q a f L) = 0 ∧
      delete q true i (g q a f L) = 0 := by
  have hT : (L.erase a).Nodup := hL.erase a
  have haT : a ∉ L.erase a := hL.not_mem_erase
  have hiT : i ∈ L.erase a := (hL.mem_erase_iff).mpr ⟨hia, hi⟩
  exact ⟨extension_delete_neg q hsym i a f (L.erase a) hT haT hiT,
    extension_delete_pos q hsym i a f (L.erase a) hT haT hiT hWard⟩

/-- The literal two-sign insertion Ward conditions for every nonanchor
label imply both actual deletion equations for the fixed `g`. -/
theorem g_ward_all (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x)
    (a : α) (f : List α → R) (L : List α)
    (hL : L.Nodup) (ha : a ∈ L)
    (hWard : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      insertionSum q true i f [] W = 0 ∧
      insertionSum q false i f [] W = 0) :
    ∀ i, i ∈ L → i ≠ a →
      delete q false i (g q a f L) = 0 ∧
        delete q true i (g q a f L) = 0 := by
  intro i hi hia
  apply g_ward q hsym i a f L hL ha hi hia
  intro W hWU
  apply hWard i hi hia (W ++ [a])
  have hLa : L.Perm (a :: L.erase a) := List.perm_cons_erase ha
  have hE : (L.erase i).Perm ((a :: L.erase a).erase i) := hLa.erase i
  have hneq : a ≠ i := Ne.symm hia
  have hEt : ((a :: L.erase a).erase i) = a :: (L.erase a).erase i := by
    simp [List.erase_cons, hneq]
  have hWhead : (a :: W).Perm (a :: (L.erase a).erase i) := hWU.cons a
  have hWlast : (W ++ [a]).Perm (a :: W) := by
    simpa using (List.perm_append_comm (l₁ := W) (l₂ := [a]))
  rw [hEt] at hE
  exact hWlast.trans (hWhead.trans hE.symm)

end
end YMEYM.BraidedExtension101
