import YMEYM.BraidedExtension101

/-! Coefficient-level bridge between literal deletion and insertion Ward sums. -/
set_option autoImplicit false
namespace YMEYM.BraidedWardCoefficients104
open YMEYM.BraidedDynkin099 YMEYM.BraidedExtension101
noncomputable section

variable {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]

theorem insertionSum_prefixed (q : α → α → Rˣ) (s : Bool)
    (i : α) (f : List α → R) (P W : List α) :
    insertionSum q s i f P W =
      (qSignWord q s i P : R) *
        insertionSum q s i (fun w => f (P ++ w)) [] W := by
  induction W generalizing P f with
  | nil => simp [insertionSum, qSignWord]
  | cons x xs ih =>
      rw [insertionSum, ih f (P ++ [x])]
      rw [insertionSum]
      simp only [List.nil_append]
      rw [ih (fun w => f (P ++ w)) [x]]
      simp [qSignWord_append, qSignWord, insertionSum,
        List.append_assoc, mul_comm, mul_left_comm, mul_assoc]
      ring

theorem insertionSum_zero (q : α → α → Rˣ) (s : Bool) (i : α)
    (P W : List α) :
    insertionSum q s i (fun _ => (0 : R)) P W = 0 := by
  induction W generalizing P with
  | nil => simp [insertionSum]
  | cons x xs ih => simp [insertionSum, ih]

theorem insertionSum_single_nil_zero (q : α → α → Rˣ) (s : Bool)
    (i : α) (P W : List α) :
    insertionSum q s i
      (fun w => (Finsupp.single [] (1 : R) : WordPoly R α) w) P W = 0 := by
  induction W generalizing P with
  | nil => simp [insertionSum, Finsupp.single_apply]
  | cons x xs ih =>
      rw [insertionSum]
      have hz : (Finsupp.single [] (1 : R) : WordPoly R α)
          (P ++ [i] ++ x :: xs) = 0 := by simp
      rw [hz]
      simp only [mul_zero, zero_add]
      exact ih (P ++ [x])

theorem deleteWord_coeff (q : α → α → Rˣ) (s : Bool)
    (i : α) (σ W : List α) :
    deleteWord q s i σ W =
      insertionSum q s i
        (fun w => (Finsupp.single σ (1 : R) : WordPoly R α) w) [] W := by
  induction σ generalizing W with
  | nil =>
      simp only [deleteWord, Finsupp.zero_apply]
      exact (insertionSum_single_nil_zero q s i [] W).symm
  | cons x xs ih =>
      cases W with
      | nil =>
          simp only [deleteWord, Finsupp.add_apply, Finsupp.smul_apply,
            left_apply_nil, smul_eq_mul, mul_zero, add_zero, insertionSum,
            List.nil_append]
          by_cases hxi : x = i <;> by_cases hxs : xs = [] <;>
            simp [hxi, hxs, Finsupp.single_apply, qSignWord]
      | cons y ys =>
          rw [deleteWord]
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
          rw [left_apply_cons]
          rw [insertionSum, insertionSum_prefixed]
          simp only [List.nil_append]
          by_cases hxy : x = y
          · cases hxy
            by_cases hxi : x = i
            · cases hxi
              simpa [Finsupp.single_apply, qSignWord] using ih ys
            · have hix : i ≠ x := Ne.symm hxi
              simpa [Finsupp.single_apply, hxi, hix, qSignWord] using ih ys
          · by_cases hxi : x = i
            · have hiy : i ≠ y := by
                intro heq
                exact hxy (hxi.trans heq)
              simp [Finsupp.single_apply, hxy, hiy,
                insertionSum_zero, qSignWord, hxi]
            · simp [Finsupp.single_apply, hxy, Ne.symm hxy,
                insertionSum_zero, qSignWord, hxi]

theorem insertionSum_add (q : α → α → Rˣ) (s : Bool)
    (i : α) (f g : List α → R) (P W : List α) :
    insertionSum q s i (fun w => f w + g w) P W =
      insertionSum q s i f P W + insertionSum q s i g P W := by
  induction W generalizing P with
  | nil => simp [insertionSum, mul_add]
  | cons x xs ih =>
      simp only [insertionSum, ih]
      ring

theorem insertionSum_mul (q : α → α → Rˣ) (s : Bool)
    (i : α) (c : R) (f : List α → R) (P W : List α) :
    insertionSum q s i (fun w => c * f w) P W =
      c * insertionSum q s i f P W := by
  induction W generalizing P with
  | nil => simp [insertionSum, mul_comm, mul_left_comm, mul_assoc]
  | cons x xs ih =>
      simp only [insertionSum, ih]
      ring

/-- Universal coefficient adjunction: no support or Nodup assumption is
needed because `deleteWord` sums all positional deletions, with multiplicity. -/
theorem delete_coeff_eq_insertionSum (q : α → α → Rˣ) (s : Bool)
    (i : α) (F : WordPoly R α) (W : List α) :
    delete q s i F W = insertionSum q s i (fun w => F w) [] W := by
  induction F using Finsupp.induction_linear with
  | zero => simp [insertionSum_zero]
  | add F G hF hG =>
      rw [map_add, Finsupp.add_apply]
      change ((delete q s i) F) W + ((delete q s i) G) W =
        insertionSum q s i (fun w => F w + G w) [] W
      rw [insertionSum_add]
      exact congrArg₂ (· + ·) hF hG
  | single σ c =>
      rw [delete_single]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      have hs : (Finsupp.single σ c : WordPoly R α) =
          c • (Finsupp.single σ (1 : R) : WordPoly R α) := by simp
      rw [hs]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      rw [insertionSum_mul, deleteWord_coeff]

theorem right_apply_nil (x : α) (F : WordPoly R α) :
    right x F [] = 0 := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG]
  | single w c => simp [right_single]

theorem right_apply_append_self (x : α) (F : WordPoly R α)
    (V : List α) : right x F (V ++ [x]) = F V := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG]
  | single w c =>
      have hiff : w ++ [x] = V ++ [x] ↔ w = V := by
        constructor
        · exact List.append_cancel_right
        · intro h; rw [h]
      simp [right_single, Finsupp.single_apply, hiff]

theorem left_support_perm (x : α) (F : WordPoly R α) (T w : List α)
    (hF : ∀ v, F v ≠ 0 → v.Perm T)
    (hw : left x F w ≠ 0) : w.Perm (x :: T) := by
  cases w with
  | nil => exact False.elim (hw (left_apply_nil x F))
  | cons y ys =>
      rw [left_apply_cons] at hw
      by_cases hxy : x = y
      · subst y
        simpa using (hF ys (by simpa using hw)).cons x
      · simp [hxy] at hw

theorem right_support_perm (x : α) (F : WordPoly R α) (T w : List α)
    (hF : ∀ v, F v ≠ 0 → v.Perm T)
    (hw : right x F w ≠ 0) : w.Perm (x :: T) := by
  cases hrev : w.reverse with
  | nil =>
      have he : w = [] := by
        have h := congrArg List.reverse hrev
        simpa using h
      subst w
      exact False.elim (hw (right_apply_nil x F))
  | cons y ys =>
      have he : w = ys.reverse ++ [y] := by
        have h := congrArg List.reverse hrev
        simpa using h
      by_cases hyx : y = x
      · subst y
        rw [he, right_apply_append_self] at hw
        have hp := hF ys.reverse hw
        rw [he]
        have hs : (ys.reverse ++ [x]).Perm (x :: ys.reverse) := by
          simpa using (List.perm_append_comm
            (l₁ := ys.reverse) (l₂ := [x]))
        exact hs.trans (hp.cons x)
      · rw [he] at hw
        exact False.elim (hw (right_apply_ending_ne x y (Ne.symm hyx) F ys.reverse))

/-- Every nonzero coefficient of the actual recursive Dynkin polynomial is
at a permutation of its input word, including the final anchor. -/
theorem Dq_support_perm (q : α → α → Rˣ) (a : α)
    (P w : List α) (hw : Dq q a P w ≠ 0) :
    w.Perm (P ++ [a]) := by
  induction P generalizing w with
  | nil =>
      have he : w = [a] := by
        have hh : [a] = w ∧ (1 : R) ≠ 0 := by
          simpa [Dq, Finsupp.single_apply] using hw
        exact hh.1.symm
      subst w
      exact List.Perm.refl _
  | cons x xs ih =>
      have hF : ∀ v, Dq q a xs v ≠ 0 → v.Perm (xs ++ [a]) :=
        fun v hv => ih v hv
      have hor : left x (Dq q a xs) w ≠ 0 ∨
          right x (Dq q a xs) w ≠ 0 := by
        by_contra h
        push_neg at h
        apply hw
        simp [Dq, h.1, h.2]
      cases hor with
      | inl h => simpa using left_support_perm x (Dq q a xs) (xs ++ [a]) w hF h
      | inr h => simpa using right_support_perm x (Dq q a xs) (xs ++ [a]) w hF h

theorem extension_support_perm (q : α → α → Rˣ) (a : α)
    (f : List α → R) (T w : List α)
    (hw : extension q a f T w ≠ 0) :
    w.Perm (T ++ [a]) := by
  have hsum : ∀ xs : List (List α),
      (∀ σ ∈ xs, σ.Perm T) →
      ∀ v, ((xs.map fun σ => f (σ ++ [a]) • Dq q a σ).sum) v ≠ 0 →
        v.Perm (T ++ [a]) := by
    intro xs
    induction xs with
    | nil => simp
    | cons σ ys ih =>
        intro hxs v hv
        have hσT : σ.Perm T := hxs σ (by simp)
        have hys : ∀ τ ∈ ys, τ.Perm T := by
          intro τ hτ
          exact hxs τ (by simp [hτ])
        simp only [List.map_cons, List.sum_cons, Finsupp.add_apply] at hv
        by_cases hterm : (f (σ ++ [a]) • Dq q a σ) v = 0
        · rw [hterm, zero_add] at hv
          exact ih hys v hv
        · have hD : Dq q a σ v ≠ 0 := by
            intro hz
            exact hterm (by simp [hz])
          exact (Dq_support_perm q a σ v hD).trans (hσT.append_right [a])
  apply hsum T.permutations'
  · intro σ hσ
    exact List.mem_permutations'.mp hσ
  · exact hw

theorem g_support_perm (q : α → α → Rˣ) (a : α)
    (f : List α → R) (L w : List α) (ha : a ∈ L)
    (hw : g q a f L w ≠ 0) : w.Perm L := by
  have hT := extension_support_perm q a f (L.erase a) w hw
  have hrotate : ((L.erase a) ++ [a]).Perm (a :: L.erase a) := by
    simpa using (List.perm_append_comm (l₁ := L.erase a) (l₂ := [a]))
  exact hT.trans (hrotate.trans (List.perm_cons_erase ha).symm)

/-- Honest finite restriction of an arbitrary word function to the
permutations of `L`. -/
def restrictedPoly (f : List α → R) (L : List α) : WordPoly R α :=
  ((L.permutations').map fun σ => Finsupp.single σ (f σ)).sum

theorem restrictedPoly_coeff (f : List α → R) (L w : List α)
    (hL : L.Nodup) :
    restrictedPoly f L w = if w.Perm L then f w else 0 := by
  have hp : L.permutations'.Nodup := by
    exact (List.permutations_perm_permutations' L).nodup_iff.mp
      (List.nodup_permutations L hL)
  rw [restrictedPoly, sum_map_apply]
  have ht : (L.permutations'.map fun σ =>
      (Finsupp.single σ (f σ) : WordPoly R α) w).sum =
      (L.permutations'.map fun σ => if σ = w then f w else 0).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro σ hσ
    by_cases h : σ = w
    · subst σ; simp
    · simp [Finsupp.single_apply, h]
  rw [ht, sum_map_if_eq L.permutations' hp w (f w)]
  simp only [List.mem_permutations']

theorem restrictedPoly_support_perm (f : List α → R)
    (L w : List α) (hL : L.Nodup)
    (hw : restrictedPoly f L w ≠ 0) : w.Perm L := by
  rw [restrictedPoly_coeff f L w hL] at hw
  by_cases h : w.Perm L
  · exact h
  · simp [h] at hw

theorem insert_perm (i : α) (L P C : List α)
    (hi : i ∈ L) (hPC : (P ++ C).Perm (L.erase i)) :
    (P ++ [i] ++ C).Perm L := by
  have hp0 : ((P ++ [i]) ++ C).Perm (([i] ++ P) ++ C) :=
    List.Perm.append_right _ (List.perm_append_comm (l₁ := P) (l₂ := [i]))
  have hp : (P ++ [i] ++ C).Perm (i :: (P ++ C)) := by
    simpa only [List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append] using hp0
  exact hp.trans ((hPC.cons i).trans (List.perm_cons_erase hi).symm)

theorem insertionSum_restricted (q : α → α → Rˣ) (s : Bool)
    (i : α) (f : List α → R) (L P C : List α)
    (hL : L.Nodup) (hi : i ∈ L)
    (hPC : (P ++ C).Perm (L.erase i)) :
    insertionSum q s i (fun w => restrictedPoly f L w) P C =
      insertionSum q s i f P C := by
  induction C generalizing P with
  | nil =>
      rw [insertionSum, insertionSum]
      have hp := insert_perm i L P [] hi (by simpa using hPC)
      have hp' : (P ++ [i]).Perm L := by simpa using hp
      rw [restrictedPoly_coeff f L (P ++ [i]) hL]
      simp [hp']
  | cons x xs ih =>
      rw [insertionSum, insertionSum]
      have hp := insert_perm i L P (x :: xs) hi hPC
      have hp' : (P ++ i :: x :: xs).Perm L := by
        simpa only [List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append] using hp
      rw [restrictedPoly_coeff f L (P ++ [i] ++ x :: xs) hL]
      have htail : ((P ++ [x]) ++ xs).Perm (L.erase i) := by
        simpa only [List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append] using hPC
      rw [ih (P ++ [x]) htail]
      simp [hp, hp']

theorem g_insertion_ward_all (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x)
    (a : α) (f : List α → R) (L : List α)
    (hL : L.Nodup) (ha : a ∈ L)
    (hWard : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      insertionSum q true i f [] W = 0 ∧
      insertionSum q false i f [] W = 0) :
    ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      insertionSum q true i (fun w => g q a f L w) [] W = 0 ∧
      insertionSum q false i (fun w => g q a f L w) [] W = 0 := by
  intro i hi hia W _
  have hg := g_ward_all q hsym a f L hL ha hWard i hi hia
  constructor
  · rw [← delete_coeff_eq_insertionSum, hg.2]
    rfl
  · rw [← delete_coeff_eq_insertionSum, hg.1]
    rfl

/-- The difference is a genuine finite polynomial. Outside permutations of
`L`, the arbitrary input function `f` is deliberately discarded. -/
def defect (q : α → α → Rˣ) (a : α)
    (f : List α → R) (L : List α) : WordPoly R α :=
  restrictedPoly f L - g q a f L

theorem defect_coeff_on_perm (q : α → α → Rˣ) (a : α)
    (f : List α → R) (L w : List α) (hL : L.Nodup)
    (hw : w.Perm L) :
    defect q a f L w = f w - g q a f L w := by
  simp [defect, restrictedPoly_coeff f L w hL, hw]

theorem defect_support_perm (q : α → α → Rˣ) (a : α)
    (f : List α → R) (L w : List α) (hL : L.Nodup)
    (ha : a ∈ L) (hw : defect q a f L w ≠ 0) :
    w.Perm L := by
  by_contra hn
  have hr : restrictedPoly f L w = 0 := by
    rw [restrictedPoly_coeff f L w hL]
    simp [hn]
  have hg : g q a f L w = 0 := by
    by_contra hneq
    exact hn (g_support_perm q a f L w ha hneq)
  exact hw (by simp [defect, hr, hg])

theorem defect_ending_anchor (q : α → α → Rˣ) (a : α)
    (f : List α → R) (L V : List α)
    (hL : L.Nodup) (ha : a ∈ L) (hV : V.Perm (L.erase a)) :
    defect q a f L (V ++ [a]) = 0 := by
  have hVL : (V ++ [a]).Perm L := by
    have hrot : (V ++ [a]).Perm (a :: V) := by
      simpa using (List.perm_append_comm (l₁ := V) (l₂ := [a]))
    exact hrot.trans ((hV.cons a).trans (List.perm_cons_erase ha).symm)
  rw [defect, Finsupp.sub_apply,
    restrictedPoly_coeff f L (V ++ [a]) hL, g_ending_anchor q a f L V hL]
  simp [hVL, hV]

theorem defect_insertion_zero_sign (q : α → α → Rˣ)
    (s : Bool) (i a : α) (f : List α → R) (L W : List α)
    (hL : L.Nodup) (hi : i ∈ L)
    (hW : W.Perm (L.erase i))
    (hf : insertionSum q s i f [] W = 0)
    (hg : delete q s i (g q a f L) = 0) :
    insertionSum q s i (fun w => defect q a f L w) [] W = 0 := by
  rw [← delete_coeff_eq_insertionSum]
  rw [defect, map_sub, Finsupp.sub_apply, hg]
  have hr := delete_coeff_eq_insertionSum q s i (restrictedPoly f L) W
  rw [hr, insertionSum_restricted q s i f L [] W hL hi (by simpa using hW), hf]
  simp

theorem defect_ward_all (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x)
    (a : α) (f : List α → R) (L : List α)
    (hL : L.Nodup) (ha : a ∈ L)
    (hWard : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      insertionSum q true i f [] W = 0 ∧
      insertionSum q false i f [] W = 0) :
    ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      insertionSum q true i (fun w => defect q a f L w) [] W = 0 ∧
      insertionSum q false i (fun w => defect q a f L w) [] W = 0 := by
  intro i hi hia W hW
  have hg := g_ward_all q hsym a f L hL ha hWard i hi hia
  have hf := hWard i hi hia W hW
  exact ⟨defect_insertion_zero_sign q true i a f L W hL hi hW hf.1 hg.2,
    defect_insertion_zero_sign q false i a f L W hL hi hW hf.2 hg.1⟩

end
end YMEYM.BraidedWardCoefficients104
