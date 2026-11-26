import Mathlib

/-! Finite q-Dynkin polynomials and literal prefix-weighted deletion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace YMEYM.BraidedDynkin099

noncomputable section

variable {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]

abbrev WordPoly (R : Type*) [CommRing R] (α : Type*) := List α →₀ R

def left (x : α) : WordPoly R α →ₗ[R] WordPoly R α :=
  Finsupp.lsum R (fun w : List α => Finsupp.lsingle (x :: w))

def right (x : α) : WordPoly R α →ₗ[R] WordPoly R α :=
  Finsupp.lsum R (fun w : List α => Finsupp.lsingle (w ++ [x]))

@[simp] theorem left_single (x : α) (w : List α) (c : R) :
    left x (Finsupp.single w c) = Finsupp.single (x :: w) c := by
  simp [left]

@[simp] theorem right_single (x : α) (w : List α) (c : R) :
    right x (Finsupp.single w c) = Finsupp.single (w ++ [x]) c := by
  simp [right]

def qWord (q : α → α → Rˣ) (x : α) (w : List α) : Rˣ :=
  (w.map (q x)).prod

def qSign (q : α → α → Rˣ) (positive : Bool) (i x : α) : Rˣ :=
  if positive then q i x else (q i x)⁻¹

def qSignWord (q : α → α → Rˣ) (positive : Bool) (i : α)
    (w : List α) : Rˣ := (w.map (qSign q positive i)).prod

theorem qWord_append (q : α → α → Rˣ) (x : α) (u v : List α) :
    qWord q x (u ++ v) = qWord q x u * qWord q x v := by
  simp [qWord]

theorem qSignWord_append (q : α → α → Rˣ) (positive : Bool) (i : α)
    (u v : List α) :
    qSignWord q positive i (u ++ v) =
      qSignWord q positive i u * qSignWord q positive i v := by
  simp [qSignWord]

theorem qSignWord_pos (q : α → α → Rˣ) (i : α) (w : List α) :
    qSignWord q true i w = qWord q i w := rfl

theorem qSignWord_neg (q : α → α → Rˣ) (i : α) (w : List α) :
    qSignWord q false i w = (qWord q i w)⁻¹ := by
  simp only [qSignWord, qWord, List.prod_inv, List.map_map]
  rfl

/-- The literal recursive q-Dynkin polynomial on `prefix ++ [anchor]`. -/
def Dq (q : α → α → Rˣ) (anchor : α) : List α → WordPoly R α
  | [] => Finsupp.single [anchor] 1
  | x :: xs =>
      left x (Dq q anchor xs) -
        (qWord q x (xs ++ [anchor]) : R) • right x (Dq q anchor xs)

/-- Delete one occurrence of `i` in a basis word. The recursive second term
multiplies the weight of every later deletion by the q-phase of its prefix. -/
def deleteWord (q : α → α → Rˣ) (positive : Bool) (i : α) :
    List α → WordPoly R α
  | [] => 0
  | x :: xs =>
      (if x = i then Finsupp.single xs 1 else 0) +
        (qSign q positive i x : R) • left x (deleteWord q positive i xs)

def coefficientMap (T : WordPoly R α) : R →ₗ[R] WordPoly R α where
  toFun c := c • T
  map_add' a b := by simp [add_smul]
  map_smul' a b := by simp [mul_smul]

/-- Literal linear deletion of every occurrence, with prefix q-weights. -/
def delete (q : α → α → Rˣ) (positive : Bool) (i : α) :
    WordPoly R α →ₗ[R] WordPoly R α :=
  Finsupp.lsum R (fun w => coefficientMap (deleteWord q positive i w))

@[simp] theorem delete_single (q : α → α → Rˣ) (positive : Bool) (i : α)
    (w : List α) (c : R) :
    delete q positive i (Finsupp.single w c) =
      c • deleteWord q positive i w := by
  simp [delete, coefficientMap]

theorem deleteWord_absent (q : α → α → Rˣ) (positive : Bool) (i : α)
    (w : List α) (hi : i ∉ w) : deleteWord q positive i w = 0 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      have hpair : i ≠ x ∧ i ∉ xs := by simpa using hi
      have hxi : x ≠ i := Ne.symm hpair.1
      have his : i ∉ xs := hpair.2
      simp [deleteWord, hxi, ih his]

theorem deleteWord_insert (q : α → α → Rˣ) (positive : Bool) (i : α)
    (P C : List α) (hP : i ∉ P) (hC : i ∉ C) :
    deleteWord q positive i (P ++ [i] ++ C) =
      Finsupp.single (P ++ C) (qSignWord q positive i P : R) := by
  induction P with
  | nil =>
      simp [deleteWord, deleteWord_absent q positive i C hC, qSignWord]
  | cons x xs ih =>
      have hpair : i ≠ x ∧ i ∉ xs := by simpa using hP
      have hxi : x ≠ i := Ne.symm hpair.1
      simp only [List.cons_append, deleteWord, if_neg hxi, zero_add]
      rw [ih hpair.2]
      simp [qSignWord, mul_assoc]

theorem left_right_comm (x y : α) (F : WordPoly R α) :
    left x (right y F) = right y (left x F) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG]
  | single w c => simp

theorem deleteWord_append_right_ne (q : α → α → Rˣ) (positive : Bool)
    (i x : α) (hxi : x ≠ i) (w : List α) :
    deleteWord q positive i (w ++ [x]) =
      right x (deleteWord q positive i w) := by
  induction w with
  | nil => simp [deleteWord, hxi]
  | cons y ys ih =>
      simp only [List.cons_append, deleteWord]
      rw [ih]
      by_cases hy : y = i
      · subst y
        simp [left_right_comm, right_single, map_add, map_smul]
      · simp [hy, left_right_comm, map_add, map_smul]

theorem delete_left_ne (q : α → α → Rˣ) (positive : Bool)
    (i x : α) (hxi : x ≠ i) (F : WordPoly R α) :
    delete q positive i (left x F) =
      (qSign q positive i x : R) • left x (delete q positive i F) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG, smul_add]
  | single w c =>
      simp [deleteWord, hxi, smul_smul, mul_comm, mul_left_comm, mul_assoc]

theorem delete_left_head (q : α → α → Rˣ) (positive : Bool)
    (i : α) (F : WordPoly R α) :
    delete q positive i (left i F) = F +
      (qSign q positive i i : R) • left i (delete q positive i F) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG, add_add_add_comm, smul_add]
  | single w c =>
      simp [deleteWord, smul_add, smul_smul, mul_comm, mul_left_comm, mul_assoc]

theorem delete_right_ne (q : α → α → Rˣ) (positive : Bool)
    (i x : α) (hxi : x ≠ i) (F : WordPoly R α) :
    delete q positive i (right x F) = right x (delete q positive i F) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG]
  | single w c =>
      simp [deleteWord_append_right_ne q positive i x hxi w]

/-- Diagonal weight by the complete word; used only to compute deletion of a
terminal occurrence. -/
def wordWeight (q : α → α → Rˣ) (positive : Bool) (i : α) :
    WordPoly R α →ₗ[R] WordPoly R α :=
  Finsupp.lsum R (fun w =>
    coefficientMap (Finsupp.single w (qSignWord q positive i w : R)))

@[simp] theorem wordWeight_single (q : α → α → Rˣ) (positive : Bool)
    (i : α) (w : List α) (c : R) :
    wordWeight q positive i (Finsupp.single w c) =
      Finsupp.single w (c * (qSignWord q positive i w : R)) := by
  simp [wordWeight, coefficientMap]

theorem wordWeight_left (q : α → α → Rˣ) (positive : Bool)
    (i x : α) (F : WordPoly R α) :
    wordWeight q positive i (left x F) =
      (qSign q positive i x : R) • left x (wordWeight q positive i F) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG, smul_add]
  | single w c =>
      simp only [left_single, wordWeight_single, map_smul, Finsupp.smul_single]
      congr 1
      simp [qSignWord, mul_comm, mul_left_comm, mul_assoc]

theorem wordWeight_right (q : α → α → Rˣ) (positive : Bool)
    (i x : α) (F : WordPoly R α) :
    wordWeight q positive i (right x F) =
      (qSign q positive i x : R) • right x (wordWeight q positive i F) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG, smul_add]
  | single w c =>
      simp only [right_single, wordWeight_single, map_smul, Finsupp.smul_single]
      congr 1
      simp [qSignWord_append, qSignWord, mul_comm, mul_left_comm, mul_assoc]

theorem deleteWord_append_right_head (q : α → α → Rˣ) (positive : Bool)
    (i : α) (w : List α) :
    deleteWord q positive i (w ++ [i]) =
      Finsupp.single w (qSignWord q positive i w : R) +
        right i (deleteWord q positive i w) := by
  induction w with
  | nil => simp [deleteWord, qSignWord]
  | cons x xs ih =>
      simp only [List.cons_append, deleteWord]
      rw [ih]
      by_cases hx : x = i
      · subst x
        simp [left_right_comm, right_single, qSignWord, map_add, map_smul,
          smul_add, smul_smul, mul_assoc] <;> abel
      · simp [hx, left_right_comm, right_single, qSignWord, map_add, map_smul,
          smul_add, smul_smul, mul_assoc]

theorem delete_right_head (q : α → α → Rˣ) (positive : Bool)
    (i : α) (F : WordPoly R α) :
    delete q positive i (right i F) =
      wordWeight q positive i F + right i (delete q positive i F) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG, add_add_add_comm]
  | single w c =>
      simp [deleteWord_append_right_head, smul_add, smul_smul,
        mul_comm, mul_left_comm, mul_assoc]

theorem wordWeight_Dq (q : α → α → Rˣ) (positive : Bool)
    (i a : α) (P : List α) :
    wordWeight q positive i (Dq q a P) =
      (qSignWord q positive i (P ++ [a]) : R) • Dq q a P := by
  induction P with
  | nil =>
      simp [Dq, qSignWord]
  | cons x xs ih =>
      rw [Dq, map_sub, wordWeight_left, map_smul, wordWeight_right, ih]
      simp only [map_smul, smul_smul, smul_sub]
      simp [qSignWord, mul_comm, mul_left_comm, mul_assoc]

theorem delete_Dq_absent (q : α → α → Rˣ) (positive : Bool)
    (i a : α) (P : List α) (hi : i ∉ P ++ [a]) :
    delete q positive i (Dq q a P) = 0 := by
  induction P with
  | nil =>
      simp [Dq, deleteWord_absent q positive i [a] hi]
  | cons x xs ih =>
      have hpair : i ≠ x ∧ i ∉ xs ++ [a] := by simpa using hi
      have hxi : x ≠ i := Ne.symm hpair.1
      rw [Dq, map_sub, delete_left_ne q positive i x hxi, map_smul,
        delete_right_ne q positive i x hxi, ih hpair.2]
      simp

theorem delete_Dq_head (q : α → α → Rˣ) (positive : Bool)
    (i a : α) (C : List α) (hi : i ∉ C ++ [a]) :
    delete q positive i (Dq q a (i :: C)) =
      (1 - (qWord q i (C ++ [a]) : R) *
        (qSignWord q positive i (C ++ [a]) : R)) • Dq q a C := by
  rw [Dq, map_sub, delete_left_head, map_smul, delete_right_head,
    delete_Dq_absent q positive i a C hi, wordWeight_Dq]
  simp [sub_smul, smul_smul]

theorem delete_Dq_head_neg (q : α → α → Rˣ)
    (i a : α) (C : List α) (hi : i ∉ C ++ [a]) :
    delete q false i (Dq q a (i :: C)) = 0 := by
  rw [delete_Dq_head q false i a C hi, qSignWord_neg]
  simp

theorem delete_Dq_head_pos (q : α → α → Rˣ)
    (i a : α) (C : List α) (hi : i ∉ C ++ [a]) :
    delete q true i (Dq q a (i :: C)) =
      (1 - (qWord q i (C ++ [a]) : R) ^ 2) • Dq q a C := by
  rw [delete_Dq_head q true i a C hi, qSignWord_pos]
  ring

theorem qWord_insert (q : α → α → Rˣ) (x i : α) (P C : List α) :
    qWord q x (P ++ [i] ++ C) =
      q x i * qWord q x (P ++ C) := by
  simp [qWord_append, qWord, mul_comm, mul_left_comm, mul_assoc]

theorem delete_Dq_insert_neg (q : α → α → Rˣ)
    (i a : α) (P C : List α)
    (hP : i ∉ P) (hC : i ∉ C ++ [a]) :
    delete q false i (Dq q a (P ++ [i] ++ C)) = 0 := by
  induction P with
  | nil => simpa using delete_Dq_head_neg q i a C hC
  | cons x xs ih =>
      have hpair : i ≠ x ∧ i ∉ xs := by simpa using hP
      have hxi : x ≠ i := Ne.symm hpair.1
      simp only [List.cons_append, Dq, map_sub]
      rw [delete_left_ne q false i x hxi, map_smul,
        delete_right_ne q false i x hxi, ih hpair.2]
      simp

theorem delete_Dq_insert_pos (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x)
    (i a : α) (P C : List α)
    (hP : i ∉ P) (hC : i ∉ C ++ [a]) :
    delete q true i (Dq q a (P ++ [i] ++ C)) =
      ((qWord q i P : R) *
        (1 - (qWord q i (C ++ [a]) : R) ^ 2)) •
          Dq q a (P ++ C) := by
  induction P with
  | nil => simpa [qWord] using delete_Dq_head_pos q i a C hC
  | cons x xs ih =>
      have hpair : i ≠ x ∧ i ∉ xs := by simpa using hP
      have hxi : x ≠ i := Ne.symm hpair.1
      simp only [List.cons_append, Dq, map_sub]
      rw [delete_left_ne q true i x hxi, map_smul,
        delete_right_ne q true i x hxi, ih hpair.2]
      have hq : qWord q x ((xs ++ [i] ++ C) ++ [a]) =
          q x i * qWord q x ((xs ++ C) ++ [a]) := by
        simpa only [List.append_assoc] using qWord_insert q x i xs (C ++ [a])
      rw [hq]
      rw [hsym x i]
      simp [qSign, qWord, map_smul, smul_sub, smul_smul,
        mul_comm, mul_left_comm, mul_assoc]

theorem left_apply_cons (x y : α) (w : List α) (F : WordPoly R α) :
    left x F (y :: w) = if x = y then F w else 0 := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG =>
      simp only [map_add, Finsupp.add_apply, hF, hG]
      by_cases hxy : x = y <;> simp [hxy]
  | single v c =>
      by_cases hxy : x = y
      · subst y
        simp [left_single, Finsupp.single_apply]
      · simp [left_single, Finsupp.single_apply, hxy]

theorem left_apply_nil (x : α) (F : WordPoly R α) : left x F [] = 0 := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG]
  | single w c => simp [left_single]

theorem right_apply_ending_ne (x a : α) (hxa : x ≠ a)
    (F : WordPoly R α) (V : List α) :
    right x F (V ++ [a]) = 0 := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF, hG]
  | single w c =>
      simp only [right_single, Finsupp.single_apply]
      apply if_neg
      intro heq
      have hr := congrArg List.reverse heq
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append] at hr
      have : x = a := (List.cons.inj hr).1
      exact hxa this

theorem Dq_ending_anchor (q : α → α → Rˣ) (a : α) (P V : List α)
    (ha : a ∉ P) :
    Dq q a P (V ++ [a]) = if V = P then 1 else 0 := by
  induction P generalizing V with
  | nil =>
      simp [Dq, Finsupp.single_apply]
  | cons x xs ih =>
      have hpair : a ≠ x ∧ a ∉ xs := by simpa using ha
      have hxa : x ≠ a := Ne.symm hpair.1
      rw [Dq]
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [right_apply_ending_ne x a hxa]
      simp only [mul_zero, sub_zero]
      cases V with
      | nil =>
          simp only [List.nil_append]
          rw [left_apply_cons]
          simp [hxa]
      | cons y ys =>
          change ((left x) (Dq q a xs)) (y :: (ys ++ [a])) =
            if y :: ys = x :: xs then 1 else 0
          rw [left_apply_cons]
          by_cases hxy : x = y
          · subst y
            simp [ih ys hpair.2]
          · have hyx : y ≠ x := Ne.symm hxy
            simp [hxy, hyx]

/-- Both literal deletion identities on a multilinear input word. -/
theorem deletion_B3 (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x)
    (i a : α) (P C : List α)
    (hN : (P ++ [i] ++ C ++ [a]).Nodup) :
    delete q false i (Dq q a (P ++ [i] ++ C)) = 0 ∧
      delete q true i (Dq q a (P ++ [i] ++ C)) =
        ((qWord q i P : R) *
          (1 - (qWord q i (C ++ [a]) : R) ^ 2)) •
            Dq q a (P ++ C) := by
  have hsplit : (P ++ ([i] ++ (C ++ [a]))).Nodup := by
    simpa only [List.append_assoc] using hN
  have hP : i ∉ P := by
    intro hi
    have hd := (List.nodup_append.mp hsplit).2.2 i hi i (by simp)
    exact hd rfl
  have htail : (i :: (C ++ [a])).Nodup := by
    exact List.Nodup.of_append_right (by simpa only [List.singleton_append] using hsplit)
  have hC : i ∉ C ++ [a] := (List.nodup_cons.mp htail).1
  exact ⟨delete_Dq_insert_neg q i a P C hP hC,
    delete_Dq_insert_pos q hsym i a P C hP hC⟩

end
end YMEYM.BraidedDynkin099
