import YMEYM.ActualVectorCyclic283YM

set_option autoImplicit false

namespace PionProjection.Contact.CopySoftModel

open YMEYM TensorWardYM282

section Splits

variable {V : Type*} [AddCommGroup V]

theorem sum2_append (x y : List ℕ) (hx : x ≠ []) (hy : y ≠ [])
    (f : List ℕ → List ℕ → V) :
    sum2 (x ++ y) f =
      sum2 x (fun a b => f a (b ++ y)) + f x y +
        sum2 y (fun a b => f (x ++ a) b) := by
  induction x generalizing f with
  | nil => exact (hx rfl).elim
  | cons a x ih =>
    cases x with
    | nil => simp only [List.singleton_append, sum2_cons a hy, sum2_singleton, zero_add]
    | cons b u =>
      have hbu : b :: u ≠ [] := by simp
      have hbuy : (b :: u) ++ y ≠ [] := by simp
      change sum2 (a :: (b :: u ++ y)) f = _
      rw [sum2_cons a hbuy, sum2_cons a hbu]
      rw [ih hbu (fun x z => f (a :: x) z)]
      simp only [List.cons_append, add_assoc]

theorem sum2_soft_middle (x y : List ℕ) (ℓ : ℕ) (hx : x ≠ []) (hy : y ≠ [])
    (f : List ℕ → List ℕ → V) :
    sum2 (x ++ ℓ :: y) f =
      sum2 x (fun a b => f a (b ++ ℓ :: y)) + f x (ℓ :: y) +
        (f (x ++ [ℓ]) y + sum2 y (fun a b => f (x ++ ℓ :: a) b)) := by
  rw [sum2_append x (ℓ :: y) hx (by simp), sum2_cons ℓ hy]

end Splits

section BoundarySign

variable {K : Type*} [Field K]

def softSign (ℓ : ℕ) (x : List ℕ) : K :=
  if ℓ ∈ x then (if x.head? = some ℓ then 1 else 0) -
    (if x.getLast? = some ℓ then 1 else 0) else 1

def dropSoft (ℓ : ℕ) (w : List ℕ) : List ℕ := w.filter (fun a => a != ℓ)

theorem dropSoft_of_absent {ℓ : ℕ} {w : List ℕ} (h : ℓ ∉ w) : dropSoft ℓ w = w := by
  apply List.filter_eq_self.mpr
  intro a ha
  simp only [bne_iff_ne]
  rintro rfl
  exact h ha

theorem dropSoft_insert {ℓ : ℕ} {pre post : List ℕ} (hp : ℓ ∉ pre) (hq : ℓ ∉ post) :
    dropSoft ℓ (pre ++ ℓ :: post) = pre ++ post := by
  unfold dropSoft
  rw [List.filter_append]
  simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false]
  change dropSoft ℓ pre ++ dropSoft ℓ post = pre ++ post
  rw [dropSoft_of_absent hp, dropSoft_of_absent hq]

theorem sign_of_absent {ℓ : ℕ} {w : List ℕ} (h : ℓ ∉ w) : softSign (K := K) ℓ w = 1 := by
  simp [softSign, h]

theorem sign_singleton (ℓ : ℕ) : softSign (K := K) ℓ [ℓ] = 0 := by simp [softSign]

private theorem head_append_not_soft {x y : List ℕ} {ℓ : ℕ} (hx : x ≠ []) (ha : ℓ ∉ x) :
    (x ++ y).head? ≠ some ℓ := by
  intro he
  have hp : (x ++ y).head? = x.head? := List.head?_append_of_ne_nil x hx
  apply ha
  exact List.mem_of_head? (hp.symm.trans he)

private theorem last_append_not_soft {x y : List ℕ} {ℓ : ℕ} (hy : y ≠ []) (ha : ℓ ∉ y) :
    (x ++ y).getLast? ≠ some ℓ := by
  intro he
  have hp : (x ++ y).getLast? = y.getLast? := by
    rw [List.getLast?_eq_some_getLast (by simp [hy]), List.getLast?_eq_some_getLast hy,
      List.getLast_append_right hy]
  apply ha
  exact List.mem_of_getLast? (hp.symm.trans he)

theorem sign_head {ℓ : ℕ} {w : List ℕ} (h : ℓ ∉ w) (hn : w ≠ []) :
    softSign (K := K) ℓ (ℓ :: w) = 1 := by
  have hlast : (ℓ :: w).getLast? ≠ some ℓ := last_append_not_soft (x := [ℓ]) hn h
  rw [softSign, ite_eq_left (by simp), ite_eq_right hlast, List.head?_cons, ite_eq_left rfl, sub_zero]

theorem sign_tail {ℓ : ℕ} {w : List ℕ} (h : ℓ ∉ w) (hn : w ≠ []) :
    softSign (K := K) ℓ (w ++ [ℓ]) = -1 := by
  have hhead := head_append_not_soft (y := [ℓ]) hn h
  rw [softSign, ite_eq_left (by simp), ite_eq_right hhead, List.getLast?_concat, ite_eq_left rfl, zero_sub]

theorem sign_middle {ℓ : ℕ} {x y : List ℕ} (hx : ℓ ∉ x) (hy : ℓ ∉ y)
    (hxn : x ≠ []) (hyn : y ≠ []) : softSign (K := K) ℓ (x ++ ℓ :: y) = 0 := by
  have hhead := head_append_not_soft (y := ℓ :: y) hxn hx
  have htail := last_append_not_soft (x := x ++ [ℓ]) hyn hy
  have htail' : (x ++ ℓ :: y).getLast? ≠ some ℓ := by simpa [List.append_assoc] using htail
  rw [softSign, ite_eq_left (by simp), ite_eq_right hhead, ite_eq_right htail', sub_zero]

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Every internal insertion appears as the two oriented placements at the
same binary split. Contributions of a soft singleton lie in the end terms. -/
theorem sum2_boundary_delete (w : List ℕ) (ℓ : ℕ) (hnd : w.Nodup)
    (f : List ℕ → List ℕ → V) :
    sum2 w (fun x y => (softSign (K := K) ℓ x * softSign (K := K) ℓ y) •
      f (dropSoft ℓ x) (dropSoft ℓ y)) =
      softSign (K := K) ℓ w • sum2 (dropSoft ℓ w) f := by
  by_cases hm : ℓ ∈ w
  · obtain ⟨x, y, rfl⟩ := List.mem_iff_append.mp hm
    have hleft : ℓ ∉ x := by
      have hsplit := List.nodup_append.mp hnd
      intro h
      exact hsplit.2.2 ℓ h ℓ (by simp) rfl
    have hright := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
    let g := fun x y => (softSign (K := K) ℓ x * softSign (K := K) ℓ y) •
      f (dropSoft ℓ x) (dropSoft ℓ y)
    change sum2 (x ++ ℓ :: y) g = _
    rcases eq_or_ne x [] with rfl | hx
    · simp only [List.nil_append] at hnd ⊢
      rcases eq_or_ne y [] with rfl | hy
      · simp [sum2_singleton, sign_singleton]
      · rw [sum2_cons ℓ hy, sign_head hright hy]
        change g [ℓ] y + sum2 y (fun a b => g (ℓ :: a) b) = _
        have h0 : g [ℓ] y = 0 := by simp [g, sign_singleton]
        rw [h0, zero_add, one_smul]
        have hd : dropSoft ℓ (ℓ :: y) = y := by simpa using
          (dropSoft_insert (ℓ := ℓ) (pre := []) (post := y) (by simp) hright)
        rw [hd]
        apply sum2_congr
        intro a b hab ha hb
        have hna : ℓ ∉ a := fun h => hright (hab ▸ List.mem_append_left _ h)
        have hnb : ℓ ∉ b := fun h => hright (hab ▸ List.mem_append_right _ h)
        have hda : dropSoft ℓ (ℓ :: a) = a := by simpa using
          (dropSoft_insert (ℓ := ℓ) (pre := []) (post := a) (by simp) hna)
        simp [g, sign_head hna ha, sign_of_absent hnb, hda, dropSoft_of_absent hnb]
    · rcases eq_or_ne y [] with rfl | hy
      · change sum2 (x ++ [ℓ]) g = _
        rw [ActualVectorCyclic283.sum2_append_singleton x ℓ hx, sign_tail hleft hx,
          dropSoft_insert hleft (by simp), List.append_nil]
        have h0 : g x [ℓ] = 0 := by simp [g, sign_singleton]
        rw [h0, add_zero]
        let v : V →ₗ[K] V := LinearMap.lsmul K V (-1 : K)
        change _ = v.toAddMonoidHom (sum2 x f)
        rw [sum2_map_hom v.toAddMonoidHom]
        apply sum2_congr
        intro a b hab ha hb
        have hna : ℓ ∉ a := fun h => hleft (hab ▸ List.mem_append_left _ h)
        have hnb : ℓ ∉ b := fun h => hleft (hab ▸ List.mem_append_right _ h)
        have hdb : dropSoft ℓ (b ++ [ℓ]) = b := by
          simpa using (dropSoft_insert (ℓ := ℓ) (pre := b) (post := []) hnb (by simp))
        simp [g, v, sign_of_absent hna, sign_tail hnb hb, hdb, dropSoft_of_absent hna]
      · rw [sum2_soft_middle x y ℓ hx hy g, sign_middle hleft hright hx hy, zero_smul]
        have h₁ : (sum2 x fun a b => g a (b ++ ℓ :: y)) = 0 := by
          rw [sum2_congr (g := fun _ _ => (0 : V)), sum2_zero]
          intro a b hab ha hb
          have hn : ℓ ∉ b := fun h => hleft (hab ▸ List.mem_append_right _ h)
          simp [g, sign_middle hn hright hb hy]
        have h₂ : (sum2 y fun a b => g (x ++ ℓ :: a) b) = 0 := by
          rw [sum2_congr (g := fun _ _ => (0 : V)), sum2_zero]
          intro a b hab ha hb
          have hn : ℓ ∉ a := fun h => hright (hab ▸ List.mem_append_left _ h)
          simp [g, sign_middle hleft hn hx ha]
        have hda : dropSoft ℓ (ℓ :: y) = y := by simpa using
          (dropSoft_insert (ℓ := ℓ) (pre := []) (post := y) (by simp) hright)
        have hdb : dropSoft ℓ (x ++ [ℓ]) = x := by simpa using
          (dropSoft_insert (ℓ := ℓ) (pre := x) (post := []) hleft (by simp))
        rw [h₁, h₂]
        simp [g, sign_of_absent hleft, sign_of_absent hright, sign_head hright hy,
          sign_tail hleft hx, hda, hdb, dropSoft_of_absent hleft, dropSoft_of_absent hright]
  · rw [dropSoft_of_absent hm, sign_of_absent hm, one_smul]
    apply sum2_congr
    intro a b hab ha hb
    have hn₁ : ℓ ∉ a := fun h => hm (hab ▸ List.mem_append_left _ h)
    have hn₂ : ℓ ∉ b := fun h => hm (hab ▸ List.mem_append_right _ h)
    simp [dropSoft_of_absent hn₁, dropSoft_of_absent hn₂, sign_of_absent hn₁, sign_of_absent hn₂]

end BoundarySign
end PionProjection.Contact.CopySoftModel
