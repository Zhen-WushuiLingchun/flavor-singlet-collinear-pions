import YMEYM.HiddenZerosQuarticNaturality
import YMEYM.HiddenZerosTwoRoot

/-! The coefficients only use the Gram form on the hard labels that survive the two-pion split. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM

universe u

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private def generators (K : Type*) [Field K] (r : ℕ) : Set (Fin r → K) :=
  {v | v = src K r ∨ ∃ a : Fin r, 2 ≤ a.val ∧ v = leg K r a}

omit [CharZero K] in
private theorem form_src_value {r : ℕ} (s : Fin r → Fin r → K) :
    form r s (src K r) (src K r) = virtuality r s := by
  simp only [form, gmat, Matrix.toBilin'_apply, Matrix.of_apply, src, neg_mul, one_mul,
    mul_neg, mul_one, neg_neg, virtuality]

private theorem form_src_leg {r : ℕ} (s : Fin r → Fin r → K) (a : Fin r) :
    form r s (leg K r a) (src K r) = charge r s a / 2 := by
  have h := tBlock_leg_eq_charge s a
  simp only [ChiralAction.tBlock, CayleyTrees.total, List.sum_singleton] at h
  linear_combination h / 2

omit [CharZero K] in
private theorem form_symm {r : ℕ} (s : Fin r → Fin r → K) (hs : IsTable r s) (x y : Fin r → K) :
    form r s x y = form r s y x := by
  apply QTDSQuarticAction238.metric_bilin_symm
  ext a b
  change s b a / 2 = s a b / 2
  rw [hs.1 a b]

private theorem forms_agree {r : ℕ} (s s' : Fin r → Fin r → K) (hs : IsTable r s) (hs' : IsTable r s')
    (hp : ∀ a b : Fin r, 2 ≤ a.val → 2 ≤ b.val → s a b = s' a b)
    (ht : ∀ a : Fin r, 2 ≤ a.val → charge r s a = charge r s' a)
    (hv : virtuality r s = virtuality r s') :
    ∀ x ∈ Submodule.span K (generators K r), ∀ y ∈ Submodule.span K (generators K r),
      form r s x y = form r s' x y := by
  intro x hx y hy
  refine Submodule.span_induction₂
    (p := fun x y _ _ => form r s x y = form r s' x y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · intro a b ha hb
    change a = src K r ∨ ∃ i : Fin r, 2 ≤ i.val ∧ a = leg K r i at ha
    change b = src K r ∨ ∃ j : Fin r, 2 ≤ j.val ∧ b = leg K r j at hb
    rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with rfl | ⟨j, hj, rfl⟩
    · rw [form_src_value, form_src_value, hv]
    · rw [form_symm s hs (src K r), form_symm s' hs' (src K r), form_src_leg, form_src_leg, ht j hj]
    · rw [form_src_leg, form_src_leg, ht i hi]
    · rw [form_leg, form_leg, hp i j hi hj]
  · intros; simp
  · intros; simp
  · intro a b c _ _ _ ha hb
    simp only [map_add, LinearMap.add_apply, ha, hb]
  · intro a b c _ _ _ hb hc
    simp only [map_add, hb, hc]
  · intro x a b _ _ h
    simp only [map_smul, LinearMap.smul_apply, h]
  · intro x a b _ _ h
    simp only [map_smul, h]

omit [CharZero K] in
private theorem vec_supported {r : ℕ} (w : List (Fin r)) (hw : ∀ a ∈ w, 2 ≤ a.val) :
    ∀ x ∈ vec K r w, x ∈ Submodule.span K (generators K r) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact Submodule.subset_span (Or.inr ⟨a, hw a ha, rfl⟩)

private theorem currents_agree {r : ℕ} (s s' : Fin r → Fin r → K) (im : K)
    (h : ∀ x ∈ Submodule.span K (generators K r), ∀ y ∈ Submodule.span K (generators K r),
      form r s x y = form r s' x y)
    (w : List (Fin r)) (hw : ∀ a ∈ w, 2 ≤ a.val) (pol : Bool) :
    JQ r s im pol w = JQ r s' im pol w ∧ Jphi r s im pol w = Jphi r s' im pol w := by
  let S := Submodule.span K (generators K r)
  have hP : src K r ∈ S := Submodule.subset_span (Or.inl rfl)
  have hw' : ∀ x ∈ vec K r w, x ∈ S := vec_supported w hw
  have hroot : rootLeg K r w ∈ S := by
    unfold rootLeg
    exact S.neg_mem (S.add_mem (S.toAddSubmonoid.list_sum_mem hw') hP)
  constructor
  · unfold JQ
    rw [quarticCurrents_agree (gmat r s) (gmat r s') im h _ hw']
  · unfold Jphi
    by_cases hh : w.length = 1
    · simp only [hh, ite_true]
    · rw [ite_eq_right hh, ite_eq_right hh, h _ hroot _ hroot]
      unfold dm form
      have hm (x : Fin r → K) (hx : x ∈ vec K r w ++ [rootLeg K r w]) : x ∈ S := by
        rcases List.mem_append.mp hx with hx | hx
        · exact hw' x hx
        · rwa [List.mem_singleton.mp hx]
      rw [quarticSource_agree (gmat r s) (gmat r s') im h (src K r) hP _ _ hm]

omit [CharZero K] in
private theorem singleton_currents {r : ℕ} (s : Fin r → Fin r → K) (im : K) (a : Fin r) (pol : Bool) :
    JQ r s im pol [a] = 1 ∧ Jphi r s im pol [a] = 0 := by
  simp [JQ, Jphi, vec, QTDSQuarticAction238.quarticCurrents_single]

private theorem tail_avoids_first {α : Type*} {w : List α} {x : α}
    (hn : w.Nodup) (hne : w ≠ []) (h : w.getD 0 x = x) : x ∉ w.tail := by
  cases w with
  | nil => contradiction
  | cons a w =>
    rw [List.getD_cons_zero] at h
    simpa only [h, List.tail_cons] using (List.nodup_cons.mp hn).1

private theorem cyc_head {r j : ℕ} (hr : 0 < r) (a : Fin r) (ha : a.val = j % r) :
    (cyc r j).getD 0 a = a := by
  rw [List.getD_eq_getElem _ _ (by simpa [cyc] using hr)]
  apply Fin.ext
  simp [cyc, ha]

private theorem tail_left_head {r : ℕ} (hr : 6 ≤ r) (a : Fin r) (ha : a.val = 1) :
    (cyc r 0).tail.getD 0 a = a := by
  have h : 0 < (cyc r 0).tail.length := by simp [cyc]; omega
  rw [List.getD_eq_getElem _ _ h]
  apply Fin.ext
  simp [cyc, ha]

private theorem tail_right_last {r : ℕ} (hr : 6 ≤ r) (a : Fin r) (ha : a.val = 0) :
    (cyc r 1).tail.reverse.getD 0 a = a := by
  have h : 0 < (cyc r 1).tail.reverse.length := by simp [cyc]; omega
  rw [List.getD_eq_getElem _ _ h]
  apply Fin.ext
  simp only [List.getElem_reverse, List.getElem_tail, List.length_tail, cyc,
    List.length_rotate, List.length_finRange, List.getElem_finRange, List.getElem_rotate]
  change (r - 1 - 1 - 0 + 1 + 1) % r = a.val
  rw [ha, show r - 1 - 1 - 0 + 1 + 1 = r by omega, Nat.mod_self]

private theorem length_one_eq {α : Type*} {w : List α} (hw : w.length = 1) :
    ∃ a : α, w = [a] := by
  rcases w with _ | ⟨a,w⟩
  · simp at hw
  · change w.length + 1 = 1 at hw
    have h : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨a, by rw [h]⟩

private theorem oppositePair_supported {r : ℕ} (_hr : 6 ≤ r) {w a b : List (Fin r)}
    {root adjacent : Fin r} (hroot : root.val = 0 ∨ root.val = 1)
    (hadj : if root.val = 0 then adjacent.val = 1 else adjacent.val = 0)
    (hn : w.Nodup) (havoid : root ∉ w) (hw : [adjacent] ++ (a ++ b) = w) :
    (∀ x ∈ a, 2 ≤ x.val) ∧ (∀ x ∈ b, 2 ≤ x.val) := by
  have hnd := hw.symm ▸ hn
  have havoid' := hw.symm ▸ havoid
  have hp (x : Fin r) (hx : x ∈ a ++ b) : 2 ≤ x.val := by
    have hne : x ≠ root := fun e => havoid' (e ▸ List.mem_cons_of_mem _ hx)
    have hna : x ≠ adjacent := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hx)
    have hnv : x.val ≠ root.val := fun h => hne (Fin.ext h)
    have han : x.val ≠ adjacent.val := fun h => hna (Fin.ext h)
    rcases hroot with h0 | h1
    · simp only [h0, ite_true] at hadj
      omega
    · simp only [h1, Nat.one_ne_zero, ite_false] at hadj
      omega
  exact ⟨fun x hx => hp x (List.mem_append_left b hx), fun x hx => hp x (List.mem_append_right a hx)⟩

theorem twoRootSupport : TwoRootSupportContract.{u} := by
  intro K _ _ im r s s' hr _ hs hs' hp ht hv
  have h := forms_agree s s' hs hs' hp ht hv
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have clip (j : ℕ) : (cyc r j).Nodup := List.nodup_rotate.mpr (List.nodup_finRange r)
  have hne (j : ℕ) : cyc r j ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp [cyc] at hl
    omega
  have n0 : i0 ∉ (cyc r 0).tail := tail_avoids_first (clip 0) (hne 0) (cyc_head (by omega) i0 (by simp [i0]))
  have n1 : i1 ∉ (cyc r 1).tail :=
    tail_avoids_first (clip 1) (hne 1) (cyc_head (by omega) i1 (by simp [i1, Nat.mod_eq_of_lt (show 1 < r by omega)]))
  constructor
  · unfold «GL»
    apply congrArg Neg.neg
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    obtain ⟨h₃, hlen⟩ := List.mem_filter.mp hp
    obtain ⟨L, M, R, rfl, hcut, _, _, _⟩ := threeBlocks_spec h₃
    have hl : L.length = 1 := of_decide_eq_true hlen
    obtain ⟨a, rfl⟩ := length_one_eq hl
    have he := tail_left_head hr i1 rfl
    rw [← hcut] at he
    change a = i1 at he
    subst a
    obtain ⟨hM, hR⟩ := oppositePair_supported hr (Or.inl (show i0.val = 0 from rfl))
      (by simp [i0, i1]) ((clip 0).sublist (List.tail_sublist _)) n0 hcut
    have ⟨hQM, hφM⟩ := currents_agree s s' im h M hM true
    have ⟨hQR, hφR⟩ := currents_agree s s' im h R hR false
    rcases singleton_currents s im i1 false with ⟨ha, hb⟩
    rcases singleton_currents s' im i1 false with ⟨ha', hb'⟩
    simp only [T3, ha, hb, ha', hb', hQM, hφM, hQR, hφR]
  · unfold GR
    apply congrArg Neg.neg
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    obtain ⟨h₃, hlen⟩ := List.mem_filter.mp hp
    obtain ⟨L, M, R, rfl, hcut, _, _, _⟩ := threeBlocks_spec h₃
    have hl : R.length = 1 := of_decide_eq_true hlen
    obtain ⟨a, rfl⟩ := length_one_eq hl
    have hrev : [a] ++ (M.reverse ++ L.reverse) = (cyc r 1).tail.reverse := by
      rw [← hcut]
      simp [List.reverse_append]
    have he := tail_right_last hr i0 rfl
    rw [← hrev] at he
    change a = i0 at he
    subst a
    have hnd : ((cyc r 1).tail.reverse).Nodup :=
      List.nodup_reverse.mpr ((clip 1).sublist (List.tail_sublist _))
    have hna : i1 ∉ (cyc r 1).tail.reverse := by simpa using n1
    obtain ⟨hM, hL⟩ := oppositePair_supported hr (Or.inr (show i1.val = 1 from rfl))
      (by simp [i1, i0]) hnd hna hrev
    have ⟨hQL, hφL⟩ := currents_agree s s' im h L (fun x hx => hL x (List.mem_reverse.mpr hx)) false
    have ⟨hQM, hφM⟩ := currents_agree s s' im h M (fun x hx => hM x (List.mem_reverse.mpr hx)) true
    rcases singleton_currents s im i0 false with ⟨ha, hb⟩
    rcases singleton_currents s' im i0 false with ⟨ha', hb'⟩
    simp only [T3, ha, hb, ha', hb', hQL, hφL, hQM, hφM]

end
end PionProjection.HiddenZeros

