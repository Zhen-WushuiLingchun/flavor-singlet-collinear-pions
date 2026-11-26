import YMEYM.HiddenZerosFrozen

/-! A single released nonadjacent contraction picks out the singleton side branch. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM

universe u

noncomputable section

private theorem nodup_cyc_tail (r j : ℕ) : (cyc r j).tail.Nodup :=
  (List.nodup_rotate.mpr (List.nodup_finRange r)).sublist (List.tail_sublist _)

private theorem second_middle_iff {α : Type*} {a : α} {L M R : List α}
    (hnd : (L ++ (M ++ R)).Nodup) (hl : 0 < L.length) (hm : 0 < M.length)
    (ha : (L ++ (M ++ R)).getD 1 a = a) :
    a ∈ M ↔ L.length = 1 := by
  have hlen : 1 < (L ++ (M ++ R)).length := by
    simp only [List.length_append]
    omega
  rw [List.getD_eq_getElem _ _ hlen] at ha
  constructor
  · intro h
    by_contra hbad
    have h1 : 1 < L.length := by omega
    rw [List.getElem_append_left h1] at ha
    have hdis := (List.nodup_append'.mp hnd).2.2
    exact List.disjoint_left.mp hdis (ha ▸ List.getElem_mem h1) (List.mem_append_left R h)
  · intro h
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at ha
    exact ha ▸ List.getElem_mem (by omega)

private theorem tail_second_left {r : ℕ} (hr : 6 ≤ r) (i3 : Fin r) (hi : i3.val = 2) :
    ((cyc r 0).tail).getD 1 i3 = i3 := by
  have hl : 1 < (cyc r 0).tail.length := by simp [cyc]; omega
  rw [List.getD_eq_getElem _ _ hl]
  apply Fin.ext
  simp [cyc, hi]

private theorem tail_second_right {r : ℕ} (hr : 6 ≤ r) (ir : Fin r) (hi : ir.val = r - 1) :
    ((cyc r 1).tail.reverse).getD 1 ir = ir := by
  have hl : 1 < (cyc r 1).tail.reverse.length := by simp [cyc]; omega
  rw [List.getD_eq_getElem _ _ hl]
  apply Fin.ext
  simp only [List.getElem_reverse, List.getElem_tail, List.length_tail, cyc,
    List.length_rotate, List.length_finRange, List.getElem_rotate, List.getElem_finRange]
  change (r - 1 - 1 - 1 + 1 + 1) % r = ir.val
  rw [hi, show r - 1 - 1 - 1 + 1 + 1 = r - 1 by omega, Nat.mod_eq_of_lt (by omega)]

theorem threeBlocks_spec {r : ℕ} {w : List (Fin r)} {p : List (List (Fin r))}
    (hp : p ∈ threeBlocks r w) :
    ∃ L M R : List (Fin r), p = [L, M, R] ∧ L ++ (M ++ R) = w ∧
      0 < L.length ∧ 0 < M.length ∧ 0 < R.length := by
  obtain ⟨hodd, hn⟩ := List.mem_filter.mp hp
  have hlen : p.length = 3 := of_decide_eq_true hn
  have hflat := CayleyTrees.flatten_of_mem_oddSplits hodd
  have hne := (CayleyTrees.mem_oddSplits_iff.mp hodd).2.1
  obtain ⟨L, M, R, rfl⟩ : ∃ L M R : List (Fin r), p = [L, M, R] := by
    rcases p with _ | ⟨L, _ | ⟨M, _ | ⟨R, _ | ⟨a,p⟩⟩⟩⟩
    all_goals simp at hlen
    exact ⟨L, M, R, rfl⟩
  exact ⟨L, M, R, rfl, by simpa using hflat,
    List.length_pos_of_ne_nil (hne L (by simp)),
    List.length_pos_of_ne_nil (hne M (by simp)),
    List.length_pos_of_ne_nil (hne R (by simp))⟩

private theorem leftFilter {r : ℕ} (hr : 6 ≤ r) (i3 : Fin r) (hi3 : i3.val = 2) :
    ((threeBlocks r (cyc r 0).tail).filter fun p => decide (i3 ∈ p.getD 1 [])) =
      ((threeBlocks r (cyc r 0).tail).filter fun p => (p.getD 0 []).length = 1) := by
  apply List.filter_congr
  intro p hp
  obtain ⟨L, M, R, rfl, hcut, hL, hM, _⟩ := threeBlocks_spec hp
  have hnd : (L ++ (M ++ R)).Nodup := hcut.symm ▸ nodup_cyc_tail r 0
  have hsec := tail_second_left hr i3 hi3
  rw [← hcut] at hsec
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  exact decide_eq_decide.mpr (second_middle_iff hnd hL hM hsec)

private theorem rightFilter {r : ℕ} (hr : 6 ≤ r) (ir : Fin r) (hir : ir.val = r - 1) :
    ((threeBlocks r (cyc r 1).tail).filter fun p => decide (ir ∈ p.getD 1 [])) =
      ((threeBlocks r (cyc r 1).tail).filter fun p => (p.getD 2 []).length = 1) := by
  apply List.filter_congr
  intro p hp
  obtain ⟨L, M, R, rfl, hcut, _, hM, hR⟩ := threeBlocks_spec hp
  have he : R.reverse ++ (M.reverse ++ L.reverse) = (cyc r 1).tail.reverse := by
    rw [← hcut]
    simp [List.reverse_append, List.append_assoc]
  have hnd : (R.reverse ++ (M.reverse ++ L.reverse)).Nodup := by
    rw [he, List.nodup_reverse]
    exact nodup_cyc_tail r 1
  have hsec := tail_second_right hr ir hir
  rw [← he] at hsec
  have hg := second_middle_iff hnd (by simpa using hR) (by simpa using hM) hsec
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  exact decide_eq_decide.mpr (by simpa using hg)

theorem twoRoot_of_skinnyRelease (hrelease : SkinnyReleaseContract.{u}) : TwoRootContract.{u} := by
  intro K _ _ im r s i1 i2 i3 ir him hr he htab hreg hi1 hi2 hi3 hir
  have h1 (j : Fin r) : cycAdj r i1 j ↔ j.val = 1 ∨ j.val = r - 1 := by
    unfold cycAdj
    rw [hi1, Nat.mod_eq_of_lt (show 0+1 < r by omega)]
    have hj := j.isLt
    by_cases hb : j.val + 1 < r
    · rw [Nat.mod_eq_of_lt hb]
      omega
    · have e : j.val + 1 = r := by omega
      rw [e, Nat.mod_self]
      omega
  have h2 (j : Fin r) : cycAdj r i2 j ↔ j.val = 0 ∨ j.val = 2 := by
    unfold cycAdj
    rw [hi2, Nat.mod_eq_of_lt (show 1+1 < r by omega)]
    have hj := j.isLt
    by_cases hb : j.val + 1 < r
    · rw [Nat.mod_eq_of_lt hb]
      omega
    · have e : j.val + 1 = r := by omega
      rw [e, Nat.mod_self]
      omega
  constructor
  · rintro ⟨tc, hs⟩
    have h := hrelease K im r s i1 i3 him hr he htab hreg tc
      (fun e => by have := congrArg Fin.val e; omega) (by rw [h1]; omega)
      (fun j hji hAdj hj3 => by
        rw [h1] at hAdj
        have h0 : j.val ≠ 0 := by intro e; exact hji (Fin.ext (e.trans hi1.symm))
        have h3 : j.val ≠ 2 := by intro e; exact hj3 (Fin.ext (e.trans hi3.symm))
        have hj := j.isLt
        exact hs j (by omega) (by omega))
    rw [hi1, leftFilter hr i3 hi3] at h
    rw [h, «GL»]
    ring
  · rintro ⟨tc, hs⟩
    have h := hrelease K im r s i2 ir him hr he htab hreg tc
      (fun e => by have := congrArg Fin.val e; omega) (by rw [h2]; omega)
      (fun j hji hAdj hjr => by
        rw [h2] at hAdj
        have h1 : j.val ≠ 1 := by intro e; exact hji (Fin.ext (e.trans hi2.symm))
        have hm : j.val ≠ r-1 := by intro e; exact hjr (Fin.ext (e.trans hir.symm))
        have hj := j.isLt
        exact hs j (by omega) (by omega))
    rw [hi2, rightFilter hr ir hir] at h
    rw [h, GR]
    ring

end
end PionProjection.HiddenZeros

