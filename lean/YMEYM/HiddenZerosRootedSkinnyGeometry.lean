import YMEYM.HiddenZerosBase
import Mathlib.Data.Nat.ModEq

/-! Cyclic interval and charge identities for the source-rooted proof of the skinny zero. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM

noncomputable section

private abbrev cyclicWord {r : ℕ} (i : Fin r) (start : ℕ) :=
  (cyc r i.val).rotate start

private theorem cyclicWord_length {r : ℕ} (i : Fin r) (start : ℕ) :
    (cyclicWord i start).length = r := by
  simp [cyc]

private theorem segment_coord {r : ℕ} (i : Fin r) (start : ℕ)
    (pre b post : List (Fin r)) (word : cyclicWord i start = pre ++ b ++ post)
    (x : Fin r) (hx : x ∈ b) :
    ∃ k < b.length, x.val = (pre.length + k + start + i.val) % r := by
  obtain ⟨k, hk, at_k⟩ := List.mem_iff_getElem.mp hx
  let n := pre.length + k
  have hleft : n < (pre ++ b).length := by simp [n]; omega
  have hright : pre.length ≤ n := Nat.le_add_right _ _
  have hw : n < (cyclicWord i start).length := by
    rw [word, List.length_append]
    omega
  have index : n - pre.length = k := by simp [n]
  have hget : (cyclicWord i start)[n] = x := by
    simp only [word]
    rw [List.getElem_append_left hleft, List.getElem_append_right hright]
    simpa only [index] using at_k
  refine ⟨k, hk, ?_⟩
  have hval := congrArg Fin.val hget
  simp only [cyc, List.getElem_rotate, List.length_rotate, List.length_finRange,
    List.getElem_finRange] at hval
  change ((n + start) % r + i.val) % r = x.val at hval
  rw [Nat.mod_add_mod] at hval
  exact hval.symm

private theorem apart_of_gap {r start k l : ℕ} (a b : Fin r)
    (hk : k < r) (hl : l < r) (gap : k + 1 < l) (wrap : l + 1 < k + r)
    (ha : a.val = (k + start) % r) (hb : b.val = (l + start) % r) :
    a ≠ b ∧ ¬ cycAdj r a b := by
  have cancel {x y : ℕ} (h : (x + start) % r = (y + start) % r) :
      x % r = y % r :=
    Nat.ModEq.add_right_cancel' start h
  constructor
  · intro he
    have h := cancel (ha.symm.trans (congrArg Fin.val he |>.trans hb))
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h
    omega
  · rintro (hafter | hbefore)
    · have h : (k + 1 + start) % r = (l + start) % r := by
        rw [show k + 1 + start = k + start + 1 by omega, ← Nat.mod_add_mod, ← ha,
          hafter, hb]
      have h := cancel h
      rw [Nat.mod_eq_of_lt (by omega : k + 1 < r), Nat.mod_eq_of_lt hl] at h
      omega
    · have h : (l + 1 + start) % r = (k + start) % r := by
        rw [show l + 1 + start = l + start + 1 by omega, ← Nat.mod_add_mod, ← hb,
          hbefore, ha]
      have h := cancel h
      rw [Nat.mod_eq_of_lt hk] at h
      by_cases hlt : l + 1 < r
      · rw [Nat.mod_eq_of_lt hlt] at h
        omega
      · have hr : l + 1 = r := by omega
        rw [hr, Nat.mod_self] at h
        omega

private theorem apart_right {r : ℕ} (i : Fin r) (start : ℕ)
    (pre sep b post : List (Fin r))
    (word : cyclicWord i start = pre ++ [i] ++ sep ++ b ++ post)
    (nonempty : sep ≠ []) (proper : 0 < pre.length + post.length) :
    ∀ x ∈ b, x ≠ i ∧ ¬ cycAdj r i x := by
  intro x hx
  have eq_i : cyclicWord i start = pre ++ [i] ++ (sep ++ b ++ post) := by
    simpa only [List.append_assoc] using word
  have eq_x : cyclicWord i start = (pre ++ [i] ++ sep) ++ b ++ post := word
  obtain ⟨k, hk, hi⟩ := segment_coord i start pre [i] _ eq_i i (by simp)
  obtain ⟨l, hl, hv⟩ := segment_coord i start _ b post eq_x x hx
  have hk0 : k = 0 := by simp at hk; omega
  subst k
  have len : pre.length + 1 + sep.length + b.length + post.length = r := by
    simpa only [cyclicWord_length, List.length_append, List.length_singleton] using
      (congrArg List.length word).symm
  have hsep : 0 < sep.length := List.length_pos_iff.mpr nonempty
  let n := pre.length + 1 + sep.length + l
  have h := apart_of_gap (start := start + i.val) (k := pre.length) (l := n) i x
    (by omega) (by dsimp [n]; omega) (by dsimp [n]; omega) (by dsimp [n]; omega)
    (by simpa only [Nat.add_zero, Nat.add_assoc] using hi)
    (by simpa only [n, List.length_append, List.length_singleton, Nat.add_assoc] using hv)
  exact ⟨Ne.symm h.1, h.2⟩

private theorem apart_left {r : ℕ} (i : Fin r) (start : ℕ)
    (pre b sep post : List (Fin r))
    (word : cyclicWord i start = pre ++ b ++ sep ++ [i] ++ post)
    (nonempty : sep ≠ []) (proper : 0 < pre.length + post.length) :
    ∀ x ∈ b, x ≠ i ∧ ¬ cycAdj r i x := by
  intro x hx
  have eq_i : cyclicWord i start = (pre ++ b ++ sep) ++ [i] ++ post := word
  have eq_x : cyclicWord i start = pre ++ b ++ (sep ++ [i] ++ post) := by
    simpa only [List.append_assoc] using word
  obtain ⟨k, hk, hi⟩ := segment_coord i start _ [i] post eq_i i (by simp)
  obtain ⟨l, hl, hv⟩ := segment_coord i start pre b _ eq_x x hx
  have hk0 : k = 0 := by simp at hk; omega
  subst k
  have len : pre.length + b.length + sep.length + 1 + post.length = r := by
    simpa only [cyclicWord_length, List.length_append, List.length_singleton] using
      (congrArg List.length word).symm
  have hsep : 0 < sep.length := List.length_pos_iff.mpr nonempty
  let n := pre.length + b.length + sep.length
  have h := apart_of_gap (start := start + i.val) (k := pre.length + l) (l := n) x i
    (by omega) (by dsimp [n]; omega) (by dsimp [n]; omega) (by dsimp [n]; omega)
    (by simpa only [Nat.add_assoc] using hv)
    (by simpa only [n, Nat.add_zero, List.length_append, Nat.add_assoc] using hi)
  exact ⟨h.1, fun hnear => h.2 hnear.symm⟩

theorem skinny_row_right {K : Type*} [Field K] {r : ℕ} (s : Fin r → Fin r → K)
    (i : Fin r) (skinny : Skinny r s i) (start : ℕ) (pre sep b post : List (Fin r))
    (word : cyclicWord i start = pre ++ [i] ++ sep ++ b ++ post)
    (nonempty : sep ≠ []) (proper : 0 < pre.length + post.length) :
    pairSum r s i b = 0 := by
  unfold pairSum
  refine List.sum_eq_zero ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (apart_right i start pre sep b post word nonempty proper y hy).elim (skinny.2 y)

theorem skinny_row_left {K : Type*} [Field K] {r : ℕ} (s : Fin r → Fin r → K)
    (i : Fin r) (skinny : Skinny r s i) (start : ℕ) (pre b sep post : List (Fin r))
    (word : cyclicWord i start = pre ++ b ++ sep ++ [i] ++ post)
    (nonempty : sep ≠ []) (proper : 0 < pre.length + post.length) :
    pairSum r s i b = 0 := by
  unfold pairSum
  refine List.sum_eq_zero ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (apart_left i start pre b sep post word nonempty proper y hy).elim (skinny.2 y)

/-- In a cyclic subword with both immediate neighbours of the marked leg, the row sum is its
total row sum. On the skinny locus this vanishes with the charge. -/
theorem skinny_row_internal {K : Type*} [Field K] {r : ℕ} (s : Fin r → Fin r → K)
    (i : Fin r) (skinny : Skinny r s i) (start : ℕ) (pre L R post : List (Fin r))
    (word : cyclicWord i start = pre ++ (L ++ [i] ++ R) ++ post)
    (hL : L ≠ []) (hR : R ≠ []) :
    pairSum r s i (L ++ [i] ++ R) = 0 := by
  have hl : pairSum r s i pre = 0 :=
    skinny_row_left s i skinny start [] pre L (R ++ post)
      (by simpa [List.append_assoc] using word) (by exact hL)
      (by have := List.length_pos_iff.mpr hR; simp; omega)
  have hr : pairSum r s i post = 0 :=
    skinny_row_right s i skinny start (pre ++ L) R post []
      (by simpa [List.append_assoc] using word) hR
      (by have := List.length_pos_iff.mpr hL; simp; omega)
  have ht : pairSum r s i (cyclicWord i start) = 0 := by
    have hp : (cyclicWord i start).Perm (List.finRange r) :=
      (List.rotate_perm _ _).trans (List.rotate_perm _ _)
    unfold pairSum
    rw [(hp.map (s i)).sum_eq, sum_finRange_map]
    exact neg_eq_zero.mp skinny.1
  rw [word] at ht
  unfold pairSum at hl hr ht ⊢
  -- Expand only the two outer append operations, keeping the full row of the subword.
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, hl, hr,
    zero_add, add_zero] at ht
  exact ht

/-- A one-letter block containing the mark is positive in the global alternating assignment. -/
theorem marked_singleton_even {r : ℕ} (i : Fin r) (start : ℕ)
    (pre post : List (Fin r))
    (word : cyclicWord i start = pre ++ [i] ++ post) (ev : r % 2 = 0) :
    (start + pre.length) % 2 = 0 := by
  obtain ⟨k, hk, hi⟩ := segment_coord i start pre [i] post word i (by simp)
  have hk0 : k = 0 := by simp at hk; omega
  subst k
  have h : pre.length + start + i.val ≡ 0 + i.val [MOD r] := by
    change (pre.length + start + i.val) % r = (0 + i.val) % r
    simpa only [Nat.add_zero, Nat.zero_add, Nat.mod_eq_of_lt i.isLt] using hi.symm
  have h0 : (pre.length + start) % r = 0 := by
    have hn := h.add_right_cancel' i.val
    change (pre.length + start) % r = 0 % r at hn
    simpa only [Nat.zero_mod] using hn
  have hmod := Nat.mod_mod_of_dvd (pre.length + start) (Nat.dvd_of_mod_eq_zero ev)
  rw [h0, Nat.zero_mod] at hmod
  simpa only [Nat.add_comm] using hmod.symm

/-- Row sum as the actual bilinear momentum contraction at the quartic vertex. -/
theorem skinny_pairing_row {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (s : Fin r → Fin r → K) (i : Fin r) (b : List (Fin r)) :
    2 * form r s (leg K r i) (CayleyTrees.total (vec K r b)) = pairSum r s i b := by
  induction b with
  | nil => simp [pairSum, vec, CayleyTrees.total]
  | cons x xs ih =>
    simp only [pairSum, vec, List.map_cons, CayleyTrees.total, List.sum_cons, map_add, form_leg] at *
    linear_combination ih

end
end PionProjection.HiddenZeros
