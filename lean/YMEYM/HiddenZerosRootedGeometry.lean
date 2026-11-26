import YMEYM.HiddenZerosBase
import Mathlib.Data.Nat.ModEq

/-! Middle-block geometry and the two consequences of the rooted identity. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM

universe u

noncomputable section

private theorem getElem_cyc (r : ℕ) (i : Fin r) (k : ℕ)
    (hk : k < (cyc r i.val).length) :
    ((cyc r i.val)[k]).val = (k + i.val) % r := by
  simp [cyc, List.getElem_rotate]

private theorem cyc_head_tail (r : ℕ) (i : Fin r) :
    cyc r i.val = i :: (cyc r i.val).tail := by
  have hi := i.isLt
  generalize h : cyc r i.val = w
  cases w with
  | nil =>
    have := congrArg List.length h
    simp [cyc] at this
    omega
  | cons a tail =>
    have hk : 0 < (cyc r i.val).length := by simp [cyc]; omega
    have hval := getElem_cyc r i 0 hk
    simp only [h, List.getElem_cons_zero, Nat.zero_add, Nat.mod_eq_of_lt i.isLt] at hval
    simpa using Fin.ext hval

private theorem no_neighbour_of_mid_position {r : ℕ} (i j : Fin r) (k : ℕ)
    (hk : 1 < k) (hr : k + 1 < r) (hj : j.val = (k + i.val) % r) :
    j ≠ i ∧ ¬ cycAdj r i j := by
  have hzero : (0 + i.val) % r = i.val := by simp [Nat.mod_eq_of_lt i.isLt]
  constructor
  · intro eq
    subst j
    have same : k + i.val ≡ 0 + i.val [MOD r] := hj.symm.trans hzero.symm
    have cancel : k ≡ 0 [MOD r] := same.add_right_cancel' i.val
    change k % r = 0 % r at cancel
    rw [Nat.mod_eq_of_lt (by omega : k < r), Nat.zero_mod] at cancel
    omega
  · intro hnear
    rcases hnear with hafter | hbefore
    · have same : k + i.val ≡ 1 + i.val [MOD r] := by
        change (k + i.val) % r = (1 + i.val) % r
        rw [← hj, Nat.add_comm 1, hafter]
      have cancel : k ≡ 1 [MOD r] := same.add_right_cancel' i.val
      change k % r = 1 % r at cancel
      rw [Nat.mod_eq_of_lt (by omega : k < r), Nat.mod_eq_of_lt (by omega : 1 < r)] at cancel
      omega
    · have same : (k + 1) + i.val ≡ 0 + i.val [MOD r] := by
        change ((k + 1) + i.val) % r = (0 + i.val) % r
        rw [show (k + 1) + i.val = (k + i.val) + 1 by omega, ← Nat.mod_add_mod, ← hj,
          hbefore, hzero]
      have cancel : k + 1 ≡ 0 [MOD r] := same.add_right_cancel' i.val
      change (k + 1) % r = 0 % r at cancel
      rw [Nat.mod_eq_of_lt hr, Nat.zero_mod] at cancel
      omega

private theorem mem_threeBlocks_iff {r : ℕ} {w : List (Fin r)} {p : List (List (Fin r))} :
    p ∈ threeBlocks r w ↔
      ∃ L M R, p = [L, M, R] ∧ L ++ M ++ R = w ∧
        L.length % 2 = 1 ∧ M.length % 2 = 1 ∧ R.length % 2 = 1 := by
  simp only [threeBlocks, List.mem_filter, decide_eq_true_eq, CayleyTrees.mem_oddSplits_iff]
  constructor
  · rintro ⟨⟨flat, _, _, _, odd⟩, len⟩
    have parts : ∃ L M R, p = [L, M, R] := by
      cases p with
      | nil => simp at len
      | cons L rem =>
        cases rem with
        | nil => simp at len
        | cons M rem =>
          cases rem with
          | nil => simp at len
          | cons R tail =>
            change tail.length + 1 + 1 + 1 = 3 at len
            have ht : tail.length = 0 := by omega
            simp only [List.length_eq_zero_iff] at ht
            exact ⟨L, M, R, by rw [ht]⟩
    obtain ⟨L, M, R, rfl⟩ := parts
    refine ⟨L, M, R, rfl, ?_, odd L (by simp), odd M (by simp), odd R (by simp)⟩
    simpa [List.append_assoc] using flat
  · rintro ⟨L, M, R, rfl, rfl, hL, hM, hR⟩
    refine ⟨⟨by simp [List.append_assoc], ?_, by simp, by simp, ?_⟩, by simp⟩
    · intro b hb hnil
      simp at hb
      rcases hb with rfl | rfl | rfl <;> simp_all
    · intro b hb
      simp at hb
      rcases hb with rfl | rfl | rfl <;> assumption

/-- The opposite block is duplicate-free and avoids the marked leg and its two neighbours. -/
theorem rooted_middle_shape {r : ℕ} (i : Fin r) (p : List (List (Fin r)))
    (hp : p ∈ threeBlocks r (cyc r i.val).tail) :
    (p.getD 1 []).Nodup ∧ ∀ j ∈ p.getD 1 [], j ≠ i ∧ ¬ cycAdj r i j := by
  obtain ⟨L, M, R, rfl, flat, hL, _, hR⟩ := mem_threeBlocks_iff.mp hp
  have eq : cyc r i.val = (i :: L) ++ M ++ R := by
    rw [cyc_head_tail r i, ← flat]
    rfl
  have hn : (cyc r i.val).Nodup := (List.rotate_perm _ _).nodup_iff.mpr (List.nodup_finRange r)
  have hnM : M.Nodup := by
    rw [eq] at hn
    exact (List.nodup_append.mp (List.nodup_append.mp hn).1).2.1
  constructor
  · exact hnM
  · intro j hj
    change j ∈ M at hj
    obtain ⟨a, ha, hlabel⟩ := List.mem_iff_getElem.mp hj
    have len : (i :: L ++ M ++ R).length = r := by
      change (((i :: L) ++ M) ++ R).length = r
      rw [← eq]
      simp [cyc]
    let k := 1 + L.length + a
    have hk : k + 1 < r := by
      simp only [List.length_cons, List.length_append] at len
      dsimp [k]
      omega
    have getj : ((cyc r i.val)[k]'(by simp [cyc]; omega)) = j := by
      simp only [eq]
      rw [List.getElem_append_left (by simp [k]; omega),
        List.getElem_append_right (by simp [k]; omega)]
      have index : k - (i :: L).length = a := by simp [k]; omega
      simpa only [index] using hlabel
    have loc := getElem_cyc r i k (by simp [cyc]; omega)
    rw [getj] at loc
    exact no_neighbour_of_mid_position i j k (by dsimp [k]; omega) hk loc

private theorem single_support_sum {K : Type*} [Field K] {r : ℕ} (f : Fin r → K)
    (jstar : Fin r) (b : List (Fin r)) (hn : b.Nodup)
    (hz : ∀ j ∈ b, j ≠ jstar → f j = 0) :
    (b.map f).sum = if jstar ∈ b then f jstar else 0 := by
  induction b with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.sum_cons, ih htail (fun j hj => hz j (by simp [hj]))]
    by_cases same : a = jstar
    · subst a
      simp [ha]
    · simp [Ne.symm same, hz a (by simp) same]

private theorem sum_filter_mul {K α : Type*} [Field K] (ps : List α) (P : α → Prop)
    [DecidablePred P] (A : K) (g : α → K) :
    (ps.map fun p => (if P p then A else 0) * g p).sum =
      A * ((ps.filter fun p => decide (P p)).map g).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : P p <;> simp [h, mul_add]

/-- The exact skinny release follows once the general rooted identity is established. -/
theorem skinnyRelease_of_rooted (rooted : RootedContract.{u}) : SkinnyReleaseContract.{u} := by
  intro K _ _ im r s i jstar hi hr heven table reg charge_zero _ _ release
  have both := rooted K im r s i hi (by omega) heven table reg
  have direct_zero : directSum r s im i false = 0 := by rw [both.1, charge_zero, zero_mul]
  rw [both.2, direct_zero, charge_zero, zero_mul, sub_zero, zero_sub, neg_mul]
  rw [← sum_filter_mul _ (fun p => jstar ∈ p.getD 1 []) (s i jstar) (T3 r s im)]
  congr 2
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨nodup, away⟩ := rooted_middle_shape i p hp
  unfold pairSum
  rw [single_support_sum (s i) jstar _ nodup (fun j hj hstar =>
    release j (away j hj).1 (away j hj).2 hstar)]

/-- The rooted expression vanishes on the skinny locus over a field containing a square root of −1. -/
theorem skinnyZero_over_im_of_rooted (rooted : RootedContract.{u})
    (K : Type u) [Field K] [CharZero K] (im : K) (hi : im ^ 2 = -1)
    (r : ℕ) (s : Fin r → Fin r → K) (i : Fin r)
    (hr : 4 ≤ r) (heven : r % 2 = 0) (table : IsTable r s) (reg : Regular r s)
    (skinny : Skinny r s i) : F r s = 0 := by
  have both := rooted K im r s i hi hr heven table reg
  have direct_zero : directSum r s im i false = 0 := by rw [both.1, skinny.1, zero_mul]
  rw [both.2, direct_zero, skinny.1, zero_mul, sub_zero]
  have vanish : ∀ p ∈ threeBlocks r (cyc r i.val).tail, pairSum r s i (p.getD 1 []) = 0 := by
    intro p hp
    have away := (rooted_middle_shape i p hp).2
    change (((p.getD 1 []).map (s i)).sum) = 0
    exact List.sum_eq_zero fun value hv => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      exact skinny.2 j (away j hj).1 (away j hj).2
  simp only [zero_sub, neg_eq_zero]
  exact List.sum_eq_zero fun value hv => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    rw [vanish p hp, zero_mul]

end
end PionProjection.HiddenZeros
