import YMEYM.HiddenZerosBase
import Mathlib.Data.Nat.ModEq

/-! A marked singleton on the source vertex is differentiated in all allowed valences. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM YMEYM.QTDSQuarticTreeSum237

noncomputable section

private theorem wVertex_marked {K : Type*} [Field K] (a b : List K) (left right : List Bool)
    (h : a.length = left.length) (t : K) :
    wVertex (a ++ t :: b) (left ++ true :: right) =
      t * wVertex (a ++ 1 :: b) (left ++ true :: right) := by
  unfold wVertex
  simp only [List.length_append, List.length_cons]
  split_ifs <;> simp [selProd, unselSum, List.zipWith_append h] <;> ring

private theorem split_at_mark {α : Type*} (a : α) (l : List α) (i : ℕ)
    (hi : i < l.length) (eq : l[i] = a) :
    l = l.take i ++ a :: l.drop (i + 1) := by
  calc
    l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
    _ = _ := by rw [List.drop_eq_getElem_cons hi, eq]

private theorem marked_slot {r j : ℕ} (i : Fin r) (pre post : List (List (Fin r)))
    (flat : (pre ++ [i] :: post).flatten = (cyc r i.val).rotate j)
    (ev : r % 2 = 0)
    (odd : ∀ b ∈ pre ++ [i] :: post, b.length % 2 = 1) :
    (altPattern (decide (j % 2 = 0)) (pre ++ [i] :: post).length)[pre.length]'
      (by simp [length_altPattern]) =
      true := by
  have split : (cyc r i.val).rotate j = pre.flatten ++ i :: post.flatten := by
    simpa using flat.symm
  have length_split : pre.flatten.length < ((cyc r i.val).rotate j).length := by
    rw [split]
    simp only [List.length_append, List.length_cons]
    omega
  have at_i : (((cyc r i.val).rotate j)[pre.flatten.length]'length_split).val = i.val := by
    simp only [split, List.getElem_append_right (le_refl pre.flatten.length),
      Nat.sub_self, List.getElem_cons_zero]
  simp only [cyc, List.getElem_rotate, List.length_rotate, List.length_finRange,
    List.getElem_finRange] at at_i
  change ((pre.flatten.length + j) % r + i.val) % r = i.val at at_i
  have mod0 : (pre.flatten.length + j) % r = 0 := by
    have same : (pre.flatten.length + j) + i.val ≡ 0 + i.val [MOD r] := by
      change ((pre.flatten.length + j) + i.val) % r = (0 + i.val) % r
      rw [← Nat.mod_add_mod, at_i, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
    exact same.add_right_cancel' i.val
  have even_offset : (pre.flatten.length + j) % 2 = 0 := by
    have two := Nat.mod_mod_of_dvd (pre.flatten.length + j) (Nat.dvd_of_mod_eq_zero ev)
    rw [mod0, Nat.zero_mod] at two
    exact two.symm
  have parity : pre.flatten.length % 2 = pre.length % 2 := by
    have hlen : pre.length ≤ (pre ++ [i] :: post).length := by simp
    have h := off_mod_two (pre ++ [i] :: post) odd hlen
    simpa [SourceCyclicTrees.off] using h
  have even_slot : (j + pre.length) % 2 = 0 := by
    rw [Nat.add_mod j pre.length, ← parity, ← Nat.add_mod, Nat.add_comm]
    exact even_offset
  rw [getElem_altPattern, ← decide_parity j 0 (by decide) pre.length, even_slot]
  rfl

private theorem marked_cut_factor {K : Type*} [Field K] [CharZero K] {r j : ℕ}
    (s : Fin r → Fin r → K) (i : Fin r) (ev : r % 2 = 0)
    (p : List (List (Fin r))) (hp : p ∈ ChiralAction.srcSplits ((cyc r i.val).rotate j))
    (hit : [i] ∈ p) :
    let ts := fun b => ChiralAction.tBlock (form r s) (src K r) (vec K r b)
    let pol := altPattern (decide (j % 2 = 0)) p.length
    wVertex (p.map ts) pol =
      charge r s i * wVertex (p.map fun b => if b = [i] then 1 else ts b) pol := by
  classical
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hit
  obtain ⟨flat, _, _, _, odd⟩ := ChiralAction.mem_srcSplits_iff.mp hp
  let ts := fun b => ChiralAction.tBlock (form r s) (src K r) (vec K r b)
  let pol := altPattern (decide (j % 2 = 0)) (pre ++ [i] :: post).length
  change wVertex ((pre ++ [i] :: post).map ts) pol =
    charge r s i * wVertex ((pre ++ [i] :: post).map (fun b => if b = [i] then 1 else ts b)) pol
  have ndCyc : (cyc r i.val).Nodup :=
    (List.rotate_perm _ _).nodup_iff.mpr (List.nodup_finRange r)
  have nd : (pre.flatten ++ i :: post.flatten).Nodup := by
    have h := (List.rotate_perm (cyc r i.val) j).nodup_iff.mpr ndCyc
    simpa only [← flat, List.flatten_append, List.flatten_cons, List.singleton_append] using h
  have noPre : i ∉ pre.flatten :=
    fun h => List.disjoint_of_nodup_append nd h (by simp)
  have noPost : i ∉ post.flatten := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have others (l : List (List (Fin r))) (no : i ∉ l.flatten) :
      (l.map fun b => if b = [i] then (1 : K) else ts b) = l.map ts := by
    refine List.map_congr_left fun b hb => ?_
    refine ite_eq_right (fun same => no ?_)
    subst b
    exact List.mem_flatten.mpr ⟨[i], hb, by simp⟩
  have slot_lt : pre.length < pol.length := by simp [pol, length_altPattern]
  have slot : pol[pre.length] = true := marked_slot i pre post flat ev odd
  let left := pol.take pre.length
  let right := pol.drop (pre.length + 1)
  have pol_parts : pol = left ++ true :: right := split_at_mark true pol pre.length slot_lt slot
  have left_len : (pre.map ts).length = left.length := by
    simp [left, Nat.min_eq_left slot_lt.le]
  have marked : ts [i] = charge r s i := by simpa [ts, vec] using tBlock_leg_eq_charge s i
  simp only [List.map_append, List.map_cons]
  rw [others pre noPre, others post noPost, marked, pol_parts]
  exact wVertex_marked _ _ _ _ left_len _

/-- First conjunct of H08. The scalar is taken out of exactly one positive source-vertex slot. -/
theorem directSum_factor {K : Type*} [Field K] [CharZero K] (r : ℕ) (s : Fin r → Fin r → K)
    (im : K) (i : Fin r) (ev : r % 2 = 0) :
    directSum r s im i false = charge r s i * directSum r s im i true := by
  classical
  unfold directSum
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have both : p ∈ ChiralAction.srcSplits ((cyc r i.val).rotate j) ∧ [i] ∈ p := by
    simpa only [List.mem_filter, decide_eq_true_eq] using hp
  simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, decide_eq_true_eq]
  rw [marked_cut_factor s i ev p both.1 both.2]
  ring

end
end PionProjection.HiddenZeros
