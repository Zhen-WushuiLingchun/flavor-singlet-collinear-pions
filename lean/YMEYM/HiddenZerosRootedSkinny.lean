import YMEYM.HiddenZerosRootedCuts
import YMEYM.HiddenZerosRootedDirect
import YMEYM.HiddenZerosRootedSkinnyCurrent
import YMEYM.HiddenZerosRootedFieldMap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! H05 on the frozen domain, using the original source-rooted enumeration. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM YMEYM.QTDSQuarticTreeSum237

universe u

noncomputable section

private theorem block_count_le_flatten {α : Type*} (p : List (List α))
    (hne : ∀ b ∈ p, b ≠ []) : p.length ≤ p.flatten.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have ha := List.length_pos_of_ne_nil (hne a (by simp))
    have hp := ih (fun b hb => hne b (by simp [hb]))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

private theorem indirect_marked_cut_zero {K : Type*} [Field K] [CharZero K]
    (r : ℕ) (s : Fin r → Fin r → K) (im : K) (him : im ^ 2 = -1)
    (i : Fin r) (ev : r % 2 = 0) (table : IsTable r s) (ski : Skinny r s i)
    (j : ℕ) (p : List (List (Fin r))) (hp : p ∈ ChiralAction.srcSplits ((cyc r i.val).rotate j))
    (indirect : [i] ∉ p) :
    markedCutWeight r s im j p = 0 := by
  obtain ⟨flat, nonempty, enough, _, odd⟩ := ChiralAction.mem_srcSplits_iff.mp hp
  have hi : i ∈ p.flatten := by
    rw [flat]
    have perm : ((cyc r i.val).rotate j).Perm (List.finRange r) :=
      (List.rotate_perm _ _).trans (List.rotate_perm _ _)
    exact perm.mem_iff.mpr (by simp)
  obtain ⟨b, hb, hib⟩ := List.mem_flatten.mp hi
  have len : b.length ≠ 1 := by
    intro h
    obtain ⟨x, eq⟩ := List.length_eq_one_iff.mp h
    subst b
    simp only [List.mem_singleton] at hib
    subst x
    exact indirect hb
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb
  have split : (cyc r i.val).rotate j = pre.flatten ++ b ++ post.flatten := by
    simpa only [List.flatten_append, List.flatten_cons, List.append_assoc] using flat.symm
  have hpre := block_count_le_flatten pre (fun c hc => nonempty c (by simp [hc]))
  have hpost := block_count_le_flatten post (fun c hc => nonempty c (by simp [hc]))
  have proper : 0 < pre.flatten.length + post.flatten.length := by
    simp only [List.length_append, List.length_cons] at enough
    omega
  have current := marked_quartic_current_zero s im him i ev table ski j pre.flatten b post.flatten
    split proper hib len
  let flags := altPattern (decide (j % 2 = 0)) (pre ++ b :: post).length
  have hl : pre.length < flags.length := by simp [flags, length_altPattern]
  have hpos : flags[pre.length] = decide ((j + pre.flatten.length) % 2 = 0) := by
    have par := off_mod_two (pre ++ b :: post) odd (i := pre.length) (by simp)
    have off : pre.flatten.length % 2 = pre.length % 2 := by
      simpa [SourceCyclicTrees.off] using par
    have eq : (j + pre.flatten.length) % 2 = (j + pre.length) % 2 := by omega
    rw [getElem_altPattern, ← decide_parity j 0 (by decide) pre.length, eq]
  have current' : JQ r s im flags[pre.length] b = 0 := by
    rwa [hpos]
  have product : polProd (JQ r s im true) (JQ r s im false) (pre ++ b :: post) flags = 0 := by
    unfold polProd
    apply List.prod_eq_zero
    apply List.mem_iff_getElem.mpr
    refine ⟨pre.length, ?_, ?_⟩
    · simp [List.length_zipWith, flags, length_altPattern]
    rw [List.getElem_zipWith, List.getElem_append_right (le_refl pre.length)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    cases hflag : flags[pre.length] <;> simpa [hflag] using current'
  unfold markedCutWeight
  rw [product, mul_zero]

/-- With a Fourier square root, every nonzero-valence source cut has a zero
source factor or a zero ordinary current. -/
theorem skinnyZero_over_im {K : Type*} [Field K] [CharZero K]
    (r : ℕ) (s : Fin r → Fin r → K) (im : K) (him : im ^ 2 = -1)
    (i : Fin r) (ev : r % 2 = 0) (table : IsTable r s) (reg : Regular r s)
    (ski : Skinny r s i) : F r s = 0 := by
  rw [F_eq_direct_add_indirect r s im him i table reg, directSum_factor r s im i ev, ski.1,
    zero_mul, zero_add]
  unfold indirectCutSum
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  simp only [List.mem_filter, decide_eq_true_eq] at hp
  exact indirect_marked_cut_zero r s im him i ev table ski j p hp.1 hp.2

/-- The exact frozen H05 over arbitrary characteristic-zero fields. -/
theorem skinnyZero : SkinnyZeroContract.{u} := by
  intro K _ _ r s i _ ev table reg ski
  let L := AlgebraicClosure K
  let φ : K →+* L := algebraMap K L
  let _ : CharZero L := GramTableDeterminacy256.charZero_of_ringHom φ
  let s' (a b : Fin r) : L := φ (s a b)
  obtain ⟨im, him⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (n := 2) (by decide)
  have vanish := skinnyZero_over_im r s' im him i ev
    (table_map φ r s table) (regular_map φ r s reg) (skinny_map φ r s i ski)
  apply φ.injective
  rw [map_zero, ← form_factor_map φ r s]
  exact vanish

end
end PionProjection.HiddenZeros
