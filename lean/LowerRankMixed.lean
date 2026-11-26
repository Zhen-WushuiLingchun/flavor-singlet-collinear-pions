import AlgebraAppendicesFrozen
import YMEYM.PionProjectionChannels
import YMEYM.HardRowIdentities232
import YMEYM.ActualCutMatrixInverse180
import YMEYM.PositionalDenominatorDictionary220
import YMEYM.CanonicalRowSupport132
import Mathlib.Tactic

set_option autoImplicit false

namespace PionProjection.KLTResidue

open YMEYM DiskPeriodBG DiskKernelRows
open scoped BigOperators

noncomputable section

private theorem q_eq_single {m a : ℕ} (ha : 1 ≤ a ∧ a ≤ m - 1) (hm : 3 ≤ m) :
    q m a = Pi.single (⟨a-1, by omega⟩ : Axis m) 1 := by
  have han : a ≠ m := by omega
  funext i
  simp only [q, ite_eq_right han, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> (first | rfl | omega)

private theorem shellTable_pairing {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 1 ≤ a ∧ a ≤ m - 1) (hb : 1 ≤ b ∧ b ≤ m - 1) :
    shellTable m a b = 2 * Matrix.toBilin' (gram m) (q m a) (q m b) := by
  rw [q_eq_single ha hm, q_eq_single hb hm, Matrix.toBilin'_single, shellTable, dite_eq_left ⟨ha,hb⟩]
  let Z := algebraMap (Base m) (Func m) (smallS m ⟨a-1, by omega⟩ ⟨b-1, by omega⟩)
  change Z = 2 * (Z / 2)
  ring

private theorem shellTable_channel {m : ℕ} (hm : 4 ≤ m) (W : List ℕ)
    (hnd : W.Nodup) (hlabels : ∀ i ∈ W, 1 ≤ i ∧ i ≤ m - 1)
    (hsmall : 2 ≤ W.length) (hproper : W.length + 2 ≤ m) : sA (shellTable m) W ≠ 0 := by
  let B := Matrix.toBilin' (gram m)
  have hs : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr
    (mappedGram_symm (algebraMap (Base m) (Func m)))
  have hz (i : ℕ) (hi : i ∈ W) : B (q m i) (q m i) = 0 := by
    rw [q_eq_single (hlabels i hi) (by omega)]
    unfold B
    rw [Matrix.toBilin'_single, gram, smallS_diag, map_zero, zero_div]
  have hr : CayleyTrees.prop B (W.map (q m)) ≠ 0 := genericChannelsContract m W hm hnd
    (fun i hi => ⟨(hlabels i hi).1, by have := (hlabels i hi).2; omega⟩) hsmall hproper
  rwa [HardRowIdentities232.prop_eq_sA B hs.eq (q m) (shellTable m) W hz
    (fun a ha b hb => shellTable_pairing (by omega) (hlabels a ha) (hlabels b hb))] at hr

private theorem prefix_regular {m : ℕ} (hm : 3 ≤ m) (β : List ℕ) (hβ : β ∈ columns m) :
    DiskLeadingInsertion.Regular (shellTable m) (1 :: β) := by
  have hp : β.Perm (hardLabels m) := List.mem_permutations'.mp hβ
  have hnd : (1 :: β).Nodup := (hp.cons 1).nodup_iff.mpr
    (PositionalDenominatorDictionary220.nodup_one_hardLabels m)
  have hlen : (1 :: β).length = m - 2 := by
    rw [List.length_cons, hp.length_eq]
    simp only [hardLabels, List.length_range']
    omega
  intro W hW hsmall
  have hproper := hW.length_le
  rw [hlen] at hproper
  apply shellTable_channel (by omega) W (hW.nodup hnd) _ hsmall (by omega)
  intro a ha
  rcases List.mem_cons.mp (hW.subset ha) with rfl | ha
  · omega
  have h := List.mem_range'_1.mp (hp.mem_iff.mp ha)
  omega

private theorem finite_list_sum {α R : Type*} [AddCommMonoid R] (L : List α) (f : α → R) :
    (∑ k : Fin L.length, f (L.get k)) = (L.map f).sum := by
  rw [← Fin.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_map, List.get_eq_getElem]

theorem lower_rank_mixed_of_regular {K : Type*} [Field K] (m : ℕ) (hm : 3 ≤ m)
    (table : ℕ → ℕ → K)
    (hregular : ∀ β ∈ columns m, DiskLeadingInsertion.Regular table (1 :: β)) :
    let cols := columns m
    (Matrix.of fun (p q : Fin cols.length) => DiskPeriodBG.Z0 m table (cols.get p) (cols.get q)).det ≠ 0 := by
  let cols := columns m
  let M : Matrix (Fin cols.length) (Fin cols.length) K :=
    Matrix.of fun p q => DiskPeriodBG.Z0 m table (cols.get p) (cols.get q)
  let S : Matrix (Fin cols.length) (Fin cols.length) K :=
    Matrix.of fun p q => -Srec table (cols.get p) (cols.get q)
  have hE : (hardLabels m).Nodup := List.nodup_range'
  have h1 : 1 ∉ hardLabels m := by simp [hardLabels]
  have hb : m - 1 ∉ 1 :: hardLabels m := by
    have hne : m - 1 ≠ 1 := by omega
    have hnq : m - 1 ∉ hardLabels m := by
      simp only [hardLabels, List.mem_range'_1]
      omega
    simp [hne, hnq]
  have hId : M * S = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    let f (w : List ℕ) : K := Z0 m table (cols.get p) w * -Srec table w (cols.get q)
    change (∑ k, f (cols.get k)) = if p = q then 1 else 0
    rw [finite_list_sum cols f]
    have hp : cols.get p ∈ (hardLabels m).permutations' := List.get_mem cols p
    have hq : cols.get q ∈ (hardLabels m).permutations' := List.get_mem cols q
    have h := ActualCutMatrixInverse180.actual_numer_mul_neg_kernel table (hardLabels m)
      (m-1) hE h1 hb hregular (cols.get p) (cols.get q) hp hq
    change (cols.map f).sum = (if cols.get p = cols.get q then 1 else 0) at h
    rw [h]
    have kinj : Function.Injective (fun i : Fin cols.length => cols.get i) := by
      intro i j hij
      exact (CanonicalRowSupport132.columns_nodup m).get_inj_iff.mp hij
    by_cases hEq : p = q
    · subst q
      simp
    · have hNe : cols.get p ≠ cols.get q := fun e => hEq (kinj e)
      exact (ite_eq_right hNe).trans (ite_eq_right hEq).symm
  have hdet : M.det * S.det = 1 := by rw [← Matrix.det_mul, hId, Matrix.det_one]
  change M.det ≠ 0
  intro h
  rw [h, zero_mul] at hdet
  exact zero_ne_one hdet

/-- The mixed-order lower matrix has an actual all-point kernel inverse in the frozen chart. -/
theorem lower_rank_mixed (m : ℕ) (hm : 3 ≤ m) :
    let cols := columns m
    (Matrix.of fun (p q : Fin cols.length) => DiskPeriodBG.Z0 m (shellTable m) (cols.get p) (cols.get q)).det ≠ 0 :=
  lower_rank_mixed_of_regular m hm (shellTable m) (prefix_regular hm)

end
end PionProjection.KLTResidue
