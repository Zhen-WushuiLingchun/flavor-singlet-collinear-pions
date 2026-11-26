import YMEYM.DiskLeadingDuality
import YMEYM.DiskKernelUniversal
import LowerRankMixed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

set_option autoImplicit false

namespace PionProjection.KLTResidue

open YMEYM DiskPeriodBG DiskKernelRows
open scoped BigOperators

noncomputable section

private inductive Tree where
  | leaf (a : ℕ)
  | fork (l r : Tree)
  deriving DecidableEq

private abbrev Coeff := Tree →₀ ℝ

private def dot (x y : Coeff) : ℝ := x.sum (fun t a => a * y t)

private theorem dot_comm (x y : Coeff) : dot x y = dot y x := by
  classical
  have hw (a b : Coeff) : dot a b = ∑ t ∈ a.support ∪ b.support, a t * b t := by
    unfold dot Finsupp.sum
    exact Finset.sum_subset Finset.subset_union_left fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]
  rw [hw x y, hw y x, Finset.union_comm]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem dot_zero (x : Coeff) : dot 0 x = 0 := by simp [dot]

private theorem dot_add (x y z : Coeff) : dot (x + y) z = dot x z + dot y z := by
  unfold dot
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

private theorem dot_smul (a : ℝ) (x y : Coeff) : dot (a • x) y = a * dot x y := by
  classical
  by_cases ha : a = 0
  · simp [ha, dot_zero]
  simp [dot, Finsupp.sum, Finsupp.support_smul_eq ha, Finset.mul_sum, mul_assoc]

private theorem dot_sub (x y z : Coeff) : dot (x - y) z = dot x z - dot y z := by
  have h := dot_add (x - y) y z
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem dot_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Coeff) (x : Coeff) :
    dot (∑ i ∈ s, f i) x = ∑ i ∈ s, dot (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, dot_add, ih, Finset.sum_insert hi]

private theorem dot_list_sum {ι : Type*} (s : List ι) (f : ι → Coeff) (x : Coeff) :
    dot (s.map f).sum x = (s.map fun i => dot (f i) x).sum := by
  induction s with
  | nil => simp [dot_zero]
  | cons a t ih => simp [dot_add, ih]

private theorem dot_list_sum_right {ι : Type*} (s : List ι) (f : ι → Coeff) (x : Coeff) :
    dot x (s.map f).sum = (s.map fun i => dot x (f i)).sum := by
  rw [dot_comm, dot_list_sum]
  apply congrArg List.sum
  exact List.map_congr_left fun _ _ => dot_comm _ _

private theorem dot_sub_right (x y z : Coeff) : dot x (y - z) = dot x y - dot x z := by
  rw [dot_comm x, dot_sub, dot_comm y, dot_comm z]

private theorem dot_smul_right (a : ℝ) (x y : Coeff) : dot x (a • y) = a * dot x y := by
  rw [dot_comm x, dot_smul, dot_comm y]

private theorem dot_single (a : Tree) (x : ℝ) (y : Coeff) : dot (Finsupp.single a x) y = x * y a := by
  exact Finsupp.sum_single_index (zero_mul _)

private def tensor (x y : Coeff) : Coeff :=
  x.sum fun a c => y.sum fun b d => Finsupp.single (.fork a b) (c*d)

private theorem tensor_fork (x y : Coeff) (a b : Tree) : tensor x y (.fork a b) = x a * y b := by
  classical
  simp only [tensor, Finsupp.sum_apply, Finsupp.single_apply, Tree.fork.injEq]
  have h (i : Tree) (c : ℝ) :
      (y.sum fun j d => if i = a ∧ j = b then c * d else 0) = if i = a then c * y b else 0 := by
    by_cases hi : i = a
    · simp only [hi, true_and, ite_true]
      rw [Finsupp.sum, Finset.sum_ite_eq']
      by_cases hb : b ∈ y.support
      · simp [hb]
      · simp [hb, Finsupp.notMem_support_iff.mp hb]
    · simp [hi]
  simp_rw [h]
  rw [Finsupp.sum, Finset.sum_ite_eq']
  by_cases ha : a ∈ x.support
  · simp [ha]
  · simp [ha, Finsupp.notMem_support_iff.mp ha]

private theorem tensor_leaf (x y : Coeff) (a : ℕ) : tensor x y (.leaf a) = 0 := by
  simp [tensor]

private theorem dot_tensor (x y z w : Coeff) : dot (tensor x y) (tensor z w) = dot x z * dot y w := by
  classical
  conv_lhs => rw [tensor]
  simp only [Finsupp.sum, dot_finset_sum, dot_single, tensor_fork]
  change (∑ a ∈ x.support, ∑ b ∈ y.support, x a * y b * (z a * w b)) = _
  unfold dot Finsupp.sum
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private def join (φ : List ℕ → Coeff) (A : List ℕ) : Coeff :=
  ((decomp2 A).map fun p => tensor (φ p.1) (φ p.2) - tensor (φ p.2) (φ p.1)).sum

private theorem join_leaf (φ : List ℕ → Coeff) (A : List ℕ) (a : ℕ) : join φ A (.leaf a) = 0 := by
  unfold join
  induction decomp2 A with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.sub_apply,
      tensor_leaf, sub_self, zero_add]
    exact ih

private theorem join_dot (φ : List ℕ → Coeff) (P : List ℕ → List ℕ → ℝ × ℝ)
    (hφ : ∀ A B, dot (φ A) (φ B) = (P A B).1) (A B : List ℕ) :
    dot (join φ A) (join φ B) = 2 * (quadPart P A B).1 := by
  simp only [join]
  rw [dot_list_sum]
  simp only [dot_list_sum_right, dot_sub, dot_sub_right, dot_tensor,
    hφ, quadPart, DiskPeriodHomogeneity.fst_list_sum, List.map_map, Function.comp_def]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  ring

private def ones : ℕ → ℕ → ℝ := fun _ _ => 1

private def coeff : ℕ → List ℕ → Coeff
  | 0, _ => 0
  | f + 1, A => if A.length = 1 then Finsupp.single (.leaf (A.headD 0)) 1
      else Real.sqrt (1 / (2 * sA ones A)) • join (coeff f) A

private theorem ones_region (A : List ℕ) : sA ones A = (DiskKernelUniversal.positionPairs A : ℝ) := by
  induction A with
  | nil => simp [sA, DiskKernelUniversal.positionPairs]
  | cons a A ih =>
    have h (b : ℕ) : sp ones a b = 1 := by simp [sp, ones, ite_self]
    simp [sA, h, ih, DiskKernelUniversal.positionPairs]

private theorem ones_region_pos (A : List ℕ) (h : 2 ≤ A.length) : 0 < sA ones A := by
  rw [ones_region]
  exact_mod_cast DiskKernelUniversal.positionPairs_positive A h

theorem positive_unit_table_channel (A : List ℕ) (h : 2 ≤ A.length) :
    sA (fun _ _ => (1:ℝ)) A ≠ 0 := ne_of_gt (ones_region_pos A h)

private theorem quad_fst_not_perm (s : ℕ → ℕ → ℝ) (f : ℕ) (A B : List ℕ) (h : ¬ B.Perm A) :
    (quadPart (phiFuel s f) A B).1 = 0 := by
  have hz {U V : List ℕ} (hn : ¬ V.Perm U) : (phiFuel s f U V).1 = 0 := by
    cases f <;> simp [phiFuel, hn]
  simp only [quadPart, DiskPeriodHomogeneity.fst_list_sum, List.map_map, Function.comp_def]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
  obtain ⟨_, _, ha⟩ := decomp2_spec A p hp
  obtain ⟨_, _, hb⟩ := decomp2_spec B q hq
  have h₁ : (phiFuel s f p.1 q.1).1 * (phiFuel s f p.2 q.2).1 = 0 := by
    by_cases hL : q.1.Perm p.1
    · have hR : ¬ q.2.Perm p.2 := by
        intro hR
        apply h
        simpa only [ha, hb] using hL.append hR
      rw [hz hR, mul_zero]
    · rw [hz hL, zero_mul]
  have h₂ : (phiFuel s f p.1 q.2).1 * (phiFuel s f p.2 q.1).1 = 0 := by
    by_cases hL : q.2.Perm p.1
    · have hR : ¬ q.1.Perm p.2 := by
        intro hR
        apply h
        have hup : (q.1 ++ q.2).Perm (p.1 ++ p.2) := List.perm_append_comm.trans (hL.append hR)
        simpa only [ha, hb] using hup
      rw [hz hR, mul_zero]
    · rw [hz hL, zero_mul]
  change _ - _ = 0
  rw [h₁, h₂, sub_zero]

private theorem coeff_phiFuel (f : ℕ) (A B : List ℕ) :
    dot (coeff f A) (coeff f B) = (phiFuel ones f A B).1 := by
  induction f generalizing A B with
  | zero => simp [coeff, phiFuel, dot_zero]
  | succ f ih =>
    by_cases ha : A.length = 1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp ha
      by_cases hb : B.length = 1
      · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hb
        by_cases h : a = b <;>
          simp [coeff, phiFuel, dot_single, h, eq_comm]
      · have hgate : (1 : ℕ) ≠ B.length := Ne.symm hb
        simp [coeff, phiFuel, hb, hgate, dot_single, Finsupp.smul_apply, join_leaf]
    by_cases hb : B.length = 1
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hb
      rw [dot_comm]
      simp [coeff, phiFuel, ha, dot_single, Finsupp.smul_apply, join_leaf]
    rw [coeff, coeff, ite_eq_right ha, ite_eq_right hb, dot_smul, dot_smul_right,
      join_dot (coeff f) (phiFuel ones f) ih]
    by_cases hp : B.Perm A
    · have hg : A.length = B.length ∧ B.Perm A := ⟨hp.length_eq.symm,hp⟩
      rw [phiFuel, ite_eq_left hg, ite_eq_right ha]
      by_cases hempty : A = []
      · subst A
        simp [quadPart, numerAux, decomp2]
      have hlen : 2 ≤ A.length := by have := List.length_pos_of_ne_nil hempty; omega
      have hpos := ones_region_pos A hlen
      rw [DiskLeadingDuality.sA_perm ones hp]
      have hsqrt := Real.sq_sqrt (by positivity : 0 ≤ 1 / (2 * sA ones A))
      have hscale : Real.sqrt (1 / (2 * sA ones A)) *
          (Real.sqrt (1 / (2 * sA ones A)) * (2 * (quadPart (phiFuel ones f) A B).1)) =
          (quadPart (phiFuel ones f) A B).1 / sA ones A := by
        rw [← mul_assoc, ← pow_two, hsqrt]
        field_simp
      exact hscale
    · rw [quad_fst_not_perm ones f A B hp]
      simp [phiFuel, hp]

private theorem dot_self_eq_zero {x : Coeff} (h : dot x x = 0) : x = 0 := by
  classical
  have hz : (∑ t ∈ x.support, x t * x t) = 0 := h
  rw [Finset.sum_eq_zero_iff_of_nonneg] at hz
  · ext t
    by_cases ht : t ∈ x.support
    · exact (mul_self_eq_zero.mp (hz t ht))
    · exact Finsupp.notMem_support_iff.mp ht
  · intro t _
    exact mul_self_nonneg _

private def grammarVector (f : ℕ) (A : List ℕ) : Coeff := join (coeff f) A

private theorem twice_numer_ones (A B : List ℕ) (f : ℕ) (h : A.length ≤ f + 1) :
    dot (grammarVector f A) (grammarVector f B) = 2 * (numer ones A B).1 := by
  rw [grammarVector, grammarVector, join_dot (coeff f) (phiFuel ones f) (coeff_phiFuel f), numer, numerAux]
  have hc : quadPart (phiFuel ones f) A B = quadPart (phi ones) A B := by
    apply quadPart_congr
    intro U V huv
    exact (phi_eq_phiFuel ones f U V (by omega)).symm
  rw [hc]

private theorem matrix_dot_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → Coeff)
    (h : (Matrix.of fun i j => dot (u i) (v j) / 2).det ≠ 0) :
    (Matrix.of fun i j => dot (u i) (u j) / 2).det ≠ 0 := by
  classical
  let A := Matrix.of fun i j => dot (u i) (u j) / 2
  let B := Matrix.of fun i j => dot (u i) (v j) / 2
  intro h0
  have hdet : A.det = 0 := h0
  obtain ⟨x, hx, hAx⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let y := ∑ i, x i • u i
  have hlin (w : Coeff) : dot y w = ∑ i, x i * dot (u i) w := by
    simp only [y, dot_finset_sum, dot_smul]
  have hAeval (i : ι) : dot y (u i) = 0 := by
    have hzero := congrFun hAx i
    change (∑ k, x k * (dot (u k) (u i) / 2)) = 0 at hzero
    have hs : dot y (u i) / 2 = 0 := by
      rw [hlin, Finset.sum_div]
      simpa only [mul_div_assoc] using hzero
    exact (div_eq_zero_iff.mp hs).resolve_right (by norm_num)
  have hy : y = 0 := by
    apply dot_self_eq_zero
    rw [hlin]
    exact Finset.sum_eq_zero fun i _ => by rw [dot_comm, hAeval, mul_zero]
  have hBx : Matrix.vecMul x B = 0 := by
    funext i
    change (∑ k, x k * (dot (u k) (v i) / 2)) = 0
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← hlin, hy, dot_zero, zero_div]
  exact h (Matrix.exists_vecMul_eq_zero_iff.mp ⟨x, hx, hBx⟩)

/-- The genuine same-order BG determinant at the positive constant table. -/
theorem lower_rank_same_at_one (m : ℕ) (hm : 3 ≤ m) :
    let cols := columns m
    (Matrix.of fun (p q : Fin cols.length) =>
      (numer (fun _ _ => (1:ℝ)) (1 :: cols.get p ++ [m-1]) (1 :: cols.get q ++ [m-1])).1).det ≠ 0 := by
  let cols := columns m
  let Row (p : Fin cols.length) := 1 :: cols.get p ++ [m-1]
  let Col (p : Fin cols.length) := (m-1) :: 1 :: cols.get p
  let u p := grammarVector m (Row p)
  let v p := grammarVector m (Col p)
  have hlen (p : Fin cols.length) : (Row p).length ≤ m + 1 := by
    have hmem : cols.get p ∈ columns m := List.get_mem cols p
    have hp : (cols.get p).length = (hardLabels m).length :=
      (List.mem_permutations'.mp hmem).length_eq
    simp only [Row, List.length_cons, List.length_append, List.length_nil, hp, hardLabels, List.length_range']
    omega
  have hdot (p : Fin cols.length) (T : List ℕ) :
      dot (u p) (grammarVector m T) / 2 = (numer ones (Row p) T).1 := by
    change dot (grammarVector m (Row p)) (grammarVector m T) / 2 = (numer ones (Row p) T).1
    rw [twice_numer_ones (Row p) T m (hlen p)]
    ring
  have hmixed : (Matrix.of fun p q => dot (u p) (v q) / 2).det ≠ 0 := by
    have heq : (Matrix.of fun p q => dot (u p) (v q) / 2) =
        (Matrix.of fun p q => Z0 m ones (cols.get p) (cols.get q)) := by
      ext p q
      exact hdot p (Col q)
    rw [heq]
    apply lower_rank_mixed_of_regular m hm ones
    intro β _ W _ hW
    exact ne_of_gt (ones_region_pos W hW)
  have hsame := matrix_dot_factor u v hmixed
  have hs : (Matrix.of fun p q => dot (u p) (u q) / 2) =
      (Matrix.of fun p q => (numer ones (Row p) (Row q)).1) := by
    ext p q
    exact hdot p (Row q)
  rwa [hs] at hsame

end
end PionProjection.KLTResidue
