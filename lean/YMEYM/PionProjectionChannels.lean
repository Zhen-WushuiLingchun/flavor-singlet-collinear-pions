import YMEYM.PionProjectionKinematics

/-! Every proper generic channel admits a nonzero rational specialization. -/

set_option autoImplicit false

namespace PionProjection
noncomputable section

open YMEYM Matrix CayleyTrees
open scoped BigOperators

/-- The same coordinate vectors over each coefficient ring. -/
def chartLeg (R : Type*) [Ring R] (n label : ℕ) (d : Axis n) : R :=
  if label = n then -1 else if label = d.val + 1 then 1 else 0

theorem chartLeg_last (R : Type*) [Ring R] (n : ℕ) :
    chartLeg R n n = -(∑ d : Axis n, Pi.single d (1 : R)) := by
  ext d
  simp [chartLeg, Finset.sum_apply, Pi.single_apply]

theorem chartLeg_axis (R : Type*) [Ring R] (n : ℕ) (d : Axis n) :
    chartLeg R n (d.val + 1) = Pi.single d (1 : R) := by
  have h : d.val + 1 ≠ n := by have := d.isLt; omega
  ext e
  simp [chartLeg, h, Pi.single_apply, Fin.ext_iff, eq_comm]

private theorem chartLeg_apply_sub (R : Type*) [Ring R] (n r : ℕ) (d : Axis n) :
    chartLeg R n r d = (if r = d.val + 1 then 1 else 0) - (if r = n then 1 else 0) := by
  have h : d.val + 1 ≠ n := by have := d.isLt; omega
  by_cases hr : r = n
  · subst r
    simp [chartLeg, Ne.symm h]
  · simp [chartLeg, hr]

private def axesFor (n : ℕ) (J : Finset ℕ) : Finset (Axis n) :=
  Finset.univ.filter fun d => d.val + 1 ∈ J

private def axisLabel (n : ℕ) : Axis n ↪ ℕ :=
  ⟨fun d => d.val + 1, fun _ _ h => Fin.ext (Nat.add_right_cancel h)⟩

private theorem axesFor_map {n : ℕ} {J : Finset ℕ}
    (hlegal : ∀ r ∈ J, 1 ≤ r ∧ r ≤ n) : (axesFor n J).map (axisLabel n) = J.erase n := by
  ext r
  constructor
  · intro hr
    obtain ⟨d, hd, heq⟩ := Finset.mem_map.mp hr
    change d.val + 1 = r at heq
    have hm : d.val + 1 ∈ J := (Finset.mem_filter.mp hd).2
    have hne : d.val + 1 ≠ n := by have := d.isLt; omega
    exact Finset.mem_erase.mpr ⟨heq ▸ hne, heq ▸ hm⟩
  · intro hr
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hr
    have hl := hlegal r hm
    let d : Axis n := ⟨r - 1, by omega⟩
    have heq : d.val + 1 = r := by dsimp [d]; omega
    exact Finset.mem_map.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hm⟩, heq⟩

theorem sum_axis_labels {V : Type*} [AddCommMonoid V] (n : ℕ) (f : ℕ → V) :
    (∑ d : Axis n, f (d.val + 1)) = ∑ r ∈ Finset.Icc 1 (n - 1), f r := by
  have hfull : axesFor n (Finset.Icc 1 n) = Finset.univ := by
    ext d
    have hd := d.isLt
    simp [axesFor, Finset.mem_Icc, show d.val < n by omega]
  have hmap : (Finset.univ : Finset (Axis n)).map (axisLabel n) = Finset.Icc 1 (n - 1) := by
    rw [← hfull, axesFor_map (fun _ h => Finset.mem_Icc.mp h)]
    ext r
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [← hmap, Finset.sum_map]
  rfl

private theorem chartLeg_sum (R : Type*) [Ring R] (n : ℕ) (J : Finset ℕ) :
    (∑ r ∈ J, chartLeg R n r) = (∑ d ∈ axesFor n J, Pi.single d (1 : R)) -
      if n ∈ J then (∑ d : Axis n, Pi.single d (1 : R)) else 0 := by
  ext d
  simp only [Finset.sum_apply, chartLeg_apply_sub, Finset.sum_sub_distrib, Pi.sub_apply, Pi.single_apply]
  by_cases hn : n ∈ J <;> by_cases hd : d.val + 1 ∈ J <;>
    simp [axesFor, hn, hd, eq_comm, Finset.sum_apply]

theorem chartLeg_sum_word_zero (R : Type*) [Ring R] {n : ℕ} (W : List ℕ) (hW : W.Nodup)
    (hall : ∀ d : Axis n, d.val + 1 ∈ W) (hfinal : n ∈ W) :
    (W.map (chartLeg R n)).sum = 0 := by
  rw [← List.sum_toFinset _ hW, chartLeg_sum]
  have hu : axesFor n W.toFinset = Finset.univ := by ext d; simp [axesFor, hall d]
  simp [hu, hfinal]

theorem bilin_sum_axis {R : Type*} [CommRing R] {n : ℕ}
    (G : Matrix (Axis n) (Axis n) R) (A B : Finset (Axis n)) :
    Matrix.toBilin' G (∑ r ∈ A, Pi.single r 1) (∑ s ∈ B, Pi.single s 1) =
      ∑ r ∈ A, ∑ s ∈ B, G r s := by
  simp only [map_sum, LinearMap.sum_apply, Matrix.toBilin'_single]
  exact Finset.sum_comm

theorem chartLeg_null {K : Type*} [Field K] {n : ℕ}
    (f : Base n →+* K) (hn : 4 ≤ n) (a : ℕ) (h₁ : 1 ≤ a) (h₂ : a ≤ n) :
    Matrix.toBilin' (mappedGram f) (chartLeg K n a) (chartLeg K n a) = 0 := by
  by_cases he : a = n
  · subst a
    rw [chartLeg_last]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    rw [bilin_sum_axis, mappedGram_total f hn]
  · let d : Axis n := ⟨a - 1, by omega⟩
    have hl : d.val + 1 = a := by dsimp [d]; omega
    rw [← hl, chartLeg_axis, Matrix.toBilin'_single, mappedGram_diag]

private theorem map_chartLeg_sum {R K : Type*} [Ring R] [Ring K]
    (f : R →+* K) (n : ℕ) (w : List ℕ) (d : Axis n) :
    f (((w.map (chartLeg R n)).sum) d) = ((w.map (chartLeg K n)).sum) d := by
  induction w with
  | nil => exact map_zero f
  | cons r w ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, map_add, ih]
    congr 1
    simp only [chartLeg]
    split_ifs <;> simp

/-- The polynomial twice the Gram pairing of two sums of word momenta. -/
def twicePair (n : ℕ) (a b : List ℕ) : Base n :=
  ∑ r, ∑ s, ((a.map (chartLeg (Base n) n)).sum) r * smallS n r s *
    ((b.map (chartLeg (Base n) n)).sum) s

theorem mapped_twicePair {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (f : Base n →+* K) (a b : List ℕ) :
    f (twicePair n a b) = 2 * Matrix.toBilin' (mappedGram f)
      (a.map (chartLeg K n)).sum (b.map (chartLeg K n)).sum := by
  simp only [twicePair, map_sum, map_mul, map_chartLeg_sum, Matrix.toBilin'_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [mappedGram]
  ring

theorem genericChannelsContract : GenericChannelsContract := by
  intro n I hn hnodup hlegal hshort hlong
  let z : Axis n := ⟨0, by omega⟩
  let o : Axis n := ⟨1, by omega⟩
  have hzo : z ≠ o := by intro h; have := congrArg Fin.val h; exact Nat.zero_ne_one this
  let M : Matrix (Axis n) (Axis n) ℚ := fun r s => ConservingGramPerturbation.coefficient z o r s
  let ev := MvPolynomial.eval₂Hom (algebraMap ℚ ℚ) (fun e : Edge n => 2 * M e.val.1 e.val.2)
  have hM : mappedGram ev = M := by
    apply mappedGram_eq hn M
    · ext r s
      exact ConservingGramPerturbation.coefficient_symmetric z o s r
    · exact ConservingGramPerturbation.coefficient_diagonal z o hzo
    · exact ConservingGramPerturbation.subsetCoefficient_univ z o
  let J := I.toFinset
  let S := axesFor n J
  have hJ : J.card = I.length := List.toFinset_card_of_nodup hnodup
  have hS : S.card = (J.erase n).card := by
    rw [← axesFor_map (fun r hr => hlegal r (List.mem_toFinset.mp hr)), Finset.card_map]
  have hsize (A : Finset (Axis n)) (h₁ : 2 ≤ A.card) (h₂ : A.card < n-1) :
      Matrix.toBilin' M (∑ r ∈ A, Pi.single r 1) (∑ r ∈ A, Pi.single r 1) ≠ 0 := by
    rw [bilin_sum_axis]
    apply ConservingGramPerturbation.subsetCoefficient_ne_zero z o A h₁
    simpa using h₂
  have hform : Matrix.toBilin' M ((I.map (chartLeg ℚ n)).sum) ((I.map (chartLeg ℚ n)).sum) ≠ 0 := by
    rw [← List.sum_toFinset _ hnodup, chartLeg_sum]
    change Matrix.toBilin' M ((∑ d ∈ S, Pi.single d (1 : ℚ)) - (if n ∈ J then ∑ d : Axis n, Pi.single d 1 else 0))
      ((∑ d ∈ S, Pi.single d (1 : ℚ)) - (if n ∈ J then ∑ d : Axis n, Pi.single d 1 else 0)) ≠ 0
    by_cases he : n ∈ J
    · rw [Finset.card_erase_of_mem he, hJ] at hS
      simp only [he, ite_true]
      have hv : (∑ d ∈ S, Pi.single d (1 : ℚ)) - (∑ d : Axis n, Pi.single d (1 : ℚ)) =
          -(∑ d ∈ Sᶜ, Pi.single d (1 : ℚ)) := by
        rw [← Finset.sum_add_sum_compl S]
        abel
      rw [hv]
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      have hc : Sᶜ.card = n - 1 - S.card := by simp [Finset.card_compl]
      exact hsize Sᶜ (by omega) (by omega)
    · rw [Finset.erase_eq_of_notMem he, hJ] at hS
      simp only [he, ite_false, sub_zero]
      exact hsize S (by omega) (by omega)
  intro hz
  change Matrix.toBilin' (mappedGram (algebraMap (Base n) (Func n)))
    (I.map (chartLeg (Func n) n)).sum (I.map (chartLeg (Func n) n)).sum = 0 at hz
  have hzP : twicePair n I I = 0 := by
    apply IsFractionRing.injective (Base n) (Func n)
    rw [mapped_twicePair, hz, mul_zero, map_zero]
  have hzEv : ev (twicePair n I I) = 0 := by simp [hzP]
  rw [mapped_twicePair, hM, mul_eq_zero] at hzEv
  exact hform (hzEv.resolve_left (by norm_num))

end
end PionProjection
