import YMEYM.Round8ContactTransfer

set_option autoImplicit false

namespace PionProjection.Contact

noncomputable section

open YMEYM Matrix
open YMEYM.TensorGenerators275
open scoped BigOperators

/- Algebraic chart definitions shared with the established generic-channel module. -//-- The same coordinate vectors over each coefficient ring. -/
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


theorem q_chart (n r : ℕ) : q n r = chartLeg (Func n) n r := rfl

theorem dot_eq_bilin {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    (G : Matrix σ σ K) (a b : σ → K) : dot G a b = Matrix.toBilin' G a b := by
  rw [Matrix.toBilin'_apply']
  rfl

theorem phys_mom {K σ : Type*} [Field K] [CharZero K] (k : ℕ → σ → K) (w : List ℕ) :
    mom (fun r => DRFrame.phys (k r)) w = DRFrame.phys (mom k w) := by
  induction w with
  | nil => funext i; rcases i with a | a <;> rfl
  | cons r w ih =>
    rw [mom_cons, mom_cons, ih]
    funext i
    rcases i with a | a <;> simp [DRFrame.phys]

theorem phys_pair {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    (G : Matrix σ σ K) (a b : σ → K) :
    dot (DRFrame.drMetric G) (DRFrame.phys a) (DRFrame.phys b) = dot G a b := by
  simp [DRFrame.dot_dr, DRFrame.phys]
  exact dot_zero_left G 0

section Realization

variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]
variable {n : ℕ}

theorem sum_axis_conserved (hn : 4 ≤ n) (k : ℕ → σ → K)
    (hcons : mom k (List.range' 1 n) = 0) :
    (∑ a : Axis n, k (a.val + 1)) = -k n := by
  have ht : (List.range' 1 n).toFinset = Finset.Icc 1 n := by
    ext r
    simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
    omega
  have hins : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnmem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [mom, ← List.sum_toFinset _ List.nodup_range', ht, hins, Finset.sum_insert hnmem] at hcons
  rw [sum_axis_labels]
  exact eq_neg_of_add_eq_zero_right hcons

theorem chartLeg_realize (hn : 4 ≤ n) (k : ℕ → σ → K)
    (hcons : mom k (List.range' 1 n) = 0) (a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
    TensorNaturality275.slotMatrix (fun d : Axis n => k (d.val + 1)) *ᵥ
      chartLeg K n a = k a := by
  let M := TensorNaturality275.slotMatrix (fun d : Axis n => k (d.val + 1))
  have hbasis (d : Axis n) : M *ᵥ Pi.single d 1 = k (d.val + 1) := by
    rw [Matrix.mulVec_single_one]
    rfl
  change M *ᵥ chartLeg K n a = k a
  by_cases he : a = n
  · subst a
    rw [chartLeg_last, Matrix.mulVec_neg, Matrix.mulVec_sum]
    simp only [hbasis, sum_axis_conserved hn k hcons, neg_neg]
  · let d : Axis n := ⟨a - 1, by omega⟩
    have hd : d.val + 1 = a := by dsimp [d]; omega
    rw [← hd, chartLeg_axis, hbasis]

theorem mappedGram_eq_gram [CharZero K] (hn : 4 ≤ n) (G : Matrix σ σ K) (k : ℕ → σ → K)
    (hG : G.IsSymm)
    (hnull : ∀ r, 1 ≤ r → r ≤ n → dot G (k r) (k r) = 0)
    (hcons : mom k (List.range' 1 n) = 0) :
    mappedGram (MvPolynomial.eval₂Hom (algebraMap ℚ K)
      (fun e : Edge n => 2 * dot G (k (e.val.1.val+1)) (k (e.val.2.val+1)))) =
      TensorNaturality275.gram G (fun d : Axis n => k (d.val + 1)) := by
  let H := TensorNaturality275.gram G (fun d : Axis n => k (d.val + 1))
  apply mappedGram_eq hn H
  · ext a b
    exact dot_comm hG _ _
  · intro a
    have ha := a.isLt
    exact hnull (a.val + 1) (by omega) (by omega)
  · simp only [H, TensorNaturality275.gram, Matrix.of_apply, dot_eq_bilin]
    have he : (∑ a : Axis n, ∑ b : Axis n,
        Matrix.toBilin' G (k (a.val+1)) (k (b.val+1))) =
        Matrix.toBilin' G (∑ a : Axis n, k (a.val+1)) (∑ b : Axis n, k (b.val+1)) := by
      simp only [map_sum, LinearMap.sum_apply]
      exact Finset.sum_comm
    rw [he, sum_axis_conserved hn k hcons]
    simpa [map_neg, LinearMap.neg_apply, ← dot_eq_bilin] using hnull n (by omega) le_rfl

end Realization

end
end PionProjection.Contact
