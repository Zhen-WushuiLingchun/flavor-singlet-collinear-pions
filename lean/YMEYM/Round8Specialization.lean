import YMEYM.Round8Supplement
import YMEYM.Round8PointChart
import YMEYM.ActualVectorCutSewing

set_option autoImplicit false

namespace PionProjection.Contact
noncomputable section

open Matrix YMEYM
open YMEYM.TensorGenerators275
open scoped BigOperators

private theorem projectedTree_congr {K σ : Type*} [Field K] [CharZero K]
    [Fintype σ] [DecidableEq σ] (G : Matrix σ σ K) (k k' : ℕ → σ → K) (i j : ℕ)
    {w : List ℕ} (hw : w ≠ []) (hk : ∀ a ∈ w, k a = k' a) :
    projectedTree G k i j w = projectedTree G k' i j w := by
  have hroot : w.getLastD 0 ∈ w := by
    cases w with
    | nil => exact (hw rfl).elim
    | cons a w => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  simp only [projectedTree, ymAmp]
  congr 1
  · apply ActualVectorCutSewing.numer_congr_on_word
    · intro a ha
      rw [hk a ((List.dropLast_sublist w).subset ha)]
    · intro a ha
      rw [hk a ((List.dropLast_sublist w).subset ha)]
  · rw [hk _ hroot]

private theorem regularAt_of_nat_two {K : Type*} [Field K] (n : ℕ) (ev : Base n →+* K) :
    RegularAt ev (2 : Func n) (2 : K) := by
  simpa only [map_ofNat] using regularAt_of_base (ev := ev) (2 : Base n)

private theorem regularAt_gram_entry {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (ev : Base n →+* K) (a b : Axis n) :
    RegularAt ev (gram n a b) (mappedGram ev a b) :=
  (regularAt_of_base (ev := ev) (smallS n a b)).div (regularAt_of_nat_two n ev) two_ne_zero

private theorem regularAt_chartLeg {K : Type*} [Field K] (n : ℕ) (ev : Base n →+* K)
    (r : ℕ) (a : Axis n) : RegularAt ev (q n r a) (chartLeg K n r a) := by
  rw [q_chart]
  simp only [chartLeg]
  split_ifs
  · exact (regularAt_one (ev := ev)).neg
  · exact regularAt_one
  · exact regularAt_zero

private theorem regularAt_pair {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (ev : Base n →+* K) (a b : ℕ) :
    RegularAt ev (Matrix.toBilin' (gram n) (q n a) (q n b))
      (Matrix.toBilin' (mappedGram ev) (chartLeg K n a) (chartLeg K n b)) := by
  have h₁ := mapped_twicePair (algebraMap (Base n) (Func n)) [a] [b]
  have h₂ := mapped_twicePair ev [a] [b]
  simp only [List.map_singleton, List.sum_singleton] at h₁ h₂
  change _ = 2 * Matrix.toBilin' (gram n) (q n a) (q n b) at h₁
  have h := (regularAt_of_base (ev := ev) (twicePair n [a] [b])).div
    (regularAt_of_nat_two n ev) two_ne_zero
  rw [h₁, h₂, mul_comm (2 : Func n), mul_div_cancel_right₀ _ two_ne_zero,
    mul_comm (2 : K), mul_div_cancel_right₀ _ two_ne_zero] at h
  exact h

theorem specialization : SpecializationContract := by
  intro K _ _ σ _ _ G k n i j W hperm hn hG hnull hcons hchannels
  let ev := Residues.pointEval n G k
  let S : Matrix (Axis n) (Axis n) K := mappedGram ev
  let x := chartLeg K n
  let M := TensorNaturality275.slotMatrix (fun d : Axis n => k (d.val + 1))
  let k' : ℕ → σ → K := fun r => M *ᵥ x r
  have hisom : Mᵀ * G * M = S := by
    rw [TensorNaturality275.slotMatrix_isometry]
    exact (mappedGram_eq_gram hn G k hG hnull hcons).symm
  have hlen : W.length = n := hperm.length_eq.trans (List.length_range' ..)
  have hw : W ≠ [] := by intro h; simp [h] at hlen; omega
  have hk (r : ℕ) (hr : r ∈ W) : k' r = k r := by
    have hr' := List.mem_range'_1.mp (hperm.mem_iff.mp hr)
    exact chartLeg_realize hn k hcons r hr'.1 (by omega)
  have hsub (X : List ℕ) (hX : X <:+: W.dropLast) :
      dot S (mom x X) (mom x X) = dot G (mom k X) (mom k X) := by
    have hmx : M *ᵥ mom x X = mom k X := by
      rw [← TensorNaturality275.mom_map]
      apply ActualVectorCutSewing.mom_congr_on_word
      intro a ha
      exact hk a ((List.dropLast_sublist W).subset (hX.sublist.subset ha))
    rw [← TensorNaturality275.dot_map hisom, hmx]
  have hs : TensorSpecialization281.NumerReg (DRFrame.drMetric S)
      (fun r => DRFrame.phys (x r)) W.dropLast := by
    intro X hX h2 hlt
    rw [phys_mom, phys_pair, hsub X hX]
    exact hchannels X hX h2 (by simp only [List.length_dropLast, hlen] at hlt; omega)
  have hregG (a b : DRFrame.DRIndex (Axis n)) :
      RegularAt ev (DRFrame.drMetric (gram n) a b) (DRFrame.drMetric S a b) := by
    rcases a with a | (a | ⟨⟩) <;> rcases b with b | (b | ⟨⟩) <;> simp only [DRFrame.drMetric]
    all_goals first | exact regularAt_zero | exact regularAt_one
                    | exact regularAt_gram_entry n ev a b | exact (regularAt_gram_entry n ev a b).neg
  have hp (r : ℕ) (a : DRFrame.DRIndex (Axis n)) :
      RegularAt ev (DRFrame.phys (q n r) a) (DRFrame.phys (x r) a) := by
    rcases a with a | (a | ⟨⟩)
    · exact regularAt_chartLeg n ev r a
    · exact regularAt_zero
    · exact regularAt_zero
  have he (r : ℕ) (a : DRFrame.DRIndex (Axis n)) :
      RegularAt ev ((if r = i ∨ r = j then DRFrame.anchor else DRFrame.copy (q n r)) a)
        ((if r = i ∨ r = j then DRFrame.anchor else DRFrame.copy (x r)) a) := by
    split_ifs
    · rcases a with a | (a | ⟨⟩)
      · exact regularAt_zero
      · exact regularAt_zero
      · exact regularAt_one
    · rcases a with a | (a | ⟨⟩)
      · exact regularAt_zero
      · exact regularAt_chartLeg n ev r a
      · exact regularAt_zero
  have hym : RegularAt ev (rawYM n i j W) (projectedTree S x i j W) :=
    ymAmp_regular ev hregG hp he hs
  have himage : projectedTree S x i j W = projectedTree G k i j W :=
    (projectedTree_map hisom x i j W).symm.trans (projectedTree_congr G k' k i j hw hk)
  refine ⟨himage ▸ hym, ?_⟩
  have hpairs (a b : ℕ) :
      RegularAt ev (Matrix.toBilin' (gram n) (q n a) (q n b))
        (Matrix.toBilin' G (k' a) (k' b)) := by
    rw [← dot_eq_bilin, ← dot_eq_bilin, TensorNaturality275.dot_map hisom, dot_eq_bilin]
    simpa only [dot_eq_bilin] using regularAt_pair n ev a b
  have hc : ∀ c : List ℕ, c <:+: W.dropLast → 3 ≤ c.length →
        c.length + 2 ≤ W.dropLast.length → c.length % 2 = 1 →
        CayleyTrees.prop (Matrix.toBilin' G) (c.map k') ≠ 0 := by
    intro c hi h3 hlt _
    have hm : c.map k' = c.map k :=
      List.map_congr_left fun a ha => hk a ((List.dropLast_sublist W).subset (hi.sublist.subset ha))
    rw [hm, CayleyTrees.prop, CayleyTrees.total, ← dot_eq_bilin, ← mom]
    exact hchannels c hi (by omega) (by simp only [List.length_dropLast, hlen] at hlt; omega)
  have hC := cayleyNumer_regular ev (Matrix.toBilin' (gram n)) (Matrix.toBilin' G) (q n) k'
    hpairs W.dropLast hc
  have hm : W.dropLast.map k' = W.dropLast.map k :=
    List.map_congr_left fun a ha => hk a ((List.dropLast_sublist W).subset ha)
  simpa only [genericPions, CayleyTrees.amplitude, List.map_dropLast, hm] using hC

#print axioms specialization

end
end PionProjection.Contact
