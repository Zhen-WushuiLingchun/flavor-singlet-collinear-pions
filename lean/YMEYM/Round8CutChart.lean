import YMEYM.Round8Batch3
import YMEYM.Round8PointChart
import YMEYM.ActualVectorCutCollapsed

/-! Gram chart and ordered-word facts used in the cut specialization. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PionProjection.Residues
noncomputable section

open YMEYM Matrix TensorGenerators275 TensorNaturality275
open ActualVectorCutSewing Contact

variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

theorem word_range {n : ℕ} {W : List ℕ} (hW : W.Perm (List.range' 1 n)) :
    ∀ r ∈ W, 1 ≤ r ∧ r ≤ n := by
  intro r hr
  have hm := List.mem_range'_1.mp (hW.mem_iff.mp hr)
  omega

theorem word_nodup {n : ℕ} {W : List ℕ} (hW : W.Perm (List.range' 1 n)) : W.Nodup :=
  hW.nodup_iff.mpr List.nodup_range'

theorem word_length {n : ℕ} {W : List ℕ} (hW : W.Perm (List.range' 1 n)) : W.length = n := by
  simpa using hW.length_eq

def pointSlots (n : ℕ) (k : ℕ → σ → K) : Matrix σ (Axis n) K :=
  slotMatrix (fun d => k (d.val + 1))

theorem pointSlots_isometry {n : ℕ} (hn : 4 ≤ n) (G : Matrix σ σ K) (k : ℕ → σ → K)
    (hG : G.IsSymm) (hnull : ∀ r, 1 ≤ r → r ≤ n → dot G (k r) (k r) = 0)
    (hcons : mom k (List.range' 1 n) = 0) :
    (pointSlots n k)ᵀ * G * pointSlots n k = mappedGram (pointEval n G k) :=
  (slotMatrix_isometry G (fun d : Axis n => k (d.val + 1))).trans
    (mappedGram_eq_gram hn G k hG hnull hcons).symm

theorem pointSlots_mom {n : ℕ} (hn : 4 ≤ n) (k : ℕ → σ → K)
    (hcons : mom k (List.range' 1 n) = 0) (X : List ℕ)
    (hx : ∀ r ∈ X, 1 ≤ r ∧ r ≤ n) :
    pointSlots n k *ᵥ mom (chartLeg K n) X = mom k X := by
  rw [← mom_map]
  apply mom_congr_on_word
  intro r hr
  exact chartLeg_realize hn k hcons r (hx r hr).1 (hx r hr).2

/-- The actual polynomial representative of the generic cut denominator. -/
def channelPoly (n : ℕ) (X : List ℕ) : Base n := MvPolynomial.C (1 / 2) * twicePair n X X

theorem map_channelPoly {n : ℕ} (ev : Base n →+* K) (X : List ℕ) :
    ev (channelPoly n X) = CayleyTrees.prop (Matrix.toBilin' (mappedGram ev)) (X.map (chartLeg K n)) := by
  rw [channelPoly, map_mul, mapped_twicePair, CayleyTrees.prop, CayleyTrees.total]
  have he : ev (MvPolynomial.C (1 / 2)) = (1 : K) / 2 := by
    rw [← MvPolynomial.algebraMap_eq]
    change (ev.comp (algebraMap ℚ (Base n))) (1 / 2) = _
    rw [map_div₀]
    simp
  rw [he]
  field_simp

theorem channelPoly_generic (n : ℕ) (X : List ℕ) :
    algebraMap (Base n) (Func n) (channelPoly n X) =
      CayleyTrees.prop (Matrix.toBilin' (PionProjection.gram n)) (X.map (q n)) :=
  map_channelPoly (algebraMap (Base n) (Func n)) X

theorem prop_dot (G : Matrix σ σ K) (k : ℕ → σ → K) (X : List ℕ) :
    CayleyTrees.prop (Matrix.toBilin' G) (X.map k) = dot G (mom k X) (mom k X) :=
  (dot_eq_bilin _ _ _).symm

theorem eval_channelPoly {n : ℕ} (hn : 4 ≤ n) (G : Matrix σ σ K) (k : ℕ → σ → K)
    (hG : G.IsSymm) (hNz : ∀ r, 1 ≤ r → r ≤ n → dot G (k r) (k r) = 0)
    (hCons : mom k (List.range' 1 n) = 0) (X : List ℕ) (hX : ∀ r ∈ X, 1 ≤ r ∧ r ≤ n) :
    pointEval n G k (channelPoly n X) = dot G (mom k X) (mom k X) := by
  rw [map_channelPoly, prop_dot]
  rw [← TensorNaturality275.dot_map (pointSlots_isometry hn G k hG hNz hCons),
    pointSlots_mom hn k hCons X hX]

theorem cutMass_chart {n : ℕ} (hn : 4 ≤ n) (G : Matrix σ σ K) (k : ℕ → σ → K)
    (hG : G.IsSymm) (hNz : ∀ r, 1 ≤ r → r ≤ n → dot G (k r) (k r) = 0)
    (hCons : mom k (List.range' 1 n) = 0) (X : List ℕ) (hX : ∀ r ∈ X, 1 ≤ r ∧ r ≤ n) :
    dot (mappedGram (pointEval n G k)) (mom (chartLeg K n) X) (mom (chartLeg K n) X) =
      dot G (mom k X) (mom k X) := by
  rw [← prop_dot, ← map_channelPoly]
  exact eval_channelPoly hn G k hG hNz hCons X hX

theorem regular_gram_entry {n : ℕ} (ev : Base n →+* K) (r s : Axis n) :
    RegularAt ev (PionProjection.gram n r s) (mappedGram ev r s) := by
  have hTwo : RegularAt ev (2 : Func n) (2 : K) := by
    simpa [one_add_one_eq_two] using (regularAt_one (ev := ev)).add regularAt_one
  exact (regularAt_of_base (ev := ev) (smallS n r s)).div hTwo two_ne_zero

theorem regular_chartLeg {n : ℕ} (ev : Base n →+* K) (r : ℕ) (s : Axis n) :
    RegularAt ev (q n r s) (chartLeg K n r s) := by
  simp only [q_chart, chartLeg]
  split_ifs
  · exact regularAt_one.neg
  · exact regularAt_one
  · exact regularAt_zero

end
end PionProjection.Residues
