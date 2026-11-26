import YMEYM.PionProjectionRegular
import YMEYM.TensorNaturality275

/-! Transport the complete regular tree through a rectangular isometry.
The symmetric form can be degenerate. The auxiliary diagonal form and the
transport do not enter the statement of the frozen endpoint interface. -/

set_option autoImplicit false

namespace PionProjection

noncomputable section

open Matrix YMEYM
open YMEYM.TensorGenerators275 (dot)

variable {K σ τ : Type*} [Field K]
variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

private def doubleWeights : Sum σ σ → K
  | .inl _ => 1 / 4
  | .inr _ => -(1 / 4)

private def doubleMatrix (G : Matrix σ σ K) : Matrix (Sum σ σ) σ K
  | .inl i, j => (1 + G) i j
  | .inr i, j => (1 - G) i j

private theorem doubleMatrix_isometry [CharZero K] (G : Matrix σ σ K) (hG : G.IsSymm) :
    (doubleMatrix G)ᵀ * diagonal (doubleWeights (σ := σ) (K := K)) * doubleMatrix G = G := by
  calc
    _ = (1 / 4 : K) • ((1 + G)ᵀ * (1 + G)) -
        (1 / 4 : K) • ((1 - G)ᵀ * (1 - G)) := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal]
      simp only [Fintype.sum_sum_type, doubleMatrix, doubleWeights,
        Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      simp only [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1 <;>
        apply Finset.sum_congr rfl <;>
        intro a _ <;> ring
    _ = G := by
      rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, hG.eq, ← smul_sub]
      have h : (1 + G) * (1 + G) - (1 - G) * (1 - G) = (4 : K) • G := by
        rw [show (4 : K) = 1 + 1 + 1 + 1 by norm_num]
        simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, add_smul, one_smul]
        abel
      rw [h, smul_smul]
      norm_num

private def liftMatrix (M : Matrix τ σ K) : Matrix (DRFrame.DRIndex τ) (DRFrame.DRIndex σ) K
  | .inl i, .inl j => M i j
  | .inr (.inl i), .inr (.inl j) => M i j
  | .inr (.inr _), .inr (.inr _) => 1
  | _, _ => 0

omit [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
private theorem liftMatrix_mulVec (M : Matrix τ σ K) (u : DRFrame.DRIndex σ → K)
    (i : DRFrame.DRIndex τ) :
    (liftMatrix M *ᵥ u) i =
      match i with
      | .inl j => (M *ᵥ fun a => u (.inl a)) j
      | .inr (.inl j) => (M *ᵥ fun a => u (.inr (.inl a))) j
      | .inr (.inr _) => u (.inr (.inr ())) := by
  rcases i with a | (a | ⟨⟩) <;>
    simp [liftMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq τ] in
private theorem liftMatrix_isometry [CharZero K]
    {G : Matrix σ σ K} {H : Matrix τ τ K} {M : Matrix τ σ K}
    (hM : Mᵀ * H * M = G) :
    (liftMatrix M)ᵀ * DRFrame.drMetric H * liftMatrix M = DRFrame.drMetric G := by
  apply Matrix.toBilin'.injective
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
  change dot ((liftMatrix M)ᵀ * DRFrame.drMetric H * liftMatrix M) a b =
    dot (DRFrame.drMetric G) a b
  rw [← TensorNaturality275.dot_map (M := liftMatrix M) (G' := DRFrame.drMetric H) rfl a b]
  simp only [DRFrame.dot_dr, liftMatrix_mulVec, TensorNaturality275.dot_map hM]

private theorem projectedTree_map [CharZero K]
    {G : Matrix σ σ K} {H : Matrix τ τ K} {M : Matrix τ σ K}
    (hM : Mᵀ * H * M = G) (k : ℕ → σ → K) (i j : ℕ) (W : List ℕ) :
    projectedTree H (fun r => M *ᵥ k r) i j W = projectedTree G k i j W := by
  have phys (a : σ → K) : liftMatrix M *ᵥ DRFrame.phys a = DRFrame.phys (M *ᵥ a) := by
    funext x
    rw [liftMatrix_mulVec]
    rcases x with b | (b | ⟨⟩) <;> simp [DRFrame.phys, Matrix.mulVec, dotProduct]
  have copy (a : σ → K) : liftMatrix M *ᵥ DRFrame.copy a = DRFrame.copy (M *ᵥ a) := by
    funext x
    rw [liftMatrix_mulVec]
    rcases x with b | (b | ⟨⟩) <;> simp [DRFrame.copy, Matrix.mulVec, dotProduct]
  have anchor : liftMatrix M *ᵥ (DRFrame.anchor : DRFrame.DRIndex σ → K) = DRFrame.anchor := by
    funext x
    rw [liftMatrix_mulVec]
    rcases x with b | (b | ⟨⟩) <;> simp [DRFrame.anchor, Matrix.mulVec, dotProduct]
  have pol (r : ℕ) :
      liftMatrix M *ᵥ (if r = i ∨ r = j then DRFrame.anchor else DRFrame.copy (k r)) =
      (if r = i ∨ r = j then DRFrame.anchor else DRFrame.copy (M *ᵥ k r)) := by
    split_ifs <;> simp only [anchor, copy]
  simpa only [projectedTree, phys, pol] using
    (TensorNaturality275.ymAmp_map (liftMatrix_isometry hM)
      (fun r => DRFrame.phys (k r))
      (fun r => if r = i ∨ r = j then DRFrame.anchor else DRFrame.copy (k r)) W)

section Bilinear

open CayleyTrees

variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
variable (f : V →ₗ[K] V') (B : LinearMap.BilinForm K V) (B' : LinearMap.BilinForm K V')
variable (hB : ∀ u v, B' (f u) (f v) = B u v)

include hB

private theorem prop_isometry (w : List V) : prop B' (w.map f) = prop B w := by
  simp only [prop, total, ← map_list_sum, hB]

private theorem vertex_isometry (p : List (List V)) :
    vertex B' (p.map (List.map f)) = vertex B p := by
  have ho : oddSum (p.map (List.map f)) = f (oddSum p) := by
    rw [oddSum, oddSum, alt_map, ← List.map_flatten, map_list_sum]
  simp only [vertex, List.length_map, ho, hB]

private theorem currentNumerator_isometry : ∀ (n : ℕ) (w : List V), w.length = n →
    curr B' (w.map f) = curr B w ∧ numer B' (w.map f) = numer B w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn
    have hnum : numer B' (w.map f) = numer B w := by
      rw [numer_eq, numer_eq, oddSplits_map, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      simp only [Function.comp_apply]
      rw [vertex_isometry f B B' hB, List.map_map]
      congr 2
      refine List.map_congr_left fun b hb => ?_
      simp only [Function.comp_apply]
      exact (ih b.length (hn ▸ length_lt_of_mem_oddSplits hp hb) b rfl).1
    refine ⟨?_, hnum⟩
    simp only [curr_eq, List.length_map, hnum, prop_isometry f B B' hB]

private theorem amplitude_isometry (w : List V) :
    amplitude B' (w.map f) = amplitude B w := by
  rw [amplitude, amplitude, ← List.map_dropLast]
  exact (currentNumerator_isometry f B B' hB _ _ rfl).2

end Bilinear

/-- The same regular tree identity with an arbitrary symmetric input metric. -/
theorem symmetricProjectedTree
    {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]
    (G : Matrix σ σ K) (hG : G.IsSymm)
    (k : ℕ → σ → K) (i j : ℕ) (W : List ℕ)
    (hmin : 4 ≤ W.length) (hnd : W.Nodup) (hi : i ∈ W) (hj : j ∈ W) (hij : i ≠ j)
    (heven : W.length % 2 = 0)
    (hnull : ∀ r ∈ W, Matrix.toBilin' G (k r) (k r) = 0)
    (hcons : TensorGenerators275.mom k W = 0)
    (hreg : ∀ r : ℕ, ∀ I : List ℕ, I <:+: W.rotate r → 2 ≤ I.length → I.length + 2 ≤ W.length →
      CayleyTrees.prop (Matrix.toBilin' G) (I.map k) ≠ 0) :
    projectedTree G k i j W = (-1 : K) ^ (W.length / 2) *
      CayleyTrees.amplitude (Matrix.toBilin' G) (W.map k) := by
  let g := doubleWeights (σ := σ) (K := K)
  let M := doubleMatrix G
  let f := M.mulVecLin
  let k' := fun r => f (k r)
  have hM : Mᵀ * diagonal g * M = G := doubleMatrix_isometry G hG
  have hB (u v : σ → K) :
      Matrix.toBilin' (diagonal g) (f u) (f v) = Matrix.toBilin' G u v := by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
    exact TensorNaturality275.dot_map hM u v
  have hn' : ∀ r ∈ W, Matrix.toBilin' (diagonal g) (k' r) (k' r) = 0 := by
    intro r hr
    exact (hB (k r) (k r)).trans (hnull r hr)
  have hc' : TensorGenerators275.mom k' W = 0 := by
    change TensorGenerators275.mom (fun r => M *ᵥ k r) W = 0
    rw [TensorNaturality275.mom_map, hcons, Matrix.mulVec_zero]
  have hp (I : List ℕ) : CayleyTrees.prop (Matrix.toBilin' (diagonal g)) (I.map k') =
      CayleyTrees.prop (Matrix.toBilin' G) (I.map k) := by
    simpa only [List.map_map, Function.comp_def] using
      (prop_isometry f _ _ hB (I.map k))
  have hr' : commonRegular g k' W := by
    intro r I hI h2 hl
    rw [hp I]
    exact hreg r I hI h2 hl
  calc
    _ = projectedTree (diagonal g) k' i j W := (projectedTree_map hM k i j W).symm
    _ = (-1 : K) ^ (W.length / 2) *
        CayleyTrees.amplitude (Matrix.toBilin' (diagonal g)) (W.map k') :=
      regularContract K (Sum σ σ) g k' i j W hmin hnd hi hj hij heven hn' hc' hr'
    _ = _ := by
      congr 1
      simpa only [List.map_map, Function.comp_def] using
        (amplitude_isometry f _ _ hB (W.map k))

end

end PionProjection
