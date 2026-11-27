import YMEYM.PionProjectionRational
import YMEYM.PionProjectionKinematics
import YMEYM.TensorNaturality275
import YMEYM.TensorSpecialization281Transfer

set_option autoImplicit false

namespace PionProjection.Contact

noncomputable section

open Matrix YMEYM
open YMEYM.TensorGenerators275 (dot)
open scoped BigOperators

variable {K σ τ : Type*} [Field K]
variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/- These isometry lemmas are the rectangular change-of-basis calculations from
PionProjectionTransport. They are proved here without importing its conversion theorem. -/def doubleWeights : Sum σ σ → K
  | .inl _ => 1 / 4
  | .inr _ => -(1 / 4)

def doubleMatrix (G : Matrix σ σ K) : Matrix (Sum σ σ) σ K
  | .inl i, j => (1 + G) i j
  | .inr i, j => (1 - G) i j

theorem doubleMatrix_isometry [CharZero K] (G : Matrix σ σ K) (hG : G.IsSymm) :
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

theorem projectedTree_map [CharZero K]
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

theorem amplitude_isometry (w : List V) :
    amplitude B' (w.map f) = amplitude B w := by
  rw [amplitude, amplitude, ← List.map_dropLast]
  exact (currentNumerator_isometry f B B' hB _ _ rfl).2

end Bilinear


section RegularValues

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The regular value relation records both the rational function and its specialization. -/
def regularPairs (ev : R →+* K) : Subring (FractionRing R × K) where
  carrier := {xy | RegularAt ev xy.1 xy.2}
  zero_mem' := regularAt_zero
  one_mem' := regularAt_one
  add_mem' := fun ha hb => ha.add hb
  mul_mem' := fun ha hb => ha.mul hb
  neg_mem' := fun ha => ha.neg

def ringAt (ev : R →+* K) :
    TensorSpecialization281.LocalSpec (regularPairs ev) (FractionRing R) K where
  iota := (RingHom.fst _ _).comp (regularPairs ev).subtype
  psi := (RingHom.snd _ _).comp (regularPairs ev).subtype
  hunit := by
    rintro ⟨⟨x, y⟩, h⟩ hy
    change y ≠ 0 at hy
    have hx : x ≠ 0 := by
      intro hz
      subst x
      obtain ⟨a, d, hd, heq, hv⟩ := h
      have ha : a = 0 := by
        apply (IsFractionRing.injective R (FractionRing R))
        simpa using heq.symm
      exact hy ((mul_eq_zero.mp (by simpa [ha] using hv)).resolve_left hd)
    have hinv : (x⁻¹, y⁻¹) ∈ regularPairs ev := h.inv hy
    use ⟨⟨(x, y), h⟩, ⟨(x⁻¹, y⁻¹), hinv⟩, ?_, ?_⟩
    · apply Subtype.ext
      exact Prod.ext (mul_inv_cancel₀ hx) (mul_inv_cancel₀ hy)
    · apply Subtype.ext
      exact Prod.ext (inv_mul_cancel₀ hx) (inv_mul_cancel₀ hy)

theorem ringAt_iff (ev : R →+* K) {z : FractionRing R} {v : K} :
    (ringAt ev).Rel z v ↔ RegularAt ev z v := by
  constructor
  · rintro ⟨⟨⟨x, y⟩, h⟩, hx, hy⟩
    change x = z at hx
    change y = v at hy
    change RegularAt ev x y at h
    simpa only [← hx, ← hy] using h
  · intro h
    exact ⟨⟨(z, v), h⟩, rfl, rfl⟩

theorem regularAt_unique (ev : R →+* K) {z : FractionRing R} {a b : K}
    (ha : RegularAt ev z a) (hb : RegularAt ev z b) : a = b := by
  obtain ⟨A, D, hD, ha, hva⟩ := ha
  obtain ⟨B, E, hE, hb, hvb⟩ := hb
  have h : E * A = D * B := by
    apply (IsFractionRing.injective R (FractionRing R))
    simp only [map_mul, ← ha, ← hb]
    ring
  have hv := congrArg ev h
  simp only [map_mul, ← hva, ← hvb] at hv
  exact (mul_left_cancel₀ hD) ((mul_left_cancel₀ hE) (by
    simpa only [mul_left_comm (ev E) (ev D)] using hv))

/-- The existing local specialization recursion in the regular-value relation. -/
theorem ymAmp_regular (ev : R →+* K) {M : Matrix σ σ (FractionRing R)} {N : Matrix σ σ K}
    {p e : ℕ → σ → FractionRing R} {q f : ℕ → σ → K}
    (hM : ∀ a b, RegularAt ev (M a b) (N a b))
    (hp : ∀ i a, RegularAt ev (p i a) (q i a))
    (he : ∀ i a, RegularAt ev (e i a) (f i a))
    {w : List ℕ} (hw : TensorSpecialization281.NumerReg N q w.dropLast) :
    RegularAt ev (TensorGenerators275.ymAmp M p e w) (TensorGenerators275.ymAmp N q f w) := by
  open TensorSpecialization281 in
  apply (ringAt_iff ev).mp
  apply rel_dot (S := ringAt ev)
  · intro a b
    exact (ringAt_iff ev).mpr (hM a b)
  · apply numer_rel
    · intro a b
      exact (ringAt_iff ev).mpr (hM a b)
    · intro i a
      exact (ringAt_iff ev).mpr (hp i a)
    · intro i a
      exact (ringAt_iff ev).mpr (he i a)
    · exact hw
  · intro a
    exact (ringAt_iff ev).mpr (he _ a)

end RegularValues

end
end PionProjection.Contact


