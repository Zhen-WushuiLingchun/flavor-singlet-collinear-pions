import YMEYM.TensorGenerators275

/-!
Literal cyclicity of the actual component-275 F4 amplitude.  This is the
finite rotation sum already in its definition; no kinematic or amplitude
symmetry hypothesis, no change of the field-strength generator.
-/
set_option autoImplicit false

namespace YMEYM.ActualVectorCyclic283

open TensorGenerators275

theorem rotateWord_eq_rotate_of_le (W : List ℕ) (n : ℕ) (hn : n ≤ W.length) :
    rotateWord W n = W.rotate n := by
  exact (List.rotate_eq_drop_append_take hn).symm

theorem rotations_eq_map_rotate (W : List ℕ) :
    rotations W = (List.range W.length).map (fun n => W.rotate n) := by
  unfold rotations
  apply List.map_congr_left
  intro n hn
  exact rotateWord_eq_rotate_of_le W n (Nat.le_of_lt (List.mem_range.mp hn))

theorem rotation_sum_rotate_one {A : Type*} [AddCommMonoid A]
    (W : List ℕ) (F : List ℕ → A) :
    ((rotations (W.rotate 1)).map F).sum = ((rotations W).map F).sum := by
  rw [rotations_eq_map_rotate, rotations_eq_map_rotate]
  simp only [List.length_rotate, List.map_map, Function.comp_def, List.rotate_rotate]
  have hshift : (fun n => F (W.rotate (1 + n))) = (fun n => F (W.rotate (n + 1))) := by
    funext n
    rw [Nat.add_comm]
  rw [hshift]
  by_cases h0 : W.length = 0
  · simp only [h0, List.range_zero, List.map_nil, List.sum_nil]
  · let n := W.length - 1
    have hlen : W.length = n + 1 := by dsimp [n]; omega
    have hperiod : F (W.rotate (n + 1)) = F W := by rw [← hlen, List.rotate_length]
    have hl : ((List.range (n + 1)).map fun i => F (W.rotate (i + 1))).sum =
        ((List.range n).map fun i => F (W.rotate (i + 1))).sum + F W := by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton, hperiod]
    have hr : ((List.range (n + 1)).map fun i => F (W.rotate i)).sum =
        F W + ((List.range n).map fun i => F (W.rotate (i + 1))).sum := by
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.sum_cons, List.rotate_zero, List.map_map,
        Function.comp_def, Nat.succ_eq_add_one]
    rw [hlen, hl, hr, add_comm]

theorem sum_map_flatMap {A ι κ : Type*} [AddMonoid A]
    (L : List ι) (g : ι → List κ) (F : κ → A) :
    ((L.flatMap g).map F).sum = (L.map fun i => ((g i).map F).sum).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

theorem f4Amp_eq_rotation_sum {K σ : Type*} [Field K] [Fintype σ]
    (G : Matrix σ σ K) (p e : ℕ → σ → K) (W : List ℕ) :
    f4Amp G p e W =
      ((rotations W).map fun v =>
        ((compositions W.length 4).map fun c => t8F (blockFields G p e (blocksOf v c)) / 4).sum).sum := by
  unfold f4Amp fourBlockings
  rw [sum_map_flatMap]
  simp only [List.map_map, Function.comp_def]

/-- All-word, literal F4 cyclicity.  Even its totalized denominators need no
regularity premise, because exactly the same block terms are reindexed. -/
theorem f4Amp_rotate_one {K σ : Type*} [Field K] [Fintype σ]
    (G : Matrix σ σ K) (p e : ℕ → σ → K) (W : List ℕ) :
    f4Amp G p e (W.rotate 1) = f4Amp G p e W := by
  rw [f4Amp_eq_rotation_sum, f4Amp_eq_rotation_sum, List.length_rotate]
  exact rotation_sum_rotate_one W _

theorem f4Amp_rotate {K σ : Type*} [Field K] [Fintype σ]
    (G : Matrix σ σ K) (p e : ℕ → σ → K) (W : List ℕ) (n : ℕ) :
    f4Amp G p e (W.rotate n) = f4Amp G p e W := by
  induction n with
  | zero => simp only [List.rotate_zero]
  | succ n ih =>
    have h := f4Amp_rotate_one G p e (W.rotate n)
    rw [List.rotate_rotate] at h
    exact h.trans ih

end YMEYM.ActualVectorCyclic283
