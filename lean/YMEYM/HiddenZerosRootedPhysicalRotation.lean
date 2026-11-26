import YMEYM.HiddenZerosFrozen

/-! Moving an off-shell leaf between the ends of an even cyclic source word. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM YMEYM.QTDSQuarticTreeSum237

noncomputable section

private theorem sum_cyclic_step {K : Type*} [AddCommMonoid K] (f : ℕ → K) (n : ℕ)
    (period : f n = f 0) :
    ((List.range n).map fun j => f (1+j)).sum = ((List.range n).map f).sum := by
  cases n with
  | zero => rfl
  | succ n =>
    conv_lhs => rw [List.range_succ]
    conv_rhs => rw [List.range_succ_eq_map]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.map_map, Function.comp_def, add_zero]
    rw [Nat.add_comm 1 n, ← Nat.succ_eq_add_one, period, add_comm]
    simp only [Nat.add_comm 1, Nat.succ_eq_add_one]

private theorem quarticSourceTreeSum_rotate_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (P : V) (X Q : List V → K)
    (w : List V) (even : w.length % 2 = 0) (a : ℕ) (ha : a < 2) :
    quarticSourceTreeSum B P X Q a (w.rotate 1) =
    quarticSourceTreeSum B P X Q (1-a) w := by
  let term (word : List V) (positive : Bool) :=
    ((ChiralAction.srcSplits word).map fun p =>
      (1 / (p.length : K)) * wVertex (p.map (ChiralAction.tBlock B P))
        (altPattern positive p.length) * polProd X Q p (altPattern positive p.length)).sum
  let f (j : ℕ) := term (w.rotate j) (decide (j % 2 = 1-a))
  change ((List.range (w.rotate 1).length).map fun j =>
    term ((w.rotate 1).rotate j) (decide (j % 2 = a))).sum = ((List.range w.length).map f).sum
  have flip (j : ℕ) : decide (j % 2 = a) = decide ((1+j) % 2 = 1-a) := by
    by_cases h : j % 2 = a
    · have h' : (1+j) % 2 = 1-a := by omega
      simp [h,h']
    · have h' : (1+j) % 2 ≠ 1-a := by omega
      simp [h,h']
  simp only [List.length_rotate, List.rotate_rotate, flip]
  change ((List.range w.length).map fun j => f (1+j)).sum = _
  apply sum_cyclic_step
  simp [f, even]

/-- The alternating assignment flips when the last off-shell leaf moves to the
beginning of the even source word. The remaining momenta are arbitrary. -/
theorem dm_move_root {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K)
    (im : K) (a : ℕ) (ha : a < 2) (w : List (Fin r → K)) (odd : w.length % 2 = 1)
    (ρ : Fin r → K) :
    dm r s im a (w ++ [ρ]) = dm r s im (1-a) (ρ :: w) := by
  have rot : (ρ :: w).rotate 1 = w ++ [ρ] := by
    simpa using List.rotate_append_length_eq [ρ] w
  rw [← rot]
  unfold dm
  apply quarticSourceTreeSum_rotate_one
  · simp only [List.length_cons]
    omega
  · exact ha

private theorem length_le_flatten_of_nonempty {A : Type*} (p : List (List A))
    (ne : ∀ b ∈ p, b ≠ []) : p.length ≤ p.flatten.length := by
  induction p with
  | nil => simp
  | cons b p ih =>
    have hb := List.length_pos_of_ne_nil (ne b (by simp))
    have hp := ih (fun c hc => ne c (List.mem_cons_of_mem _ hc))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

theorem dm_short {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K)
    (im : K) (a : ℕ) (w : List (Fin r → K)) (short : w.length < 4) :
    dm r s im a w = 0 := by
  have noCuts (j : ℕ) : ChiralAction.srcSplits (w.rotate j) = [] := by
    cases h : ChiralAction.srcSplits (w.rotate j) with
    | nil => rfl
    | cons p ps =>
      have hp : p ∈ ChiralAction.srcSplits (w.rotate j) := h.symm ▸ List.mem_cons_self
      obtain ⟨fl,ne,h4,_,_⟩ := ChiralAction.mem_srcSplits_iff.mp hp
      have len := length_le_flatten_of_nonempty p ne
      rw [fl, List.length_rotate] at len
      omega
  simp [dm, quarticSourceTreeSum, noCuts]

/-- Write the frozen sourced current with its off-shell root at the front,
including the vanishing one-pion case. -/
theorem Jphi_eq_dm_prepend {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K)
    (im : K) (pol : Bool) (b : List (Fin r)) (odd : b.length % 2 = 1) :
    Jphi r s im pol b =
      -((form r s (rootLeg K r b) (rootLeg K r b))⁻¹) *
        dm r s im (if pol then 1 else 0) (rootLeg K r b :: vec K r b) := by
  by_cases single : b.length = 1
  · have short : (rootLeg K r b :: vec K r b).length < 4 := by
      simp [vec, single]
    rw [Jphi, if_pos single, dm_short r s im _ _ short, mul_zero]
  · rw [Jphi, if_neg single, dm_move_root r s im _ (by cases pol <;> decide) _
      (by simpa [vec] using odd)]
    cases pol <;> simp only [if_true, Bool.false_eq_true, if_false, Nat.sub_zero, Nat.sub_self] <;>
      rw [div_eq_mul_inv] <;> ring

end
end PionProjection.HiddenZeros
