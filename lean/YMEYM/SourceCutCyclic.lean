import YMEYM.SourceCutSewing

/-!
# Cyclic invariance of the literal `treeSum`, and the single-pion sewing at every cyclic channel

`treeSum_rotate`: the literal `ChiralAction.treeSum` (a sum over all rotations `w.rotate j`,
`j < |w|`) is invariant under rotating the word, for any field and any bilinear form (the map
`j ↦ (j + k) % |w|` permutes the rotations).

`treeSum_cut_cyclic`: the round-001 sewing `SourceCutSewing.treeSum_cut` transported to a word `w`
whose rotation `w.rotate k` is `L ++ I ++ R`; this covers a cyclic channel that wraps around the end
of the list representative. `treeSum_cut_cyclic_coeff` is its Laurent-coefficient form.
-/

set_option autoImplicit false

namespace YMEYM.SourceCutCyclic

open CayleyTrees ChiralAction ChiralSoftRegular CayleySoftRegular CayleyPoleFactorization
  SourceCutSewing

section Rotate

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

/-- The rotation-`j` term of `treeSum`. -/
noncomputable def rotTerm (P : V) (u : List V) : K :=
  ((srcSplits u).map fun p =>
    (1 / (p.length : K)) * Vlist (p.map (tBlock B P)) * (p.map (curr B)).prod).sum

theorem treeSum_eq_sum_rotTerm (P : V) (w : List V) :
    treeSum B P w = ∑ j ∈ Finset.range w.length, rotTerm B P (w.rotate j) := by
  unfold treeSum rotTerm
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

open scoped Fin.NatCast in
/-- **Cyclic invariance of the literal source tree sum.** -/
theorem treeSum_rotate (P : V) (w : List V) (k : ℕ) :
    treeSum B P (w.rotate k) = treeSum B P w := by
  rw [treeSum_eq_sum_rotTerm, treeSum_eq_sum_rotTerm, List.length_rotate]
  rcases Nat.eq_zero_or_pos w.length with h0 | hn
  · simp [h0]
  have : NeZero w.length := ⟨hn.ne'⟩
  rw [Finset.sum_range, Finset.sum_range]
  refine Fintype.sum_equiv (Equiv.addRight (k : Fin w.length)) _ _ fun i => ?_
  simp only [Equiv.coe_addRight, Fin.val_add, Fin.val_natCast]
  rw [List.rotate_rotate, Nat.add_mod_mod, List.rotate_mod, Nat.add_comm]

end Rotate

section Cyclic

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : Matrix ι ι K) (w L I R : List (ι → PowerSeries K)) (P : ι → PowerSeries K)

/-- **The single-pion sewing at a cyclic channel of `w`**: `I` is the middle block of the rotation
`w.rotate k = L ++ I ++ R`. -/
theorem treeSum_cut_cyclic (k : ℕ) (hk : w.rotate k = L ++ I ++ R)
    (hI : I.length % 2 = 1) (hI3 : 3 ≤ I.length)
    (hreg : CycGood G (L ++ I ++ R) L.length I.length)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G I.sum I.sum = PowerSeries.X * U) [CharZero K] :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) *
        treeSum (metric G) (lift P) (w.map lift))
      (-numer (Matrix.toBilin' G) (I.map atZero) *
        treeSum (Matrix.toBilin' G) (atZero P) ((L ++ [I.sum] ++ R).map atZero)) := by
  have h := treeSum_cut G L I R P hI hI3 hreg U hU hcut
  rwa [← hk, List.map_rotate, treeSum_rotate] at h

/-- Laurent-coefficient form of `treeSum_cut_cyclic`. -/
theorem treeSum_cut_cyclic_coeff (k : ℕ) (hk : w.rotate k = L ++ I ++ R)
    (hI : I.length % 2 = 1) (hI3 : 3 ≤ I.length)
    (hreg : CycGood G (L ++ I ++ R) L.length I.length)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G I.sum I.sum = PowerSeries.X * U) [CharZero K] :
    (treeSum (metric G) (lift P) (w.map lift)).coeff (-1) =
      (-numer (Matrix.toBilin' G) (I.map atZero) *
        treeSum (Matrix.toBilin' G) (atZero P) ((L ++ [I.sum] ++ R).map atZero)) /
          PowerSeries.constantCoeff U ∧
    ∀ k' : ℤ, k' < -1 → (treeSum (metric G) (lift P) (w.map lift)).coeff k' = 0 :=
  (CayleyLaurentResidue.residue_of_specializes _ U _ hU
    (treeSum_cut_cyclic G w L I R P k hk hI hI3 hreg U hU hcut)).2

end Cyclic

end YMEYM.SourceCutCyclic
