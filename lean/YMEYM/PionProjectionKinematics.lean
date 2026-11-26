import YMEYM.PionProjection
import YMEYM.ConservingGramPerturbation

/-! Coordinates and total-momentum identities for the frozen Gram chart. -/

set_option autoImplicit false

namespace PionProjection
noncomputable section

open YMEYM Matrix
open scoped BigOperators

private def axisZero {n : ℕ} (hn : 4 ≤ n) : Axis n := ⟨0, by omega⟩
private def axisOne {n : ℕ} (hn : 4 ≤ n) : Axis n := ⟨1, by omega⟩

private theorem axisZero_ne_one {n : ℕ} (hn : 4 ≤ n) : axisZero hn ≠ axisOne hn := by
  intro h
  have := congrArg Fin.val h
  exact Nat.zero_ne_one this

private def orderedPairMatrix {R σ : Type*} [Zero R] [One R] [DecidableEq σ]
    (a b : σ) : Matrix σ σ R :=
  fun r s => if (a,b) = (r,s) ∨ (a,b) = (s,r) then 1 else 0

private def sumEntries {R σ : Type*} [CommSemiring R] [Fintype σ] :
    Matrix σ σ R →ₗ[R] R where
  toFun M := ∑ r, ∑ s, M r s
  map_add' A B := by simp [Finset.sum_add_distrib]
  map_smul' c A := by simp [Finset.mul_sum]

private theorem sumEntries_pair {R σ : Type*} [CommSemiring R] [Fintype σ] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) : sumEntries (orderedPairMatrix (R := R) a b) = 2 := by
  have hexpand (r s : σ) : orderedPairMatrix (R := R) a b r s =
      (if r = a then 1 else 0) * (if s = b then 1 else 0) +
      (if r = b then 1 else 0) * (if s = a then 1 else 0) := by
    by_cases hr : r = a
    · subst r
      simp [orderedPairMatrix, hab, Ne.symm hab, eq_comm]
    · by_cases hr' : r = b
      · subst r
        simp [orderedPairMatrix, hab, Ne.symm hab, eq_comm]
      · simp [orderedPairMatrix, hr, hr', Ne.symm hr, Ne.symm hr']
  change (∑ r : σ, ∑ s : σ, orderedPairMatrix (R := R) a b r s) = 2
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
  norm_num

theorem smallS_symm (n : ℕ) (r s : Axis n) : smallS n r s = smallS n s r := by
  unfold smallS
  simp only [or_comm]

theorem smallS_diag (n : ℕ) (r : Axis n) : smallS n r r = 0 := by
  have hn : ¬ (r.val = 0 ∧ r.val = 1) := by omega
  simp only [smallS, or_self, hn, ite_false]
  apply Finset.sum_eq_zero
  intro e _
  have he : e.val ≠ (r, r) := by
    intro h
    have hl := e.property.1
    rw [h] at hl
    exact (lt_irrefl r) hl
  simp [he]

theorem smallS_free {n : ℕ} {r s : Axis n} (hrs : r < s)
    (hfree : ¬ (r.val = 0 ∧ s.val = 1)) :
    smallS n r s = MvPolynomial.X (⟨(r,s), hrs, hfree⟩ : Edge n) := by
  classical
  have hrev : ¬ (s.val = 0 ∧ r.val = 1) := by
    change r.val < s.val at hrs
    omega
  let e : Edge n := ⟨(r,s), hrs, hfree⟩
  simp only [smallS, hfree, hrev, or_self, ite_false]
  rw [Finset.sum_eq_single e]
  · simp [e]
  · intro f _ hf
    have hf₁ : f.val ≠ (r,s) := fun h => hf (Subtype.ext h)
    have hf₂ : f.val ≠ (s,r) := by
      intro h
      have hlt := f.property.1
      rw [h] at hlt
      exact (not_lt_of_gt hrs) hlt
    simp [hf₁, hf₂]
  · simp

private theorem omittedMatrix_apply {n : ℕ} (hn : 4 ≤ n) (r s : Axis n) :
    orderedPairMatrix (R := Base n) (axisZero hn) (axisOne hn) r s =
      if (r.val = 0 ∧ s.val = 1) ∨ (s.val = 0 ∧ r.val = 1) then 1 else 0 := by
  simp [orderedPairMatrix, Prod.ext_iff, Fin.ext_iff, axisZero, axisOne, eq_comm]

private theorem smallS_matrix {n : ℕ} (hn : 4 ≤ n) :
    (Matrix.of (smallS n) : Matrix (Axis n) (Axis n) (Base n)) =
      ∑ e : Edge n, (MvPolynomial.X e : Base n) •
        (orderedPairMatrix (R := Base n) e.val.1 e.val.2 - orderedPairMatrix (axisZero hn) (axisOne hn)) := by
  apply Matrix.ext
  intro r s
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, omittedMatrix_apply hn]
  by_cases hout : (r.val = 0 ∧ s.val = 1) ∨ (s.val = 0 ∧ r.val = 1)
  · have hzero (e : Edge n) : orderedPairMatrix (R := Base n) e.val.1 e.val.2 r s = 0 := by
      obtain ⟨⟨a,b⟩, hab, he⟩ := e
      change a.val < b.val at hab
      change ¬ (a.val = 0 ∧ b.val = 1) at he
      simp only [orderedPairMatrix, Prod.mk.injEq, ite_eq_right_iff, one_ne_zero, imp_false]
      intro hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    simp [smallS, hout, hzero]
  · simp [smallS, hout, orderedPairMatrix, mul_ite, Prod.ext_iff]

theorem smallS_total {n : ℕ} (hn : 4 ≤ n) : (∑ r, ∑ s, smallS n r s) = 0 := by
  change sumEntries (Matrix.of (smallS n)) = 0
  let terms (e : Edge n) : Matrix (Axis n) (Axis n) (Base n) :=
    (MvPolynomial.X e : Base n) •
      (orderedPairMatrix e.val.1 e.val.2 - orderedPairMatrix (axisZero hn) (axisOne hn))
  have hsum : (Matrix.of (smallS n)) = ∑ e, terms e := smallS_matrix hn
  rw [hsum, map_sum (sumEntries (σ := Axis n) (R := Base n)) terms]
  apply Finset.sum_eq_zero
  intro e _
  dsimp [terms]
  rw [LinearMap.map_smul, map_sub, sumEntries_pair (ne_of_lt e.property.1),
    sumEntries_pair (axisZero_ne_one hn), sub_self, smul_zero]

def mappedGram {n : ℕ} {K : Type*} [Field K] (f : Base n →+* K) : Matrix (Axis n) (Axis n) K :=
  fun r s => f (smallS n r s) / 2

theorem mappedGram_symm {n : ℕ} {K : Type*} [Field K] (f : Base n →+* K) :
    (mappedGram f).IsSymm := by
  ext r s
  change f (smallS n s r) / 2 = f (smallS n r s) / 2
  rw [smallS_symm n s r]

theorem mappedGram_diag {n : ℕ} {K : Type*} [Field K] (f : Base n →+* K) (r : Axis n) :
    mappedGram f r r = 0 := by simp [mappedGram, smallS_diag]

theorem mappedGram_total {n : ℕ} {K : Type*} [Field K] (f : Base n →+* K) (hn : 4 ≤ n) :
    (∑ r, ∑ s, mappedGram f r s) = 0 := by
  simp only [mappedGram, ← Finset.sum_div]
  simp only [← map_sum f, smallS_total hn, map_zero, zero_div]

/-- The omitted pair is determined by symmetry, the diagonal and the total sum. -/
theorem mappedGram_eq {n : ℕ} {K : Type*} [Field K] [CharZero K] (hn : 4 ≤ n)
    (G : Matrix (Axis n) (Axis n) K) (hs : G.IsSymm) (hd : ∀ r, G r r = 0)
    (htotal : (∑ r, ∑ s, G r s) = 0) :
    mappedGram (MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun e => 2 * G e.val.1 e.val.2)) = G := by
  let z := axisZero hn
  let o := axisOne hn
  let ev := MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun e : Edge n => 2 * G e.val.1 e.val.2)
  let H := mappedGram ev
  have hh : H.IsSymm := mappedGram_symm ev
  have hSym (a b : Axis n) : H a b - G a b = H b a - G b a := by
    rw [hh.apply a b, hs.apply a b]
  have hAway (a b : Axis n) (hab : a < b) (he : ¬ (a.val = 0 ∧ b.val = 1)) : H a b = G a b := by
    change ev (smallS n a b) / 2 = G a b
    rw [smallS_free hab he]
    simp only [ev, MvPolynomial.eval₂Hom_X']
    ring
  have hOff (a b : Axis n) (h₁ : ¬ (a = z ∧ b = o)) (h₂ : ¬ (a = o ∧ b = z)) :
      H a b = G a b := by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hAway a b hab (by simpa [z, o, axisZero, axisOne, Fin.ext_iff] using h₁)
    · rw [hd]
      exact mappedGram_diag ev a
    · have h := hAway b a hba (by simpa [z, o, axisZero, axisOne, Fin.ext_iff, and_comm] using h₂)
      exact sub_eq_zero.mp ((hSym a b).trans (sub_eq_zero.mpr h))
  have hDiff (a b : Axis n) :
      H a b - G a b = (H z o - G z o) * orderedPairMatrix (R := K) z o a b := by
    by_cases hp : (z,o) = (a,b) ∨ (z,o) = (b,a)
    · simp only [orderedPairMatrix, hp, ite_true, mul_one]
      rcases hp with h | h
      · cases Prod.mk.inj h with | intro h₁ h₂ => rw [← h₁, ← h₂]
      · cases Prod.mk.inj h with | intro h₁ h₂ => rw [← h₂, ← h₁, hSym o z]
    · have h₁ : ¬ (a = z ∧ b = o) := fun h => hp (Or.inl (Prod.ext h.1.symm h.2.symm))
      have h₂ : ¬ (a = o ∧ b = z) := fun h => hp (Or.inr (Prod.ext h.2.symm h.1.symm))
      rw [show orderedPairMatrix (R := K) z o a b = 0 from ite_eq_right hp, hOff a b h₁ h₂,
        sub_self, mul_zero]
  have hmatrix : H - G = (H z o - G z o) • orderedPairMatrix z o := by
    ext a b
    exact hDiff a b
  have hmass := congrArg (sumEntries (R := K) (σ := Axis n)) hmatrix
  rw [map_sub, LinearMap.map_smul, sumEntries_pair (axisZero_ne_one hn)] at hmass
  have hH : sumEntries H = 0 := mappedGram_total _ hn
  have hG : sumEntries G = 0 := htotal
  rw [hH, hG, sub_zero, smul_eq_mul, eq_comm, mul_eq_zero] at hmass
  have heq : H z o - G z o = 0 := hmass.resolve_right two_ne_zero
  rw [heq, zero_smul, sub_eq_zero] at hmatrix
  exact hmatrix

end
end PionProjection
