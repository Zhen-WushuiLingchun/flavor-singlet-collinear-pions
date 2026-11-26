import AlgebraAppendicesFrozen
import FiniteEdges
import Mathlib.Tactic

set_option autoImplicit false
universe u

namespace PionProjection.LinearContact

open scoped BigOperators
open FiniteEdges

private theorem edge_pair_sum {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (c : ι → ι → K) (a b : ι) : ∑ x, ∑ y, c x y * edge a b x y = c a b + c b a := by
  simp only [edge, mul_add, ← mul_assoc, Finset.sum_add_distrib, indicator_sum]

private theorem four_point_test {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {coef : Fin n → Fin n → K} (hsymm : ∀ a b, coef a b = coef b a)
    (hvan : ∀ (s : Fin n → Fin n → K) (Q : Finset (Fin n)), Q.card = 4 → Massless n s →
      (∀ a b, (a ∉ Q ∨ b ∉ Q) → s a b = 0) → ∑ a, ∑ b, coef a b * s a b = 0)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    coef a b + coef c d = coef a c + coef b d := by
  let Q : Finset (Fin n) := {a,b,c,d}
  have hQ : Q.card = 4 := by simp [Q, hab, hac, had, hbc, hbd, hcd]
  let s x y : K := edge a b x y + edge c d x y - edge a c x y - edge b d x y
  have hreg : Massless n s := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [s, edge_symm a b x y, edge_symm c d x y, edge_symm a c x y, edge_symm b d x y]
    · intro x
      simp [s, edge_diag hab, edge_diag hcd, edge_diag hac, edge_diag hbd]
    · intro x
      simp only [s, Finset.sum_add_distrib, Finset.sum_sub_distrib, edge_sum]
      ring
  have hsupport : ∀ x y, (x ∉ Q ∨ y ∉ Q) → s x y = 0 := by
    intro x y h
    rcases h with hx | hy
    · simp [Q] at hx
      simp [s, edge, indicator, hx]
    · simp [Q] at hy
      simp [s, edge, indicator, hy]
  have hv := hvan s Q hQ hreg hsupport
  simp only [s, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, edge_pair_sum] at hv
  rw [hsymm b a, hsymm d c, hsymm c a, hsymm d b] at hv
  linear_combination hv / 2

theorem linear_contact : LinearContactContract := by
  intro K _ _ n coef hn hsymm hvan
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  let G x y := coef a x + coef a y - coef x y
  have hGsym (x y : Fin n) : G x y = G y x := by simp [G, hsymm y x, add_comm (coef a x)]
  have hGlateral (x y z : Fin n) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : G x y = G x z := by
    dsimp [G]
    have h := four_point_test hsymm hvan hay haz hax hyz hxy.symm hxz.symm
    rw [hsymm z x, hsymm y x] at h
    linear_combination h
  have hGb (x : Fin n) (hax : a ≠ x) (hbx : b ≠ x) : G b x = G b c := by
    by_cases h : x = c
    · rw [h]
    exact hGlateral b x c hab hax hac hbx hbc h
  have hG (x y : Fin n) (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) : G x y = G b c := by
    by_cases hxb : x = b
    · subst x
      exact hGb y hay hxy
    by_cases hyb : y = b
    · subst y
      exact (hGsym x b).trans (hGb x hax (Ne.symm hxb))
    exact (hGlateral x y b hax hay hab hxy hxb hyb).trans
      ((hGsym x b).trans (hGb x hax (Ne.symm hxb)))
  let uA := G b c / 2
  let u x := if x = a then uA else coef a x - uA
  have hu (x y : Fin n) (hxy : x ≠ y) : coef x y = u x + u y := by
    by_cases hxa : x = a
    · subst x
      simp [u, hxy.symm]
    by_cases hya : y = a
    · subst y
      simp [u, hxa, hsymm x a]
    have h := hG x y (Ne.symm hxa) (Ne.symm hya) hxy
    simp only [u, ite_eq_right hxa, ite_eq_right hya, uA]
    dsimp [G] at h ⊢
    linear_combination -h
  refine ⟨⟨u, hu⟩, ?_⟩
  intro s ⟨hsym, hdiag, hrow⟩
  have hcol (b : Fin n) : ∑ a, s a b = 0 := by simpa only [fun a => hsym a b] using hrow b
  calc
    ∑ x, ∑ y, coef x y * s x y = ∑ x, ∑ y, (u x + u y) * s x y := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : x = y
      · subst y
        simp [hdiag]
      rw [hu x y h]
    _ = (∑ x, u x * ∑ y, s x y) + (∑ y, u y * ∑ x, s x y) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun x y => u y * s x y)]
    _ = 0 := by simp [hrow, hcol]

end PionProjection.LinearContact
