import YMEYM.HiddenZerosFrozen
import YMEYM.GramTableDeterminacy256
import YMEYM.PionProjectionRational

/-! Gram transport and uniqueness of the regular value for the frozen §5 objects. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM
open scoped BigOperators

universe u v

noncomputable section

theorem form_leg {K : Type*} [Field K] {r : ℕ}
    (s : Fin r → Fin r → K) (i j : Fin r) :
    form r s (leg K r i) (leg K r j) = s i j / 2 := by
  rw [form, leg, leg, Matrix.toBilin'_single]
  rfl

theorem sum_finRange_map {A : Type*} [AddCommMonoid A] {r : ℕ} (f : Fin r → A) :
    ((List.finRange r).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange r)]
  congr 1
  ext i
  simp

theorem src_eq_neg_sum_legs (K : Type*) [Field K] (r : ℕ) :
    src K r = -(vec K r (List.finRange r)).sum := by
  unfold vec
  rw [sum_finRange_map]
  ext d
  simp [src, leg, Pi.single_apply, Finset.sum_apply]

theorem tBlock_leg_eq_charge {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (s : Fin r → Fin r → K) (i : Fin r) :
    ChiralAction.tBlock (form r s) (src K r) [leg K r i] = charge r s i := by
  unfold ChiralAction.tBlock CayleyTrees.total charge
  rw [src_eq_neg_sum_legs]
  simp only [List.sum_singleton, map_neg, vec, sum_finRange_map, map_sum, form_leg]
  rw [← Finset.sum_div]
  ring

theorem regularValueUnique : RegularValueUniqueContract.{u, v} := by
  intro R _ _ K _ ev z a b ha hb
  obtain ⟨A, D, hD, hAz, ha⟩ := ha
  obtain ⟨C, E, hE, hCz, hb⟩ := hb
  have cross : E * A = D * C := by
    apply IsFractionRing.injective R (FractionRing R)
    simp only [map_mul]
    rw [← hAz, ← hCz]
    ring
  have h := congrArg ev cross
  simp only [map_mul] at h
  rw [← ha, ← hb] at h
  apply mul_left_cancel₀ (mul_ne_zero hD hE)
  linear_combination h

end
end PionProjection.HiddenZeros

