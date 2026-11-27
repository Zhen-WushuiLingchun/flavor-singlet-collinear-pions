import YMEYM.Round8Batch3

/-! Cayley parity and the elementary phase and channel identities. -/
set_option autoImplicit false

namespace PionProjection
noncomputable section

open YMEYM

theorem OddZero.cayleyOddContract : OddZero.CayleyOddContract := by
  intro K _ V _ _ B ks h
  apply CayleyTrees.numer_of_even
  simp only [List.length_dropLast]
  omega

theorem CutPhase.cutPhaseContract : CutPhase.CutPhaseContract := by
  intro K _ nL nR hL hR hn
  have hh : nL / 2 + nR / 2 = (nL + nR - 2) / 2 + 1 := by omega
  rw [← pow_add, hh, pow_succ]
  ring

theorem HalfParent.halfDivisorContract : HalfParent.HalfDivisorContract := by
  intro K _ _ V _ _ B KI KJ P hS hPP hC
  have hJ : KJ = -(KI + P) := by
    calc
      KJ = KJ - (KI + KJ + P) := by rw [hC, sub_zero]
      _ = -(KI + P) := by abel
  have hQ : B KJ P = -(B KI P) := by rw [hJ]; simp [hPP]
  have hS' : B P KI = B KI P := hS P KI
  have hJJ : B KJ KJ = B KI KI + 2 * B KI P := by
    rw [hJ]
    simp only [map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply, hPP, hS', add_zero]
    ring
  have halfSquare (x : V) : B (x + (2 : K)⁻¹ • P) (x + (2 : K)⁻¹ • P) = B x x + B x P := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hPP, mul_zero, add_zero, hS P x]
    field_simp
    ring
  refine ⟨?_, halfSquare KI, ?_, ?_⟩
  · rw [halfSquare, hJJ]
    field_simp
    ring
  · rw [halfSquare, halfSquare, hJJ, hQ]
    ring
  · rw [hQ, neg_neg]

theorem PlanarTrees.sameChannelContract : PlanarTrees.SameChannelContract := by
  intro K _ V _ _ B KI KJ ka kb hab hc
  subst kb
  have h : KJ + ka = -(KI + ka) := by
    calc
      KJ + ka = KJ + ka - (KI + KJ + ka + ka) := by rw [hc, sub_zero]
      _ = -(KI + ka) := by abel
  have h' : B (KJ + ka) (KJ + ka) = B (KI + ka) (KI + ka) := by
    rw [h]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  exact ⟨rfl, h', h'⟩

end
end PionProjection
