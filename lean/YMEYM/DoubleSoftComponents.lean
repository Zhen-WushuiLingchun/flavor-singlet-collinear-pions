import YMEYM.DoubleSoftContract

namespace PionProjection.DoubleSoft
universe u v
open scoped BigOperators Matrix

theorem a1Components : A1ComponentsContract.{u,v} := by
  intro K _ ι _ _ G k a b hG
  classical
  have recover (w : ι → K) (i : ι) :
      (∑ j, G⁻¹ i j * G.mulVec w j) = w i := by
    change (G⁻¹ *ᵥ (G *ᵥ w)) i = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, smul_eq_mul, angularDir, Matrix.toBilin'_apply', dotProduct]
  rw [← recover b i, ← recover a i]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  · apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring

end PionProjection.DoubleSoft
