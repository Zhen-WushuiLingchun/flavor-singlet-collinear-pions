import YMEYM.DoubleSoftContract

namespace PionProjection.DoubleSoft
universe u v
noncomputable section

theorem a1 : A1Contract.{u,v} := by
  intro F _ V _ _ B kL kR k a b
  refine ⟨?_, ?_, ?_⟩
  · intro htwo hL hR
    unfold leading weightL weightR
    field_simp [htwo, hL, hR]
    simp only [softDen, map_sub, map_add]
    ring
  · simp [angularDir, map_smul, smul_eq_mul, mul_comm]
  · simp [angularDir]

private theorem collinear_den {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (k Q : V) (x y : F) (hQ : B Q Q = 0) :
    softDen B k (x • Q) (y • Q) = (x + y) * B k Q := by
  simp [softDen, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, hQ] <;> ring

theorem a2 : A2Contract.{u,v} := by
  intro F _ V _ _ B kL kR k Q x y
  refine ⟨collinear_den B k Q x y, ?_, ?_⟩
  · intro hQ hxy hL hR
    rw [leading, collinear_den B kL Q x y hQ, collinear_den B kR Q x y hQ]
    simp only [map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul, hQ, mul_zero, add_zero]
    have hsum :
        (x * B kL Q - y * B kL Q) / ((x + y) * B kL Q) +
          (y * B kR Q - x * B kR Q) / ((x + y) * B kR Q) = 0 := by
      field_simp [hxy, hL, hR] <;> ring
    rw [hsum, zero_div]
  · simp only [angularDir, map_smul, smul_eq_mul, smul_smul]
    rw [show x * B k Q * y = y * B k Q * x by ring, sub_self]

end
end PionProjection.DoubleSoft
