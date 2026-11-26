import YMEYM.DoubleSoftContract

namespace PionProjection.DoubleSoft

/-- The shifted hard slots and the orbital derivative sum to zero, for the
same choice of root used in both directional derivatives. -/
theorem weighted_response_cancellation {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (kL kR p q : V) (DL DR : V →ₗ[K] K)
    (hL : B kL (p+q) ≠ 0) (hR : B kR (p+q) ≠ 0) :
    DL (p+q) * (B kL q / B kL (p+q)) + DR (p+q) * (B kR p / B kR (p+q))
      - (DR p + DL q) + (DL (angularDir B kL p q) / B kL (p+q)
        + DR (angularDir B kR q p) / B kR (p+q)) = 0 := by
  field_simp [hL,hR]
  simp only [angularDir,map_add,map_sub,map_smul,smul_eq_mul]
  ring

end PionProjection.DoubleSoft
