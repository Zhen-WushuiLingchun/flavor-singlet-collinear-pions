import YMEYM.Round8Conversion

namespace PionProjection.Conversion

theorem conversionIdentity : ConversionIdentityContract := by
  intro K _ _ V _ _ B Q P k e f hsym hPP hkk hQP hQk hkP
  have hPk : B P k = B k P := hsym P k
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hPP, hkk, hQk,
    hQP, hPk, add_zero, zero_add, neg_zero, zero_smul, zero_sub, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  field_simp
  all_goals ring_nf

#print axioms conversionIdentity

end PionProjection.Conversion
