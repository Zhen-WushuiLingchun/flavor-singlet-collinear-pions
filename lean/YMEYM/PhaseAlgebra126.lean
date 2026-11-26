import YMEYM.WeightedTelescope126

set_option autoImplicit false
namespace YMEYM.ActualBGFolded126
open TruncatedPhase095 Polynomial
variable {K : Type*} [Field K] [CharZero K]
noncomputable section

theorem folded_phase_step (L Q q : K) :
    S3 K (Q + q) * q3 K (L - Q - q) -
      S3 K Q * q3 K (L - Q) =
      S3 K q * q3 K (L - 2 * Q - q) := by
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  change X ^ 3 ∣ sPoly K (Q + q) * q3Poly K (L - Q - q) -
    sPoly K Q * q3Poly K (L - Q) -
    sPoly K q * q3Poly K (L - 2 * Q - q)
  unfold sPoly q3Poly
  ring_nf
  simp only [map_add, map_sub, map_mul, map_pow, map_neg]
  ring_nf
  have hc2 : (C (2 : K) : K[X]) = 2 := by
    exact map_ofNat (Polynomial.C : K →+* K[X]) 2
  have hhalf : (C (1 / 2 : K) : K[X]) * 2 = 1 := by
    rw [← hc2, ← map_mul]
    norm_num
  simp only [hc2, mul_assoc, hhalf, mul_one] at *
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  interval_cases i
  all_goals simp [Polynomial.coeff_X_pow_mul']
  all_goals ring

end
end YMEYM.ActualBGFolded126
