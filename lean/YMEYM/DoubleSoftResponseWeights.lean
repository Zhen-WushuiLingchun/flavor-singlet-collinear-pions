import YMEYM.DoubleSoftResponseGeometry

/-! The regular normalized weights and their leading values. -/

set_option autoImplicit false

namespace PionProjection.DoubleSoft
noncomputable section
open YMEYM CayleyTwoJet ChiralSoftRegular CayleyCollinearInterpolation CayleyCollinearDomain

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem lift_add' (x y : ι → PowerSeries K) : lift (x + y) = lift x + lift y := by
  funext i
  exact map_add inclusion (x i) (y i)

private theorem seriesMetric_cQ_cQ (G : Matrix ι ι K) (p q : ι → K) :
    seriesMetric G (cQ p) (cQ q) = PowerSeries.C (Matrix.toBilin' G p q) := by
  simp [seriesMetric, cQ, Matrix.toBilin'_apply]

private theorem metric_hard_parent (G : Matrix ι ι K) (k : ι → PowerSeries K) (p : ι → K) :
    metric G (lift k) (lift (parent p)) = inclusion (PowerSeries.X * seriesMetric G k (cQ p)) := by
  rw [metric_lift, parent_eq_smul, map_smul, smul_eq_mul]

private theorem metric_soft_pair (G : Matrix ι ι K) (p q : ι → K) :
    metric G (lift (parent p)) (lift (parent q)) =
      inclusion (PowerSeries.X ^ 2 * PowerSeries.C (Matrix.toBilin' G p q)) := by
  simp only [metric_lift, parent_eq_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    seriesMetric_cQ_cQ]
  congr 1
  ring

private def normalizedSoftDen (G : Matrix ι ι K) (k : ι → PowerSeries K) (p q : ι → K) :
    PowerSeries K :=
  seriesMetric G k (cQ (p + q)) + PowerSeries.X * PowerSeries.C (Matrix.toBilin' G p q)

private theorem softDen_normalized (G : Matrix ι ι K) (k : ι → PowerSeries K) (p q : ι → K) :
    softDen (metric G) (lift k) (lift (parent p)) (lift (parent q)) =
      inclusion (PowerSeries.X * normalizedSoftDen G k p q) := by
  rw [softDen, ← lift_add', ← parent_add_eq, metric_hard_parent, metric_soft_pair, ← map_add]
  congr 1
  unfold normalizedSoftDen
  ring

private theorem softDen_constant (G : Matrix ι ι K) (k : ι → PowerSeries K) (p q : ι → K) :
    PowerSeries.constantCoeff (normalizedSoftDen G k p q) = Matrix.toBilin' G (atZero k) (p + q) := by
  simp [normalizedSoftDen, metric_zero, atZero_cQ]

theorem normalized_weight_jet (G : Matrix ι ι K) (k : ι → PowerSeries K) (p q v : ι → K)
    (h : Matrix.toBilin' G (atZero k) (p + q) ≠ 0) :
    ∃ δ : K, Jet (metric G (lift k) (lift (parent v)) /
      softDen (metric G) (lift k) (lift (parent p)) (lift (parent q)))
      (Matrix.toBilin' G (atZero k) v / Matrix.toBilin' G (atZero k) (p + q)) δ := by
  let d := normalizedSoftDen G k p q
  let n := seriesMetric G k (cQ v)
  have hX : inclusion (PowerSeries.X : PowerSeries K) ≠ 0 := by
    intro hx
    apply PowerSeries.X_ne_zero (R := K)
    exact inclusion_injective (by simpa only [map_zero] using hx)
  have hw : metric G (lift k) (lift (parent v)) /
      softDen (metric G) (lift k) (lift (parent p)) (lift (parent q)) = inclusion n / inclusion d := by
    rw [metric_hard_parent, softDen_normalized, map_mul, map_mul]
    exact mul_div_mul_left _ _ hX
  have hd : PowerSeries.constantCoeff d ≠ 0 := by
    rwa [softDen_constant]
  have hj := (jet_series n).mul ((jet_series d).inv hd)
  refine ⟨PowerSeries.coeff 1 n * (PowerSeries.constantCoeff d)⁻¹ +
    -(PowerSeries.coeff 1 d * (PowerSeries.constantCoeff d)⁻¹ * (PowerSeries.constantCoeff d)⁻¹) *
      PowerSeries.constantCoeff n, ?_⟩
  have hn : PowerSeries.constantCoeff n = Matrix.toBilin' G (atZero k) v := by
    exact (metric_zero G k (cQ v)).trans (congrArg (Matrix.toBilin' G (atZero k)) (atZero_cQ v))
  rw [hw, div_eq_mul_inv, ← hn, ← softDen_constant]
  simpa only [div_eq_mul_inv] using hj

end
end PionProjection.DoubleSoft
