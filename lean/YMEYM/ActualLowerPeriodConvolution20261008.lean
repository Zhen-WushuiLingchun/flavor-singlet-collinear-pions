import YMEYM.PeanoProductCoefficients20261008
import YMEYM.ActualPeriodRightCoefficients20261007
import YMEYM.LowerAtlasOrders20261008

/-! Genuine normalized lower periods, including dimension-zero endpoints.
Only multiplication of two already proved original-period expansions is used.
The displayed one-over-alpha expression is an algebraic radial model; equality
with an upper face or residue still requires the actual sewing theorem. -/
noncomputable section
namespace YMEYM.ActualLowerPeriodConvolution20261008
set_option autoImplicit false
open Filter Set
open scoped Topology
open YMEYM.WorldsheetPeanoIdentities20261005 YMEYM.PeanoProductCoefficients20261008
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007 YMEYM.ActualPeriodRightCoefficients20261007
open YMEYM.CornerDirectionalCoefficients20261005 YMEYM.LowerAtlasOrders20261008

theorem lower_dimensions_with_radial {e h : ℕ} (he : 0 < e) (hh : 0 < h) :
    (e - 1) + (h - 1) + 1 = e + h - 1 := by omega

theorem lower_dimensions_sum {e h : ℕ} (he : 0 < e) (hh : 0 < h) :
    (e - 1) + (h - 1) = e + h - 2 := by omega

theorem lower_normalization_mul {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (a : ℂ) (PE PT : ℂ) :
    (a ^ (e - 1) * PE) * (a ^ (h - 1) * PT) = a ^ (e + h - 2) * (PE * PT) := by
  rw [← lower_dimensions_sum he hh, pow_add]
  ring

theorem parent_radial_normalization {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (a : ℂ) (ha : a ≠ 0) (PE PT : ℂ) :
    a ^ (e + h - 1) * (PE * PT / a) =
      (a ^ (e - 1) * PE) * (a ^ (h - 1) * PT) := by
  rw [← lower_dimensions_with_radial he hh, pow_succ, pow_add]
  field_simp

/-- Full actual coefficient convolution; no first-order coefficient is discarded. -/
theorem actual_lower_product_hasRightCoefficients2 {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (sE : CommonParameter (e - 1)) (sT : CommonParameter (h - 1))
    (QE : Equiv.Perm (CommonPoint (e - 1))) (QT : Equiv.Perm (CommonPoint (h - 1)))
    (hE : sE ∈ convergenceCone (e - 1)) (hT : sT ∈ convergenceCone (h - 1)) :
    HasRightCoefficients2
      (fun a : ℝ => (a : ℂ) ^ (e + h - 2) *
        (actualPeriod ((a : ℂ) • sE) QE * actualPeriod ((a : ℂ) • sT) QT))
      (actualC0 sE QE * actualC0 sT QT)
      (actualC0 sE QE * actualC1 sT QT + actualC1 sE QE * actualC0 sT QT)
      (actualC0 sE QE * actualC2 sT QT + actualC1 sE QE * actualC1 sT QT +
        actualC2 sE QE * actualC0 sT QT) := by
  have hc := coefficients_mul _ _ _ _ _ _ _ _
    (actualPeriod_hasRightCoefficients2 sE QE hE) (actualPeriod_hasRightCoefficients2 sT QT hT)
  apply rightCoefficients_congr hc
  exact Eventually.of_forall (fun a => lower_normalization_mul he hh (a : ℂ) _ _)

/-- Parent alpha exponent equals the lower normalization after its single radial pole.
This is a theorem about the actual lower original integrals, not an upper sewing assumption. -/
theorem actual_parent_radial_product_hasRightCoefficients2 {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (sE : CommonParameter (e - 1)) (sT : CommonParameter (h - 1))
    (QE : Equiv.Perm (CommonPoint (e - 1))) (QT : Equiv.Perm (CommonPoint (h - 1)))
    (hE : sE ∈ convergenceCone (e - 1)) (hT : sT ∈ convergenceCone (h - 1)) :
    HasRightCoefficients2
      (fun a : ℝ => (a : ℂ) ^ (e + h - 1) *
        (actualPeriod ((a : ℂ) • sE) QE * actualPeriod ((a : ℂ) • sT) QT / (a : ℂ)))
      (actualC0 sE QE * actualC0 sT QT)
      (actualC0 sE QE * actualC1 sT QT + actualC1 sE QE * actualC0 sT QT)
      (actualC0 sE QE * actualC2 sT QT + actualC1 sE QE * actualC1 sT QT +
        actualC2 sE QE * actualC0 sT QT) := by
  have hc := coefficients_mul _ _ _ _ _ _ _ _
    (actualPeriod_hasRightCoefficients2 sE QE hE) (actualPeriod_hasRightCoefficients2 sT QT hT)
  apply rightCoefficients_congr hc
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (parent_radial_normalization he hh (a : ℂ)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt ha)) _ _).symm

/-- Shape-independent lower orders derived from the literal upper Hamilton interval.
The lower pair tables remain explicit; their dictionary and the upper face identity
must be supplied by the separate actual sewing development. -/
theorem fixed_cluster_parent_radial_coefficients {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (sE : CommonParameter (e - 1)) (sT : CommonParameter (h - 1))
    (hE : sE ∈ convergenceCone (e - 1)) (hT : sT ∈ convergenceCone (h - 1)) :
    let QE := fixedExternalOrder he hh k Q lo hi hlohi hmem
    let QT := fixedInternalOrder he hh k Q lo hi hlohi hmem
    HasRightCoefficients2
      (fun a : ℝ => (a : ℂ) ^ (e + h - 1) *
        (actualPeriod ((a : ℂ) • sE) QE * actualPeriod ((a : ℂ) • sT) QT / (a : ℂ)))
      (actualC0 sE QE * actualC0 sT QT)
      (actualC0 sE QE * actualC1 sT QT + actualC1 sE QE * actualC0 sT QT)
      (actualC0 sE QE * actualC2 sT QT + actualC1 sE QE * actualC1 sT QT +
        actualC2 sE QE * actualC0 sT QT) :=
  actual_parent_radial_product_hasRightCoefficients2 he hh sE sT _ _ hE hT

end YMEYM.ActualLowerPeriodConvolution20261008
