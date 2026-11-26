import YMEYM.CartesianMeasure20261005
import YMEYM.FiniteCornerMellin20261005

/-! The Mellin product measure and the atlas Lebesgue measure agree.
The earlier Mellin openCube is a product of Ioc intervals; the geometric
atlas uses Ioo intervals. Their boundaries are null, also in dimension zero.
No convergence or physical-density identity is introduced as an assumption. -/
noncomputable section
namespace YMEYM.CubeMeasureBridge20261005
open MeasureTheory Set
open scoped BigOperators ENNReal
open YMEYM.CartesianPartition20261005
open YMEYM.CartesianMeasure20261005

set_option autoImplicit false

theorem atlas_openCube_eq_pi (m : ℕ) :
    openCube m = Set.univ.pi (fun _ : Fin m => Ioo (0 : ℝ) 1) := by
  ext t
  simp [openCube, Set.mem_pi]

theorem cubes_ae_equal (m : ℕ) :
    (YMEYM.FiniteCornerMellin20261005.openCube : Set (Fin m → ℝ)) =ᵐ[volume]
      openCube m := by
  rw [atlas_openCube_eq_pi, volume_pi]
  exact Measure.pi_Ioo_ae_eq_pi_Ioc.symm

theorem cubeMeasure_eq_atlas_volume (m : ℕ) :
    (YMEYM.FiniteCornerMellin20261005.cubeMeasure : Measure (Fin m → ℝ)) =
      volume.restrict (openCube m) := by
  rw [YMEYM.FiniteCornerMellin20261005.cubeMeasure_eq_restrict, ← volume_pi]
  exact Measure.restrict_congr_set (cubes_ae_equal m)

theorem integral_cubeMeasure_eq (m : ℕ) (F : (Fin m → ℝ) → ℂ) :
    (∫ t, F t ∂YMEYM.FiniteCornerMellin20261005.cubeMeasure) =
      ∫ t in openCube m, F t := by
  rw [cubeMeasure_eq_atlas_volume]

theorem lintegral_cubeMeasure_eq (m : ℕ) (F : (Fin m → ℝ) → ℝ≥0∞) :
    (∫⁻ t, F t ∂YMEYM.FiniteCornerMellin20261005.cubeMeasure) =
      ∫⁻ t in openCube m, F t := by
  rw [cubeMeasure_eq_atlas_volume]

theorem integrable_cubeMeasure_iff (m : ℕ) (F : (Fin m → ℝ) → ℂ) :
    Integrable F YMEYM.FiniteCornerMellin20261005.cubeMeasure ↔
      IntegrableOn F (openCube m) := by
  rw [cubeMeasure_eq_atlas_volume]
  rfl

theorem finiteCornerIntegral_eq_atlas_integral (m : ℕ)
    (f : (Fin m → ℝ) → ℂ) (σ : Fin m → ℂ) :
    YMEYM.FiniteCornerMellin20261005.finiteCornerIntegral f σ =
      ∫ t in openCube m,
        YMEYM.FiniteCornerMellin20261005.powerWeight (fun i => σ i - 1) t * f t := by
  exact integral_cubeMeasure_eq m _

theorem chart_integral_cubeMeasure {m : ℕ} (S : AtlasShape m)
    (F : (Fin m → ℝ) → ℂ) :
    ∫ u in chartImage S, F u =
      ∫ t, atlasJacobian S t • F (atlasInterior S t)
        ∂YMEYM.FiniteCornerMellin20261005.cubeMeasure := by
  rw [integral_cubeMeasure_eq]
  exact chart_integral_change S F

theorem chamber_integral_cubeMeasure (m : ℕ) (F : (Fin m → ℝ) → ℂ)
    (hF : IntegrableOn F (orderedInteriorDomain m)) :
    ∫ u in orderedInteriorDomain m, F u =
      ∑ S : AtlasShape m, ∫ t, atlasJacobian S t • F (atlasInterior S t)
        ∂YMEYM.FiniteCornerMellin20261005.cubeMeasure := by
  simp_rw [integral_cubeMeasure_eq]
  exact chamber_integral_change m F hF

theorem chamber_integrable_cubeMeasure_iff (m : ℕ) (F : (Fin m → ℝ) → ℂ) :
    IntegrableOn F (orderedInteriorDomain m) ↔
      ∀ S : AtlasShape m, Integrable
        (fun t => atlasJacobian S t • F (atlasInterior S t))
        YMEYM.FiniteCornerMellin20261005.cubeMeasure := by
  simp_rw [integrable_cubeMeasure_iff]
  exact chamber_integrable_iff m F

end YMEYM.CubeMeasureBridge20261005
end
