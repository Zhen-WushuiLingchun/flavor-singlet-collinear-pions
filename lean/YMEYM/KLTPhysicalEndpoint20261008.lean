import YMEYM.KLTHalfFullContinuation20261008
import YMEYM.PhysicalEndpointPairAdapter20261008

/-! Exact final identification with the actual equal-split DiskSource table.
Only physical nullness, symmetry and conservation remain; no finite table
agreement, regular channel, residue or desired comparison hypothesis is left. -/
noncomputable section
namespace YMEYM.KLTPhysicalEndpoint20261008
set_option autoImplicit false
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.FinitePairQuotient20261008
open YMEYM.KLTPolynomialContinuation20261008 YMEYM.KLTFiniteSupport20261008
open YMEYM.KLTHalfFullContinuation20261008 YMEYM.PhysicalEndpointPairAdapter20261008
open YMEYM.DiskKernelRows
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem half_actual_KLT_equal_split_endpoint {m : ℕ} (hm : 0 < m)
    (B : LinearMap.BilinForm ℂ V) (hB : ∀ x y, B x y = B y x)
    (hard : ℕ → V) (P : V)
    (hHard : ∀ i, 1 ≤ i → i ≤ m+1 → B (hard i) (hard i) = 0)
    (hP : B P P = 0) (hconservation : (∑ i ∈ Finset.Icc 1 (m+1), hard i) + P = 0)
    (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) :
    4 * MvPolynomial.eval (fun ab : FreePair m => endpointParameter B hard P ab.val)
        (continuedPolynomial m β δ) =
      riemannZeta 2 * YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3)
        (YMEYM.DiskSource.mandelstam B hard P (m+3)) β δ := by
  exact half_KLT_continued_paper_full_endpoint hm β δ hβ hδ _
    (endpointParameter_total_zero B hB hard P hHard hP hconservation) _
    (fullMandelstam_endpoint_agreeOn B hB hard P hHard hP)

theorem full_actual_KLT_equal_split_endpoint {m : ℕ} (hm : 0 < m)
    (B : LinearMap.BilinForm ℂ V) (hB : ∀ x y, B x y = B y x)
    (hard : ℕ → V) (P : V)
    (hHard : ∀ i, 1 ≤ i → i ≤ m+1 → B (hard i) (hard i) = 0)
    (hP : B P P = 0) (hconservation : (∑ i ∈ Finset.Icc 1 (m+1), hard i) + P = 0)
    (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) :
    MvPolynomial.eval (fun ab : FreePair m => ((2:ℂ) • endpointParameter B hard P) ab.val)
        (continuedPolynomial m β δ) =
      riemannZeta 2 * YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3)
        (YMEYM.DiskSource.mandelstam B hard P (m+3)) β δ := by
  exact actualKLT_continued_finite_table_endpoint hm β δ hβ hδ _
    (fullEndpointParameter_total_zero B hB hard P hHard hP hconservation) _
    (fullMandelstam_endpoint_agreeOn B hB hard P hHard hP)

/-- a=2lambda gives the same weight-two contribution in half/full coordinates. -/
theorem actual_KLT_equal_split_alpha_dictionary {m : ℕ} (hm : 0 < m)
    (B : LinearMap.BilinForm ℂ V) (hB : ∀ x y, B x y = B y x)
    (hard : ℕ → V) (P : V)
    (hHard : ∀ i, 1 ≤ i → i ≤ m+1 → B (hard i) (hard i) = 0)
    (hP : B P P = 0) (hconservation : (∑ i ∈ Finset.Icc 1 (m+1), hard i) + P = 0)
    (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) (lambda : ℂ) :
    (2*lambda)^2 * MvPolynomial.eval
        (fun ab : FreePair m => endpointParameter B hard P ab.val)
        (continuedPolynomial m β δ) =
      lambda^2 * (riemannZeta 2 * YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3)
        (YMEYM.DiskSource.mandelstam B hard P (m+3)) β δ) := by
  rw [← half_actual_KLT_equal_split_endpoint hm B hB hard P hHard hP hconservation β δ hβ hδ]
  ring

end YMEYM.KLTPhysicalEndpoint20261008
