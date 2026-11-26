import YMEYM.GlobalFaceSewing20261008
import YMEYM.ActualLowerPeriodConvolution20261008

/-! Coefficients of the genuine original fixed-cluster face sum. The exact
integrated sewing on a nontrivial common positive-alpha interval transports
already proved actual lower-period coefficients. No residue is an input. -/
noncomputable section
namespace YMEYM.ActualFaceProductCoefficients20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open Filter Set
open scoped Topology
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.WorldsheetPeanoIdentities20261005 YMEYM.CornerDirectionalCoefficients20261005
open YMEYM.LowerAtlasOrders20261008 YMEYM.LowerPairTables20261008 YMEYM.LowerPairDomains20261008
open YMEYM.GlobalFaceSewing20261008 YMEYM.ActualLowerPeriodConvolution20261008

/-- Only the original frozen face sum is normalized; its integrand is unchanged. -/
def normalizedActualFaceLine {e h : ℕ} (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (s : CommonParameter (e + h - 1)) (a : ℝ) : ℂ :=
  (a : ℂ) ^ (e + h - 2) * fixedClusterFaceSum (e := e) (h := h) k ((a : ℂ) • s) Q

/-- The actual integrated face identity gives an eventual equality at positive alpha. -/
theorem normalizedActualFaceLine_eventually_eq_lower_product {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (s : CommonParameter (e + h - 1)) (hcut : fixedSigma he hh k s = 0)
    (hpositive : actualRemainingMellinPositive k s) :
    normalizedActualFaceLine k Q s =ᶠ[𝓝[>] (0 : ℝ)]
      (fun a : ℝ => (a : ℂ) ^ (e + h - 2) *
        (actualPeriod ((a : ℂ) • externalTableMap he hh k s)
          (fixedExternalOrder he hh k Q lo hi hlohi hmem) *
         actualPeriod ((a : ℂ) • internalTableMap he hh k s)
          (fixedInternalOrder he hh k Q lo hi hlohi hmem))) := by
  obtain ⟨ε, hε, hsew⟩ := normalized_fixed_cluster_face_sum_positive_ray he hh k Q lo hi hlohi hmem s hcut hpositive
  have hnear : ∀ᶠ a : ℝ in 𝓝[>] 0, a < ε :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hε)
  filter_upwards [hnear, self_mem_nhdsWithin] with a ha hapos
  exact (hsew a hapos ha).trans (lower_normalization_mul he hh (a : ℂ) _ _)

/-- Full convolution of the original lower coefficients of this same actual face function.
The weight-two coefficient retains the first-order product. -/
theorem fixed_cluster_actual_face_hasRightCoefficients2 {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (s : CommonParameter (e + h - 1)) (hcut : fixedSigma he hh k s = 0)
    (hpositive : actualRemainingMellinPositive k s) :
    let sE := externalTableMap he hh k s
    let sT := internalTableMap he hh k s
    let QE := fixedExternalOrder he hh k Q lo hi hlohi hmem
    let QT := fixedInternalOrder he hh k Q lo hi hlohi hmem
    HasRightCoefficients2 (normalizedActualFaceLine k Q s)
      (actualC0 sE QE * actualC0 sT QT)
      (actualC0 sE QE * actualC1 sT QT + actualC1 sE QE * actualC0 sT QT)
      (actualC0 sE QE * actualC2 sT QT + actualC1 sE QE * actualC1 sT QT +
        actualC2 sE QE * actualC0 sT QT) := by
  have hc := (actualRemainingMellin_iff_lower_cones he hh k s hcut).mp hpositive
  exact rightCoefficients_congr
    (actual_lower_product_hasRightCoefficients2 he hh _ _ _ _ hc.1 hc.2)
    (normalizedActualFaceLine_eventually_eq_lower_product he hh k Q lo hi hlohi hmem s hcut hpositive).symm

/-- Equivalent true lower-cone formulation; no parent full convergence cone is used. -/
theorem fixed_cluster_actual_face_hasRightCoefficients2_of_lower_cones {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (Q : Equiv.Perm (CommonPoint (e + h - 1)))
    (lo hi : CommonPoint (e + h - 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ fixedCluster he hh k ↔ lo ≤ j ∧ j ≤ hi)
    (s : CommonParameter (e + h - 1)) (hcut : fixedSigma he hh k s = 0)
    (hE : externalTableMap he hh k s ∈ convergenceCone (e - 1))
    (hT : internalTableMap he hh k s ∈ convergenceCone (h - 1)) :
    let sE := externalTableMap he hh k s
    let sT := internalTableMap he hh k s
    let QE := fixedExternalOrder he hh k Q lo hi hlohi hmem
    let QT := fixedInternalOrder he hh k Q lo hi hlohi hmem
    HasRightCoefficients2 (normalizedActualFaceLine k Q s)
      (actualC0 sE QE * actualC0 sT QT)
      (actualC0 sE QE * actualC1 sT QT + actualC1 sE QE * actualC0 sT QT)
      (actualC0 sE QE * actualC2 sT QT + actualC1 sE QE * actualC1 sT QT +
        actualC2 sE QE * actualC0 sT QT) :=
  fixed_cluster_actual_face_hasRightCoefficients2 he hh k Q lo hi hlohi hmem s hcut
    ((actualRemainingMellin_iff_lower_cones he hh k s hcut).mpr ⟨hE, hT⟩)

/-- Uniqueness uses the same nontrivial positive-real-alpha filter for all three nested limits. -/
theorem rightCoefficients_unique {f : ℝ → ℂ} {c0 c1 c2 d0 d1 d2 : ℂ}
    (hc : HasRightCoefficients2 f c0 c1 c2) (hd : HasRightCoefficients2 f d0 d1 d2) :
    c0 = d0 ∧ c1 = d1 ∧ c2 = d2 := by
  have h0 : c0 = d0 := tendsto_nhds_unique hc.1 hd.1
  have h1 : c1 = d1 := by
    rw [← h0] at hd
    exact tendsto_nhds_unique hc.2.1 hd.2.1
  have h2 : c2 = d2 := by
    rw [← h0, ← h1] at hd
    exact tendsto_nhds_unique hc.2.2 hd.2.2
  exact ⟨h0, h1, h2⟩

end YMEYM.ActualFaceProductCoefficients20261008
end