import YMEYM.DiskAmputatedSine085
import YMEYM.DiskActualPeriodSpecialization

/-! Evaluate the proved actual-period polynomial before going to the
zero-root pion endpoint. The exact correction-current and cubic-boundary
pieces survive separately in the weighted source. -/
set_option autoImplicit false
namespace YMEYM.DiskActualPeriodBoundary085

noncomputable section
open MvPolynomial DiskKernelRows DiskPeriodPolynomialDegree
open DiskActualPeriodRepresentative DiskActualPeriodSpecialization
open DiskPionWeightedLimit DiskPionWeights

variable {K : Type*} [Field K] [CharZero K]

/-- Polynomial continuation of the corrected-current KLT contraction. -/
def correctionEntry (s : ℕ → ℕ → K) (β δ : List ℕ) : K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K)
    (fun ab : ℕ × ℕ => s ab.1 ab.2)
    (DiskCorrectionRepresentative.representative β δ)

/-- Polynomial continuation of the cubic endpoint boundary. -/
def boundaryEntry (n : ℕ) (s : ℕ → ℕ → K)
    (β δ : List ℕ) : K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K)
    (fun ab : ℕ × ℕ => s ab.1 ab.2)
    (DiskBoundaryRepresentative.representative (n - 1) β δ)

/-- On legal basis rows and columns, the uniquely continued actual BG
period is exactly the corrected-current polynomial minus its cubic boundary.
This equality is at any Mandelstam table, including a singular one. -/
theorem actual_period_correction_sub_boundary (n : ℕ) (hn : 4 ≤ n)
    (s : ℕ → ℕ → K) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n) :
    actualPeriod K n s β δ =
      correctionEntry s β δ - boundaryEntry n s β δ := by
  have h := representative_endpoint_unique n hn β δ hβ hδ
    (DiskActualPeriodRepresentative.representative n β δ)
    (representative_represents n hn β δ hβ hδ) s
  unfold DiskActualPeriodRepresentative.representative at h
  simp only [map_sub] at h
  exact h.symm

/-- The K1 contraction, retaining row/column orientation. -/
def weightedPeriod (n : ℕ) (s : ℕ → ℕ → K)
    (P : List ℕ → List ℕ → K) (N : List ℕ → K) : K :=
  ((columns n).map fun r => K1row n s r *
    ((columns n).map fun t => P r t * N t).sum).sum

theorem weighted_period_congr (n : ℕ) (s : ℕ → ℕ → K)
    (P Q : List ℕ → List ℕ → K) (N : List ℕ → K)
    (h : ∀ r ∈ columns n, ∀ t ∈ columns n, P r t = Q r t) :
    weightedPeriod n s P N = weightedPeriod n s Q N := by
  unfold weightedPeriod
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  apply congrArg (fun z : K => K1row n s r * z)
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [h r hr t ht]

theorem weighted_period_sub (n : ℕ) (s : ℕ → ℕ → K)
    (P Q : List ℕ → List ℕ → K) (N : List ℕ → K) :
    weightedPeriod n s (fun r t => P r t - Q r t) N =
      weightedPeriod n s P N - weightedPeriod n s Q N := by
  unfold weightedPeriod
  have hi (r : List ℕ) :
      ((columns n).map fun t => (P r t - Q r t) * N t).sum =
        ((columns n).map fun t => P r t * N t).sum -
        ((columns n).map fun t => Q r t * N t).sum := by
    simp only [sub_mul, CayleyShuffleSplits.sum_map_sub]
  simp only [hi, mul_sub, CayleyShuffleSplits.sum_map_sub]

/-- The actual canonical pion-weighted source is a cubic row plus an
explicit correction-current contraction minus an explicit cubic boundary.
The coefficients retain `H₃=2(K₃+K₁P₂/6)` and `C=N/2`. -/
theorem weighted_lower_actual_expanded (n : ℕ) (hn : 4 ≤ n)
    (s : ℕ → ℕ → K) (N : List ℕ → K) :
    weightedLower n s (actualPeriod K n s) N =
      ((columns n).map fun r => K3row n s r * N r).sum +
      (1/6 : K) * weightedPeriod n s (correctionEntry s) N -
      (1/6 : K) * weightedPeriod n s (boundaryEntry n s) N := by
  have hc : weightedPeriod n s (actualPeriod K n s) N =
      weightedPeriod n s
        (fun r t => correctionEntry s r t - boundaryEntry n s r t) N := by
    apply weighted_period_congr
    intro r hr t ht
    exact actual_period_correction_sub_boundary n hn s r t hr ht
  change ((columns n).map fun r => K3row n s r * N r).sum +
      (1/6 : K) * weightedPeriod n s (actualPeriod K n s) N = _
  rw [hc, weighted_period_sub]
  ring

/-- The exact remaining zero test after inserting the actual all-n period
at the constructed pion endpoint. No Ward cancellation is assumed. -/
theorem pion_endpoint_weighted_zero_iff (L : ℕ) (hL : 3 ≤ L)
    (i j : Fin L) :
    weightedLower (L+3) (sEndpoint L i j)
      (actualPeriod ℚ (L+3) (sEndpoint L i j)) (lower L i j) = 0 ↔
      ((columns (L+3)).map fun r =>
        K3row (L+3) (sEndpoint L i j) r * lower L i j r).sum +
        (1/6 : ℚ) * weightedPeriod (L+3) (sEndpoint L i j)
          (correctionEntry (sEndpoint L i j)) (lower L i j) -
        (1/6 : ℚ) * weightedPeriod (L+3) (sEndpoint L i j)
          (boundaryEntry (L+3) (sEndpoint L i j)) (lower L i j) = 0 := by
  rw [weighted_lower_actual_expanded (L+3) (by omega)]

/-- Full actual-disk source zero is equivalent to cancellation of the
explicit cubic, corrected-current, and boundary terms at the forced-zero
hard root. Neither correction nor boundary is dropped. -/
theorem pion_source_zero_iff_correction_boundary
    (L : ℕ) (hL : 3 ≤ L) (ho : L % 2 = 1)
    (i j : Fin L) (hij : i ≠ j) :
    CayleySoftRegular.Specializes
      (DiskSource.diskSource (CayleyConservingPath.metric i j)
        (DiskPionCommonPath.path L) CayleyConservingPath.parent (L+3)
        (actualPeriod (LaurentSeries ℚ) (L+3) (sPath L i j))) 0 ↔
      ((columns (L+3)).map fun r =>
        K3row (L+3) (sEndpoint L i j) r * lower L i j r).sum +
        (1/6 : ℚ) * weightedPeriod (L+3) (sEndpoint L i j)
          (correctionEntry (sEndpoint L i j)) (lower L i j) -
        (1/6 : ℚ) * weightedPeriod (L+3) (sEndpoint L i j)
          (boundaryEntry (L+3) (sEndpoint L i j)) (lower L i j) = 0 := by
  exact (pion_source_zero_iff_weighted L hL ho i j hij).trans
    (pion_endpoint_weighted_zero_iff L hL i j)

end
end YMEYM.DiskActualPeriodBoundary085
