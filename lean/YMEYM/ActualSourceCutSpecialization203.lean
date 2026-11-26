import YMEYM.DiskActualPeriodSpecialization
import YMEYM.CayleyLaurentResidue

set_option autoImplicit false
namespace YMEYM.ActualSourceCutSpecialization203
noncomputable section
open CayleySoftRegular ChiralSoftRegular DiskKernelRows DiskActualPeriodSpecialization
variable {K : Type*} [Field K] [CharZero K]

/-- Exact linearity in the actual column argument, retaining the source factor 2. -/
theorem diskSourceCanonical_scale (n : ℕ) (s : ℕ → ℕ → K)
    (P : List ℕ → List ℕ → K) (C : List ℕ → K) (w : K) :
    w * diskSourceCanonical n s P C =
      diskSourceCanonical n s P (fun r => w * C r) := by
  unfold diskSourceCanonical
  simp only [show ∀ (a b : K), a * (w * b) = w * (a * b) from by intros; ring,
    List.sum_map_mul_left]
  ring

/-- A vanishing scaled simple-pole limit implies an actual power-series representative. -/
theorem regular_of_scaled_zero (N : LaurentSeries K) (U : PowerSeries K)
    (hU : PowerSeries.constantCoeff U ≠ 0)
    (h : CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) * N) 0) :
    ∃ A : PowerSeries K, N = inclusion A := by
  obtain ⟨⟨A, hN, hA⟩, _⟩ := CayleyLaurentResidue.residue_of_specializes N U 0 hU h
  have hz : PowerSeries.constantCoeff A = 0 := by simpa using hA
  obtain ⟨B, hB⟩ := PowerSeries.X_dvd_iff.mpr hz
  refine ⟨B, ?_⟩
  rw [hN, hB, map_mul, CayleyLaurentResidue.inclusion_X,
    ← mul_assoc, CayleyLaurentResidue.single_neg_one_mul_single_one, one_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal disk source using the actual polynomial period family on a momentum path. -/
def sourceAlong (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) : LaurentSeries K :=
  DiskSource.diskSource (metric G) (fun i => lift (q i)) (lift Q) n
    (actualPeriod (LaurentSeries K) n
      (DiskSource.mandelstam (metric G) (fun i => lift (q i)) (lift Q) n))

/-- Transfer a proved column cut limit to the actual period source.
This is an explicit assembly lemma; its column limit is not asserted here. -/
theorem scaled_source_specializes (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (w : LaurentSeries K) (C : List ℕ → K)
    (hC : ∀ r ∈ columns n,
      Specializes (w * DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n r) (C r)) :
    Specializes (w * sourceAlong G q Q n)
      (diskSourceCanonical n
        (DiskSource.mandelstam (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
        (actualPeriod K n
          (DiskSource.mandelstam (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)) C) := by
  unfold sourceAlong DiskSource.diskSource
  rw [diskSourceCanonical_scale]
  apply DiskShiftFamily.diskSourceCanonical_specializes
  · exact DiskShiftFamily.mandelstam_specializes G q Q n
  · intro r hr d hd
    exact actual_period_mandelstam_specializes G q Q n r d
  · exact hC

end
end YMEYM.ActualSourceCutSpecialization203
