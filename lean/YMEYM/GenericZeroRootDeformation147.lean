import YMEYM.ActualPeriodCutPath146

/-!
Every point of the exact whole-word zero-mass hyperplane admits one formal
affine deformation with all strictly shorter channels regular over Laurent
series. The same rational direction works for every proper channel, including
channels that vanish at the endpoint.
-/

set_option autoImplicit false

namespace YMEYM.GenericZeroRootDeformation147

open DiskPeriodBG DiskLeadingInsertion DiskAmputatedSine085
open ChiralSoftRegular DiskActualPeriodSpecialization BGRightCut140
open ActualPeriodCutPath146

variable {K : Type*} [Field K]

/-- The linear coefficient of the actual `sA` along the 146 affine path. -/
theorem mass_affine_coeff_one (s t : ℕ → ℕ → K) (U : List ℕ) :
    PowerSeries.coeff 1
      (PowerSeries.C (sA s U) + PowerSeries.X * PowerSeries.C (sA t U)) =
        sA t U := by
  simp

/-- A nonzero direction mass prevents the corresponding Laurent mass from
vanishing, regardless of its endpoint value. -/
theorem mass_affine_ne_zero (s t : ℕ → ℕ → K) (U : List ℕ)
    (ht : sA t U ≠ 0) :
    sA (laurentTable (affineTable s t)) U ≠ 0 := by
  intro hz
  rw [mass_affine] at hz
  have hseries :
      PowerSeries.C (sA s U) + PowerSeries.X * PowerSeries.C (sA t U) = 0 := by
    have hi : Function.Injective (inclusion : PowerSeries K →+* LaurentSeries K) :=
      HahnSeries.ofPowerSeries_injective
    exact hi (by simpa using hz)
  have hcoeff := congrArg (PowerSeries.coeff (R := K) 1) hseries
  rw [mass_affine_coeff_one] at hcoeff
  simp only [map_zero] at hcoeff
  exact ht hcoeff

/-- One direction regular on all proper channels gives simultaneous Laurent
regularity along the affine path, with no regularity condition at the endpoint. -/
theorem proper_regular_affine (s t : ℕ → ℕ → K) (A : List ℕ)
    (ht : ProperRegular t A) :
    ProperRegular (laurentTable (affineTable s t)) A := by
  intro U hU hlt W hW hW2
  exact mass_affine_ne_zero s t W (ht U hU hlt W hW hW2)

variable [CharZero K]

/-- The 135 rational zero-root direction stays regular in every proper
channel after the characteristic-zero embedding into `K`. -/
theorem rational_direction_map (A : List ℕ) (hA : A.Nodup)
    (hA2 : 2 ≤ A.length) :
    ∃ t : ℕ → ℕ → K, ProperRegular t A ∧ sA t A = 0 := by
  obtain ⟨r, hr, hroot⟩ :=
    ProperZeroRootDomain135.proper_regular_zero_root_exists A hA hA2
  let t := DiskPeriodFunctorial.mapTable (algebraMap ℚ K) r
  refine ⟨t, ?_, ?_⟩
  · intro U hU hlt W hW hW2
    change sA (DiskPeriodFunctorial.mapTable _ r) W ≠ 0
    rw [DiskPeriodFunctorial.sA_map]
    exact (map_ne_zero (algebraMap ℚ K)).mpr (hr U hU hlt W hW hW2)
  · change sA (DiskPeriodFunctorial.mapTable _ r) A = 0
    rw [DiskPeriodFunctorial.sA_map, hroot, map_zero]

/-- Explicit common affine path from an arbitrary zero-root endpoint. The
rational witness comes from 135, and the displayed equality fixes every
power-series table entry to `C s₀ᵢⱼ + X * C tᵢⱼ`. -/
theorem zero_root_affine_path_exists (s₀ : ℕ → ℕ → K) (A : List ℕ)
    (hA : A.Nodup) (hA2 : 2 ≤ A.length) (hroot : sA s₀ A = 0) :
    ∃ t : ℕ → ℕ → K, ∃ p : ℕ → ℕ → PowerSeries K,
      ProperRegular t A ∧ sA t A = 0 ∧ p = affineTable s₀ t ∧
      endpointTable p = s₀ ∧ sA (laurentTable p) A = 0 ∧
      ProperRegular (laurentTable p) A := by
  obtain ⟨t, htregular, htroot⟩ := rational_direction_map (K := K) A hA hA2
  refine ⟨t, affineTable s₀ t, htregular, htroot, rfl,
    endpoint_affine s₀ t, ?_, proper_regular_affine s₀ t A htregular⟩
  rw [mass_affine, hroot, htroot]
  simp

/-- Every zero-root endpoint, including an endpoint with multiple zero
proper-channel masses, has a simultaneous proper-regular Laurent path. -/
theorem proper_regular_path_exists (s₀ : ℕ → ℕ → K) (A : List ℕ)
    (hA : A.Nodup) (hA2 : 2 ≤ A.length) (hroot : sA s₀ A = 0) :
    ∃ p : ℕ → ℕ → PowerSeries K,
      endpointTable p = s₀ ∧ sA (laurentTable p) A = 0 ∧
      ProperRegular (laurentTable p) A := by
  obtain ⟨_, p, _, _, _, hp, hrootp, hrp⟩ :=
    zero_root_affine_path_exists s₀ A hA hA2 hroot
  exact ⟨p, hp, hrootp, hrp⟩

end YMEYM.GenericZeroRootDeformation147
