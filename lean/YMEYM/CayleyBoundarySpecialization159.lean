import YMEYM.FiniteGramRealization158
import YMEYM.ActualPeriodSecondCut155

set_option autoImplicit false
namespace YMEYM.CayleyBoundarySpecialization159
noncomputable section
open CayleyTrees CayleySoftRegular CayleyPairingSpecialization
open DiskKernelRows DiskPionWeightedLimit DiskActualPeriodSpecialization
variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module (LaurentSeries K) W]
variable (B : V →ₗ[K] V →ₗ[K] K)
variable (D : W →ₗ[LaurentSeries K] W →ₗ[LaurentSeries K] LaurentSeries K)
variable (k : ℕ → V) (q : ℕ → W)

/-- Pairing specialization permits the metric and its realization to change. -/
theorem mandelstam_specializes_of_pairings
    (hp : ∀ i j, Specializes (D (q i) (q j)) (B (k i) (k j)))
    (H : List ℕ) (n i j : ℕ) :
    Specializes
      (DiskSource.mandelstam D q (-(H.map q).sum) n i j)
      (DiskSource.mandelstam B k (-(H.map k).sum) n i j) := by
  have hpR (a : ℕ) : Specializes (D (q a) (-(H.map q).sum))
      (B (k a) (-(H.map k).sum)) := by
    have hh := specializes_neg (pairing_sum_specializes B D k q hp [a] H)
    simpa using hh
  have hpL (a : ℕ) : Specializes (D (-(H.map q).sum) (q a))
      (B (-(H.map k).sum) (k a)) := by
    have hh := specializes_neg (pairing_sum_specializes B D k q hp H [a])
    simpa using hh
  have hpP : Specializes (D (-(H.map q).sum) (-(H.map q).sum))
      (B (-(H.map k).sum) (-(H.map k).sum)) := by
    simpa using pairing_sum_specializes B D k q hp H H
  have hh : Specializes (1/2 : LaurentSeries K) (1/2 : K) := by
    simpa only [one_div] using specializes_inv DiskShiftFamily.specializes_two (by norm_num)
  unfold DiskSource.mandelstam
  apply specializes_mul DiskShiftFamily.specializes_two
  unfold DiskSource.endpointLegN
  by_cases hi : 1 ≤ i ∧ i ≤ n-2
  · by_cases hj : 1 ≤ j ∧ j ≤ n-2
    · simpa [hi,hj] using hp i j
    · by_cases hjp : j = n-1 ∨ j = n
      · simp only [hi,hj,hjp,ite_true,ite_false,map_smul,smul_eq_mul]
        exact specializes_mul hh (hpR i)
      · simp only [hi,hj,hjp,ite_false,map_zero]
        exact specializes_zero
  · by_cases hip : i = n-1 ∨ i = n
    · by_cases hj : 1 ≤ j ∧ j ≤ n-2
      · simp only [hi,hip,hj,ite_true,ite_false,map_smul,LinearMap.smul_apply,smul_eq_mul]
        exact specializes_mul hh (hpL j)
      · by_cases hjp : j = n-1 ∨ j = n
        · simp only [hi,hip,hj,hjp,ite_true,ite_false,map_smul,LinearMap.smul_apply,smul_eq_mul]
          exact specializes_mul hh (specializes_mul hh hpP)
        · simp only [hi,hip,hj,hjp,ite_true,ite_false,map_zero]
          exact specializes_zero
    · simp only [hi,hip,ite_false,map_zero,LinearMap.zero_apply]
      exact specializes_zero

/-- The actual polynomial-period contraction with actual lower Cayley
numerators specializes on the physical proper-odd-channel domain. -/
theorem weighted_actual_specializes
    (hp : ∀ i j, Specializes (D (q i) (q j)) (B (k i) (k j)))
    (n : ℕ)
    (hr : ∀ r ∈ columns n, ActualCayleyKK148.ProperOddSubwords B k r) :
    let s' := DiskSource.mandelstam D q (-((hardLabels n).map q).sum) n
    let s := DiskSource.mandelstam B k (-((hardLabels n).map k).sum) n
    Specializes
      (weightedLower n s' (actualPeriod (LaurentSeries K) n s')
        (fun r => CayleyTrees.numer D (r.map q)))
      (weightedLower n s (actualPeriod K n s)
        (fun r => CayleyTrees.numer B (r.map k))) := by
  dsimp only
  let s' := DiskSource.mandelstam D q (-((hardLabels n).map q).sum) n
  let s := DiskSource.mandelstam B k (-((hardLabels n).map k).sum) n
  have hs : ∀ i j, Specializes (s' i j) (s i j) :=
    mandelstam_specializes_of_pairings B D k q hp (hardLabels n) n
  have hc := DiskShiftFamily.diskSourceCanonical_specializes n s' s
    (actualPeriod (LaurentSeries K) n s') (actualPeriod K n s)
    (fun r => CayleyTrees.numer D (r.map q))
    (fun r => CayleyTrees.numer B (r.map k)) hs
    (fun r _ t _ => actual_period_specializes n s' s hs r t)
    (fun r hr' => ActualCayleyKK148.numerator_specializes_proper B D k q hp r (hr r hr'))
  change CayleySoftRegular.Specializes
    (2 * weightedLower n s' (actualPeriod (LaurentSeries K) n s')
      (fun r => CayleyTrees.numer D (r.map q)))
    (2 * weightedLower n s (actualPeriod K n s)
      (fun r => CayleyTrees.numer B (r.map k))) at hc
  have hh := specializes_mul (specializes_inv DiskShiftFamily.specializes_two (by norm_num)) hc
  simpa only [inv_mul_cancel_left₀ (by norm_num : (2 : LaurentSeries K) ≠ 0),
    inv_mul_cancel_left₀ (by norm_num : (2 : K) ≠ 0)] using hh

end
end YMEYM.CayleyBoundarySpecialization159
