import YMEYM.ActualCutVectorSource202
import YMEYM.PhysicalSplitCutMass196
import YMEYM.PhysicalRightCutDomain206

/-!
The explicit actual Cayley cut vector has zero canonical disk source for the
literal equal-split 029 Mandelstam table on a physical conserved null domain.
-/
set_option autoImplicit false

namespace YMEYM.PhysicalCutVectorSource205

open CayleyTrees DiskKernelRows DiskPeriodBG
open PhysicalMassDictionary160 DiskSplitTable PhysicalSplitCutMass196
open ActualCutVectorSource202
open PhysicalRightCutDomain206

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The genuine 029 equal-split table annihilates the explicit 202
right-times-left actual Cayley cut vector. The full zero root follows from
physical conservation and the null parent through the 196 split table. -/
theorem physical_actual_cut_vector_source_zero
    (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V)
    (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (I : List ℕ) (hI2 : 2 ≤ I.length)
    (hsub : I.Subperm (hardLabels n))
    (ho : (I ++ [n - 1]).length % 2 = 1)
    (hsymm : ∀ v w, B v w = B w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (hPnull : B P P = 0)
    (hConserve : total ((1 :: hardLabels n).map k) + P = 0)
    (hprop : CayleyTrees.prop B (I.map k ++ [(1 / 2 : K) • P]) = 0)
    (hregular : DiskAmputatedSine085.ProperRegular
      (DiskSource.mandelstam B k P n) (I ++ [n - 1])) :
    diskSourceCanonical n (DiskSource.mandelstam B k P n)
      (DiskActualPeriodSpecialization.actualPeriod K n
        (DiskSource.mandelstam B k P n))
      (actualCutVector B (DiskSource.endpointLegN K k P n) n I) = 0 := by
  let leg := DiskSource.endpointLegN K k P n
  have hInd : I.Nodup := by
    obtain ⟨J, hJI, hJH⟩ := hsub
    exact hJI.nodup (hJH.nodup List.nodup_range')
  have haNot : n - 1 ∉ I := by
    intro hi
    have hh := List.mem_range'_1.mp (hsub.subset hi)
    omega
  have hHnd : (I ++ [n - 1]).Nodup := by
    simp only [List.nodup_append, hInd, List.nodup_singleton,
      true_and, List.mem_singleton]
    intro z hz y hy hzy
    subst y
    exact haNot (hzy ▸ hz)
  have hhard (i : ℕ) (hi : i ∈ I) : leg i = k i := by
    have hr := List.mem_range'_1.mp (hsub.subset hi)
    simp [leg, DiskSource.endpointLegN,
      show 1 ≤ i ∧ i ≤ n - 2 by constructor <;> omega]
  have hleft : leg (n - 1) = (1 / 2 : K) • P := by
    have hnot : ¬ (1 ≤ n - 1 ∧ n - 1 ≤ n - 2) := by omega
    change (if 1 ≤ n - 1 ∧ n - 1 ≤ n - 2 then k (n - 1)
      else if n - 1 = n - 1 ∨ n - 1 = n then (1 / 2 : K) • P else 0) = _
    rw [ite_eq_right hnot]
    simp
  have hmap : (I ++ [n - 1]).map leg =
      I.map k ++ [(1 / 2 : K) • P] := by
    simp only [List.map_append, List.map_singleton, hleft]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact hhard i hi
  have hnull : ∀ i ∈ I ++ [n - 1], B (leg i) (leg i) = 0 := by
    intro i hi
    rcases List.mem_append.mp hi with hiI | hiLast
    · rw [hhard i hiI]
      have hr := List.mem_range'_1.mp (hsub.subset hiI)
      exact hKnull i (by omega) (by omega)
    · have he := List.mem_singleton.mp hiLast
      subst i
      rw [hleft]
      simp [map_smul, LinearMap.smul_apply, smul_eq_mul, hPnull]
  have hpropLeg : CayleyTrees.prop B ((I ++ [n - 1]).map leg) = 0 := by
    rw [hmap]
    exact hprop
  have hfull : sA (DiskSource.mandelstam B k P n)
      (1 :: hardLabels n ++ [n - 1]) = 0 := by
    have hh := full_first_word_mass_zero B k P hsymm n hn4
      (1 / 2 : K) hKnull hPnull hConserve
    rwa [splitMandelstam_half B k P n hn4] at hh
  have hregLeg : DiskAmputatedSine085.ProperRegular
      (pairTable B leg) (I ++ [n - 1]) := hregular
  have hoddLeg : ∀ T : List V,
      T.Subperm ((I ++ [n - 1]).map leg) →
      3 ≤ T.length → T.length < (I ++ [n - 1]).length →
      T.length % 2 = 1 → CayleyTrees.prop B T ≠ 0 :=
    cayley_prop_ne_zero_of_proper_regular B leg (I ++ [n - 1])
      hsymm hnull hregLeg
  change diskSourceCanonical n (pairTable B leg)
    (DiskActualPeriodSpecialization.actualPeriod K n (pairTable B leg))
    (actualCutVector B leg n I) = 0
  exact actual_cut_vector_source_zero B leg n hn hn4 I hI2 hsub hsymm
    hHnd ho hnull hpropLeg hoddLeg hregLeg hfull

end
end YMEYM.PhysicalCutVectorSource205
