import YMEYM.DiskPionLeading

/-! Period limits through an explicit limit matrix or a supplied polynomial family.
No totalized endpoint BG value is selected as the physical representative. -/
set_option autoImplicit false
namespace YMEYM.DiskPionPeriodLimit
noncomputable section
open CayleyTrees CayleyConservingPath DiskPionCommonPath DiskPionWeightedLimit DiskPionWeights DiskKernelRows

theorem source_limit (L : ℕ) (hL : 3≤L) (ho : L%2=1) (i j : Fin L) (hij : i≠j)
    (period : List ℕ → List ℕ → LaurentSeries ℚ) (Q2 : List ℕ → List ℕ → ℚ)
    (hQ : ∀ r ∈ columns (L+3), ∀ t ∈ columns (L+3),
      CayleySoftRegular.Specializes (period r t) (Q2 r t)) :
    CayleySoftRegular.Specializes
      (DiskSource.diskSource (metric i j) (path L) parent (L+3) period)
      (weightedLower (L+3) (sEndpoint L i j) Q2 (lower L i j)) := by
  have hh := DiskShiftFamily.diskSourceCanonical_specializes (L+3)
    (sPath L i j) (sEndpoint L i j) period Q2
    (DiskSource.Cvec (metric i j) (path L) parent (L+3)) (fun r => (1/2 : ℚ)*lower L i j r)
    (mandelstam_limit L i j) hQ (Cvec_limit L hL ho i j hij)
  rw [half_normalization] at hh
  exact hh

theorem polynomial_source_limit (F : DiskShiftFamily.PeriodFamily)
    (L : ℕ) (hL : 3≤L) (ho : L%2=1) (i j : Fin L) (hij : i≠j) :
    CayleySoftRegular.Specializes
      (DiskSource.diskSource (metric i j) (path L) parent (L+3)
        (DiskShiftFamily.P2of F (LaurentSeries ℚ) (L+3) (sPath L i j)))
      (weightedLower (L+3) (sEndpoint L i j)
        (DiskShiftFamily.P2of F ℚ (L+3) (sEndpoint L i j)) (lower L i j)) := by
  apply source_limit L hL ho i j hij
  intro r hr t ht
  exact DiskShiftFamily.P2of_specializes F (L+3) _ _ (mandelstam_limit L i j) r t

theorem source_limit_remove_leading (L : ℕ) (hL : 3≤L) (ho : L%2=1) (i j : Fin L) (hij : i≠j)
    (period : List ℕ → List ℕ → LaurentSeries ℚ) (Q2 : List ℕ → List ℕ → ℚ)
    (hQ : ∀ r ∈ columns (L+3), ∀ t ∈ columns (L+3),
      CayleySoftRegular.Specializes (period r t) (Q2 r t)) (c : ℚ) :
    CayleySoftRegular.Specializes
      (DiskSource.diskSource (metric i j) (path L) parent (L+3) period)
      (((columns (L+3)).map fun t =>
        (DiskPionReorder.effectiveWeight (L+3) (sEndpoint L i j) Q2 t -
          c * K1row (L+3) (sEndpoint L i j) t) * lower L i j t).sum) := by
  have hh := source_limit L hL ho i j hij period Q2 hQ
  rw [DiskPionLeading.remove_scalar_leading L hL ho i j hij Q2 c] at hh
  exact hh

theorem source_zero_iff (L : ℕ) (hL : 3≤L) (ho : L%2=1) (i j : Fin L) (hij : i≠j)
    (period : List ℕ → List ℕ → LaurentSeries ℚ) (Q2 : List ℕ → List ℕ → ℚ)
    (hQ : ∀ r ∈ columns (L+3), ∀ t ∈ columns (L+3),
      CayleySoftRegular.Specializes (period r t) (Q2 r t)) :
    CayleySoftRegular.Specializes
      (DiskSource.diskSource (metric i j) (path L) parent (L+3) period) 0 ↔
      ((columns (L+3)).map fun t =>
        DiskPionReorder.effectiveWeight (L+3) (sEndpoint L i j) Q2 t * lower L i j t).sum = 0 := by
  have hh := source_limit L hL ho i j hij period Q2 hQ
  rw [DiskPionReorder.collect_columns] at hh
  constructor
  · intro hz; exact CayleyPairingSpecialization.specializes_unique hh hz
  · intro hz; rw [hz] at hh; exact hh

end
end YMEYM.DiskPionPeriodLimit
