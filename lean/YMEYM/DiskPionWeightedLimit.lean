import YMEYM.DiskPionWeights
import YMEYM.DiskPeriodBG

/-! Exact remaining finite sum for the complete literal cubic disk source.
The actual period specialization is an explicit outstanding premise. -/
set_option autoImplicit false
namespace YMEYM.DiskPionWeightedLimit
noncomputable section
open CayleyTrees CayleyConservingPath DiskPionCommonPath DiskPionWeights DiskKernelRows

def weightedLower {K : Type*} [Field K] [CharZero K] (n : ℕ) (s : ℕ → ℕ → K)
    (P2 : List ℕ → List ℕ → K) (N : List ℕ → K) : K :=
  ((columns n).map fun r => K3row n s r * N r).sum + (1/6 : K) *
    ((columns n).map fun r => K1row n s r *
      ((columns n).map fun t => P2 r t * N t).sum).sum

theorem sum_scale {K α : Type*} [Field K] (w : List α) (f : α → K) (c : K) :
    (w.map fun a => c * f a).sum = c * (w.map f).sum := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem half_normalization {K : Type*} [Field K] [CharZero K] (n : ℕ) (s : ℕ → ℕ → K)
    (P2 : List ℕ → List ℕ → K) (N : List ℕ → K) :
    diskSourceCanonical n s P2 (fun r => (1/2 : K) * N r) = weightedLower n s P2 N := by
  unfold diskSourceCanonical weightedLower
  have hh (a b : K) : a * ((1/2 : K) * b) = (1/2 : K) * (a*b) := by ring
  simp_rw [hh,sum_scale]
  simp_rw [hh,sum_scale]
  ring

def lower (L : ℕ) (i j : Fin L) (r : List ℕ) : ℚ :=
  numer (CayleyGramFamily.metric i j) (r.map (endpoint L))
def sPath (L : ℕ) (i j : Fin L) : ℕ → ℕ → LaurentSeries ℚ :=
  DiskSource.mandelstam (metric i j) (path L) parent (L+3)
def sEndpoint (L : ℕ) (i j : Fin L) : ℕ → ℕ → ℚ :=
  DiskSource.mandelstam (CayleyGramFamily.metric i j) (endpoint L) (endpointParent L) (L+3)

/-- The period-free cubic contribution is unconditionally regular on the constructed path. -/
theorem cubic_limit (L : ℕ) (hL : 3≤L) (ho : L%2=1) (i j : Fin L) (hij : i≠j) :
    CayleySoftRegular.Specializes
      (2 * ((columns (L+3)).map fun r => K3row (L+3) (sPath L i j) r *
        DiskSource.Cvec (metric i j) (path L) parent (L+3) r).sum)
      (((columns (L+3)).map fun r => K3row (L+3) (sEndpoint L i j) r * lower L i j r).sum) := by
  have hh := CayleySoftRegular.specializes_mul DiskShiftFamily.specializes_two
    (CayleySoftRegular.specializes_sum (columns (L+3)) _ _ fun r hr =>
      CayleySoftRegular.specializes_mul (K3_limit L i j r) (Cvec_limit L hL ho i j hij r hr))
  have ha (a b : ℚ) : a * ((1/2 : ℚ)*b) = (1/2 : ℚ)*(a*b) := by ring
  simp only [ha,sum_scale] at hh
  convert hh using 1 <;> dsimp [sPath,sEndpoint,lower] <;> ring

/-- Full source limit with actual BG period entries and explicit endpoint regularity obligation.
Rows remain domain words, columns remain integrand words; no transpose is performed. -/
theorem actual_source_limit (L : ℕ) (hL : 3≤L) (ho : L%2=1) (i j : Fin L) (hij : i≠j)
    (hP2 : ∀ r ∈ columns (L+3), ∀ t ∈ columns (L+3),
      CayleySoftRegular.Specializes
        (DiskPeriodBG.P2BG (L+3) (sPath L i j) r t)
        (DiskPeriodBG.P2BG (L+3) (sEndpoint L i j) r t)) :
    CayleySoftRegular.Specializes
      (DiskSource.diskSource (metric i j) (path L) parent (L+3)
        (DiskPeriodBG.P2BG (L+3) (sPath L i j)))
      (weightedLower (L+3) (sEndpoint L i j)
        (DiskPeriodBG.P2BG (L+3) (sEndpoint L i j)) (lower L i j)) := by
  have hh := DiskShiftFamily.diskSourceCanonical_specializes (L+3)
    (sPath L i j) (sEndpoint L i j)
    (DiskPeriodBG.P2BG (L+3) (sPath L i j)) (DiskPeriodBG.P2BG (L+3) (sEndpoint L i j))
    (DiskSource.Cvec (metric i j) (path L) parent (L+3)) (fun r => (1/2 : ℚ)*lower L i j r)
    (mandelstam_limit L i j) hP2 (Cvec_limit L hL ho i j hij)
  rw [half_normalization] at hh
  exact hh

end
end YMEYM.DiskPionWeightedLimit
