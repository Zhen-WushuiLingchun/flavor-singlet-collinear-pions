import YMEYM.DiskActualPeriodBoundary085

/-! The continued 081 boundary is evaluated as the explicit 079
two-current linear recurrence. These identities are valid at singular
Mandelstam tables because only polynomial evaluation is used. -/
set_option autoImplicit false
namespace YMEYM.DiskPeriodRecurrence085

noncomputable section
open MvPolynomial DiskPeriodBG DiskPeriodPolynomialDegree
open DiskKernelUniversal DiskTwoCurrentLinear DiskTwoCurrentPolynomial
open DiskActualPeriodBoundary085 DiskKernelRows

variable {K : Type*} [Field K] [CharZero K]

def evalHom (s : ℕ → ℕ → K) : PeriodPolynomial →+* K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K)
    (fun ab : ℕ × ℕ => s ab.1 ab.2)

theorem pair_polynomial_eval (s : ℕ → ℕ → K) (i j : ℕ) :
    evalHom s (pairPolynomial i j) = sp s i j := by
  unfold evalHom pairPolynomial sp
  split_ifs <;> simp

theorem linear_representative_eval (s : ℕ → ℕ → K)
    (U V D : List ℕ) :
    evalHom s (DiskTwoCurrentPolynomial.representative U V D) =
      linearRec (sp s) U V D := by
  change evalHom s (linearRec pairPolynomial U V D) = _
  rw [linearRec_map]
  congr 1
  funext i j
  exact pair_polynomial_eval s i j

theorem kdot_polynomial_eval (s : ℕ → ℕ → K)
    (x : ℕ) (V : List ℕ) :
    evalHom s (DiskBoundaryRepresentative.kdotPoly x V) =
      kdot s V [x] := by
  simp only [DiskBoundaryRepresentative.kdotPoly, kdot, map_list_sum,
    List.map_map, Function.comp_def, List.map_singleton, List.sum_singleton]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact pair_polynomial_eval s i x

/-- At a zero root the cubic boundary is still the exact sum of the
division-free two-current linear recurrence and literal external momentum. -/
theorem boundary_entry_linear (n : ℕ) (s : ℕ → ℕ → K)
    (β δ : List ℕ) :
    boundaryEntry n s β δ =
      ((decomp2 (1 :: β)).map fun p =>
        kdot s p.2 [n-1] *
          linearRec (sp s) p.1.tail p.2 δ).sum := by
  change evalHom s (DiskBoundaryRepresentative.representative (n-1) β δ) = _
  simp only [DiskBoundaryRepresentative.representative, map_list_sum,
    List.map_map, Function.comp_def, map_mul,
    kdot_polynomial_eval, linear_representative_eval]

def linearBoundaryEntry (n : ℕ) (s : ℕ → ℕ → K)
    (β δ : List ℕ) : K :=
  ((decomp2 (1 :: β)).map fun p =>
    kdot s p.2 [n-1] * linearRec (sp s) p.1.tail p.2 δ).sum

/-- Complete source decomposition with the 079 two-current recurrence
exposed inside the cubic endpoint boundary. This is an exact endpoint formula
for the actual continued period, not for the singular totalized BG value. -/
theorem weighted_lower_actual_linear_boundary
    (n : ℕ) (hn : 4 ≤ n) (s : ℕ → ℕ → K)
    (N : List ℕ → K) :
    DiskPionWeightedLimit.weightedLower n s
      (DiskActualPeriodSpecialization.actualPeriod K n s) N =
      ((columns n).map fun r => K3row n s r * N r).sum +
      (1/6 : K) * weightedPeriod n s (correctionEntry s) N -
      (1/6 : K) * weightedPeriod n s (linearBoundaryEntry n s) N := by
  rw [weighted_lower_actual_expanded n hn s N]
  have hb : weightedPeriod n s (boundaryEntry n s) N =
      weightedPeriod n s (linearBoundaryEntry n s) N := by
    apply weighted_period_congr
    intro r _ t _
    exact boundary_entry_linear n s r t
  rw [hb]

/-- The corrected-current continuation follows exactly the 081 last-column
recursion. The endpoint boundary remains explicit at every step. -/
theorem correction_entry_snoc (s : ℕ → ℕ → K)
    (U D : List ℕ) (b x : ℕ) :
    correctionEntry s (U ++ [b]) (D ++ [x]) =
      if b = x then correctionEntry s U D -
        evalHom s (DiskBoundaryRepresentative.representative x U D)
      else 0 := by
  change evalHom s (DiskCorrectionRepresentative.representative (U ++ [b]) (D ++ [x])) = _
  rw [DiskCorrectionRepresentative.representative_snoc]
  split <;> simp [correctionEntry, evalHom]

end
end YMEYM.DiskPeriodRecurrence085
