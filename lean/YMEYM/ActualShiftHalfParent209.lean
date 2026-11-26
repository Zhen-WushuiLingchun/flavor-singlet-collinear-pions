import YMEYM.HalfParentSourceRegular204

set_option autoImplicit false
namespace YMEYM.ActualShiftHalfParent209
noncomputable section
open ChiralSoftRegular DiskKernelRows DiskShiftFamily CayleyTrees CayleyPoleFactorization
open ActualSourceCutSpecialization203 HalfParentSourceRegular204
variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The original 031 rational shift expanded at b is exactly the actual
polynomial-period source on its prescribed power-series momentum path. -/
theorem actual_shift_source_dictionary (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) :
    SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a) =
      sourceAlong G (kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) (N + 2) := by
  rw [εr_diskAz]
  rw [← kOf_comp lift lift_zero]
  rfl

/-- On the explicit physical simple-cut domain, the actual 031 rational
disk source has a power-series expansion at its marked half-parent root. -/
theorem actual_shift_half_parent_regular (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (hn : Even (N + 2)) (hn4 : 4 ≤ (N + 2)) (I : List ℕ)
    (hI2 : 2 ≤ I.length) (hsub : I.Subperm (hardLabels (N + 2)))
    (hIodd : (I.length + 1) % 2 = 1)
    (hpos : ∀ beta ∈ columns (N + 2),
      (beta.drop (beta.length - I.length)).Perm I →
      PosGood G ((beta.drop (beta.length - I.length)).map (kOf (SourceShiftSoft.shiftSeries p a b)) ++ [halfVec (SourceShiftSoft.shiftSeries p a b none)])
        (rotated ((kOf (SourceShiftSoft.shiftSeries p a b)) 1) ((beta.take (beta.length - I.length)).map (kOf (SourceShiftSoft.shiftSeries p a b)))
          ((beta.drop (beta.length - I.length)).map (kOf (SourceShiftSoft.shiftSeries p a b)) ++ [halfVec (SourceShiftSoft.shiftSeries p a b none)]) []))
    (hother : ∀ beta ∈ columns (N + 2),
      ¬ (beta.drop (beta.length - I.length)).Perm I →
      ∀ T : List ℕ, T.IsInfix (1 :: beta ++ [(N + 2) - 1]) →
      3 ≤ T.length → T.length ≤ (1 :: beta ++ [(N + 2) - 1]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [(N + 2) - 1]) →
      prop (Matrix.toBilin' G) ((T.map (legS (kOf (SourceShiftSoft.shiftSeries p a b)) (SourceShiftSoft.shiftSeries p a b none) (N + 2))).map atZero) ≠ 0)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ (N + 2) - 2 →
      Matrix.toBilin' G (atZero ((kOf (SourceShiftSoft.shiftSeries p a b)) i)) (atZero ((kOf (SourceShiftSoft.shiftSeries p a b)) i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero (SourceShiftSoft.shiftSeries p a b none)) (atZero (SourceShiftSoft.shiftSeries p a b none)) = 0)
    (hConserve : total (((1 :: hardLabels (N + 2)).map (kOf (SourceShiftSoft.shiftSeries p a b))).map atZero) + atZero (SourceShiftSoft.shiftSeries p a b none) = 0)
    (hright : DiskAmputatedSine085.ProperRegular
      (DiskSource.mandelstam (Matrix.toBilin' G) (fun i => atZero ((kOf (SourceShiftSoft.shiftSeries p a b)) i)) (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2))
      (I ++ [(N + 2) - 1]))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (I.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++ [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum
      (I.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++ [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K, SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a) = inclusion A := by
  rw [actual_shift_source_dictionary]
  exact actual_source_half_parent_regular G
    (kOf (SourceShiftSoft.shiftSeries p a b)) (SourceShiftSoft.shiftSeries p a b none)
    (N + 2) hn hn4 I hI2 hsub hIodd hpos hother hsymm hKnull hPnull hConserve hright U hU hcut

end
end YMEYM.ActualShiftHalfParent209
