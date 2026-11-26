import YMEYM.ActualShiftHalfParent209
import Mathlib.Algebra.Polynomial.RingDivision

/-! A power-series expansion of a rational function forces its reduced
denominator to be nonzero at the expansion point. Applied to the actual
half-parent shift source, this gives a concrete reduced-denominator fact. -/
set_option autoImplicit false

namespace YMEYM.HalfParentReducedDenominator212
noncomputable section

open ChiralSoftRegular DiskKernelRows DiskShiftFamily CayleyTrees
open CayleyPoleFactorization ActualShiftHalfParent209

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem shifted_constantCoeff (q : Polynomial K) (b : K) :
    PowerSeries.constantCoeff
      ((q.comp (Polynomial.X + Polynomial.C b) : Polynomial K) : PowerSeries K) =
        q.eval b := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_comp]
  simp

omit [CharZero K] in
/-- Regular Laurent expansion at `b` excludes a zero of the reduced
denominator there. -/
theorem reduced_denom_ne_zero_of_powerSeries (f : RatFunc K) (b : K)
    (h : ∃ A : PowerSeries K, SourceShiftSoft.εr b f = inclusion A) :
    f.denom.eval b ≠ 0 := by
  obtain ⟨A, hA⟩ := h
  have hden : (algebraMap (Polynomial K) (RatFunc K)) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have hfrac : f * algebraMap (Polynomial K) (RatFunc K) f.denom =
      algebraMap (Polynomial K) (RatFunc K) f.num :=
    (eq_div_iff hden).mp (RatFunc.num_div_denom f).symm
  have hseries := congrArg (SourceShiftSoft.εr b) hfrac
  simp only [map_mul, SourceShiftSoft.εr_algebraMap, hA] at hseries
  have hpoly : A *
      ((f.denom.comp (Polynomial.X + Polynomial.C b) : Polynomial K) : PowerSeries K) =
      ((f.num.comp (Polynomial.X + Polynomial.C b) : Polynomial K) : PowerSeries K) := by
    exact SourceShiftSoft.inclusion_injective (by simpa only [map_mul] using hseries)
  have heval := congrArg PowerSeries.constantCoeff hpoly
  rw [map_mul, shifted_constantCoeff f.denom b,
    shifted_constantCoeff f.num b] at heval
  have hcop := Polynomial.aeval_ne_zero_of_isCoprime f.isCoprime_num_denom b
  have hcop' : f.num.eval b ≠ 0 ∨ f.denom.eval b ≠ 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_at_apply] using hcop
  rcases hcop' with hn | hd
  · intro hd
    apply hn
    simpa [hd] using heval.symm
  · exact hd

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The actual polynomial-period disk source has nonzero reduced denominator
at the marked half-parent shift on the physical positional domain of 209. -/
theorem actual_shift_half_parent_reduced_denom_ne_zero (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (hn : Even (N + 2)) (hn4 : 4 ≤ N + 2) (I : List ℕ)
    (hI2 : 2 ≤ I.length) (hsub : I.Subperm (hardLabels (N + 2)))
    (hIodd : (I.length + 1) % 2 = 1)
    (hpos : ∀ beta ∈ columns (N + 2),
      (beta.drop (beta.length - I.length)).Perm I →
      PosGood G ((beta.drop (beta.length - I.length)).map
          (kOf (SourceShiftSoft.shiftSeries p a b)) ++
          [halfVec (SourceShiftSoft.shiftSeries p a b none)])
        (rotated ((kOf (SourceShiftSoft.shiftSeries p a b)) 1)
          ((beta.take (beta.length - I.length)).map
            (kOf (SourceShiftSoft.shiftSeries p a b)))
          ((beta.drop (beta.length - I.length)).map
            (kOf (SourceShiftSoft.shiftSeries p a b)) ++
            [halfVec (SourceShiftSoft.shiftSeries p a b none)]) []))
    (hother : ∀ beta ∈ columns (N + 2),
      ¬ (beta.drop (beta.length - I.length)).Perm I →
      ∀ T : List ℕ, T.IsInfix (1 :: beta ++ [(N + 2) - 1]) →
      3 ≤ T.length → T.length ≤ (1 :: beta ++ [(N + 2) - 1]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [(N + 2) - 1]) →
      prop (Matrix.toBilin' G)
        ((T.map (legS (kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2))).map atZero) ≠ 0)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ (N + 2) - 2 →
      Matrix.toBilin' G (atZero ((kOf (SourceShiftSoft.shiftSeries p a b)) i))
        (atZero ((kOf (SourceShiftSoft.shiftSeries p a b)) i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero (SourceShiftSoft.shiftSeries p a b none))
      (atZero (SourceShiftSoft.shiftSeries p a b none)) = 0)
    (hConserve : total (((1 :: hardLabels (N + 2)).map
      (kOf (SourceShiftSoft.shiftSeries p a b))).map atZero) +
      atZero (SourceShiftSoft.shiftSeries p a b none) = 0)
    (hright : DiskAmputatedSine085.ProperRegular
      (DiskSource.mandelstam (Matrix.toBilin' G)
        (fun i => atZero ((kOf (SourceShiftSoft.shiftSeries p a b)) i))
        (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2))
      (I ++ [(N + 2) - 1]))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G
      (I.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
        [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum
      (I.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
        [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum =
          PowerSeries.X * U) :
    (diskAz DiskActualPeriodFamily.family G p a).denom.eval b ≠ 0 := by
  apply reduced_denom_ne_zero_of_powerSeries
  exact actual_shift_half_parent_regular G p a b hn hn4 I hI2 hsub hIodd
    hpos hother hsymm hKnull hPnull hConserve hright U hU hcut

end
end YMEYM.HalfParentReducedDenominator212
