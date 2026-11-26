import YMEYM.CayleyPoleFactorization

/-!
# Laurent simple-pole glue for the cut statements

If `inclusion (X·U) · N` is a power series with constant term `a` and `U(0) ≠ 0`, then `N` has a
simple pole at most: `N = X⁻¹ · (power series)`, its `X⁻¹`-coefficient is `a / U(0)` and all lower
coefficients vanish (`residue_of_specializes`). Applied to `CayleyPoleFactorization.cut_specializes`
and `cut_specializes_interval` this gives the `X⁻¹`-coefficient of the actual recursive numerator
along the cut family (`numer_cut_coeff`, `numer_cut_interval_coeff`).

Remark: the coefficient of `X⁻¹` is `a / U(0)`; the residue in the variable `s_I = X·U` itself
(the paper's `Res_{s_I = 0}`) is `a`, since `ds_I = U(0) dX + O(X)`.
-/

set_option autoImplicit false

namespace YMEYM.CayleyLaurentResidue

open ChiralSoftRegular CayleySoftRegular CayleyTrees CayleyPoleFactorization

variable {K : Type*} [Field K]

theorem inclusion_X : inclusion (PowerSeries.X : PowerSeries K) = HahnSeries.single (1 : ℤ) (1 : K) :=
  HahnSeries.ofPowerSeries_X

theorem single_neg_one_mul_single_one :
    HahnSeries.single (-1 : ℤ) (1 : K) * HahnSeries.single (1 : ℤ) (1 : K) = 1 := by
  rw [HahnSeries.single_mul_single]
  simp

/-- **Simple-pole glue.** -/
theorem residue_of_specializes (N : LaurentSeries K) (U : PowerSeries K) (a : K)
    (hU : PowerSeries.constantCoeff U ≠ 0)
    (h : Specializes (inclusion (PowerSeries.X * U) * N) a) :
    (∃ A : PowerSeries K, N = HahnSeries.single (-1 : ℤ) (1 : K) * inclusion A ∧
      PowerSeries.constantCoeff A = a / PowerSeries.constantCoeff U) ∧
    N.coeff (-1) = a / PowerSeries.constantCoeff U ∧ ∀ k : ℤ, k < -1 → N.coeff k = 0 := by
  obtain ⟨A₀, hA₀, h0⟩ := h
  have hUinv : inclusion (U⁻¹) * inclusion U = 1 := by
    rw [← map_mul, PowerSeries.inv_mul_cancel _ hU, map_one]
  have key : N = HahnSeries.single (-1 : ℤ) (1 : K) * inclusion (U⁻¹ * A₀) := by
    calc N = (HahnSeries.single (-1 : ℤ) (1 : K) * HahnSeries.single (1 : ℤ) (1 : K)) *
          (inclusion (U⁻¹) * inclusion U) * N := by
            rw [single_neg_one_mul_single_one, hUinv]; ring
      _ = HahnSeries.single (-1 : ℤ) (1 : K) * inclusion (U⁻¹) *
          (inclusion (PowerSeries.X * U) * N) := by
            rw [map_mul, inclusion_X]; ring
      _ = HahnSeries.single (-1 : ℤ) (1 : K) * inclusion (U⁻¹ * A₀) := by
            rw [← hA₀, map_mul]; ring
  have hcoeff : ∀ k : ℤ, N.coeff k = (inclusion (U⁻¹ * A₀)).coeff (k + 1) := by
    intro k
    rw [key, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  have hc0 : PowerSeries.constantCoeff (U⁻¹ * A₀) = a / PowerSeries.constantCoeff U := by
    rw [map_mul, PowerSeries.constantCoeff_inv, h0, div_eq_inv_mul]
  refine ⟨⟨U⁻¹ * A₀, key, hc0⟩, ?_, ?_⟩
  · rw [hcoeff, neg_add_cancel]
    change (HahnSeries.ofPowerSeries ℤ K (U⁻¹ * A₀)).coeff ((0 : ℕ) : ℤ) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0]
  · intro k hk
    rw [hcoeff]
    change (HahnSeries.ofPowerSeries ℤ K (U⁻¹ * A₀)).coeff (k + 1) = 0
    rw [PowerSeries.coeff_coe, if_pos (by omega)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The `X⁻¹`-coefficient of the actual numerator along the cut (prefix channel).** -/
theorem numer_cut_coeff (G : Matrix ι ι K) (I R : List (ι → PowerSeries K))
    (hI : I.length % 2 = 1) (hI3 : 3 ≤ I.length) (hR : R.length % 2 = 0) (hR2 : 2 ≤ R.length)
    (hpos : PosGood G I R) (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G I.sum I.sum = PowerSeries.X * U) :
    (numer (metric G) ((I ++ R).map lift)).coeff (-1) =
      (-numer (Matrix.toBilin' G) (I.map atZero) *
        numer (Matrix.toBilin' G) ((I.sum :: R).map atZero)) / PowerSeries.constantCoeff U ∧
    ∀ k : ℤ, k < -1 → (numer (metric G) ((I ++ R).map lift)).coeff k = 0 := by
  have h := cut_specializes G I R hI hI3 hR hR2 hpos U hU hcut
  rw [prop_I_eq G I U hcut] at h
  exact (residue_of_specializes _ U _ hU h).2

/-- **The `X⁻¹`-coefficient of the actual numerator along the cut (general interval).** -/
theorem numer_cut_interval_coeff (G : Matrix ι ι K) (a : ι → PowerSeries K)
    (L₁ I R : List (ι → PowerSeries K))
    (hI : I.length % 2 = 1) (hI3 : 3 ≤ I.length) (hw : (a :: L₁ ++ I ++ R).length % 2 = 1)
    (hpos : PosGood G I (rotated a L₁ I R))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G I.sum I.sum = PowerSeries.X * U) :
    (numer (metric G) ((a :: L₁ ++ I ++ R).map lift)).coeff (-1) =
      (-numer (Matrix.toBilin' G) (I.map atZero) *
        numer (Matrix.toBilin' G) ((a :: L₁ ++ [I.sum] ++ R).map atZero)) /
          PowerSeries.constantCoeff U ∧
    ∀ k : ℤ, k < -1 → (numer (metric G) ((a :: L₁ ++ I ++ R).map lift)).coeff k = 0 := by
  have h := cut_specializes_interval G a L₁ I R hI hI3 hw hpos U hU hcut
  rw [prop_I_eq G I U hcut] at h
  exact (residue_of_specializes _ U _ hU h).2

end YMEYM.CayleyLaurentResidue
