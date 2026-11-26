import YMEYM.QTDSLocalAlgebra119
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
A genuine t-adic formal-series instance of the noncommutative local map 119.
The coefficient ring is any `Ring`, without a commutativity hypothesis.
-/

set_option autoImplicit false

namespace YMEYM.QTDSFormalSeries120

open YMEYM.QTDSLocalAlgebra119

variable {R : Type*} [Ring R]

/-- The ordered degree-one product formula, valid over a noncommutative ring. -/
theorem coeff_one_mul_ordered (f g : PowerSeries R) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.constantCoeff f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
  have h : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [PowerSeries.coeff_mul, h, Finset.sum_insert, Finset.sum_singleton]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · simp

/-- `1+XY` has constant coefficient one when both fields vanish at the origin. -/
theorem constant_one_add_XY (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    PowerSeries.constantCoeff (1 + X * Y) = 1 := by
  simp [hX, hY]

/-- Construct the unit required by 119 from the actual t-adic power-series ring. -/
noncomputable def unitOneAddXY (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) : (PowerSeries R)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constant_one_add_XY X Y hX hY]; exact isUnit_one)).unit

theorem unitOneAddXY_val (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    (unitOneAddXY X Y hX hY : PowerSeries R) = 1 + X * Y := by
  unfold unitOneAddXY
  exact IsUnit.unit_spec _

/-- An actual, fully populated local map, with no unit input from the caller. -/
noncomputable def seriesLocalMap (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) : LocalMap (PowerSeries R) :=
  { X := X
    Y := Y
    unit := unitOneAddXY X Y hX hY
    unit_eq := unitOneAddXY_val X Y hX hY }

theorem seriesLocalMap_X (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    (seriesLocalMap X Y hX hY).X = X := rfl

theorem seriesLocalMap_Y (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    (seriesLocalMap X Y hX hY).Y = Y := rfl

/-- `RX` has constant coefficient one, by the proved inverse identity. -/
theorem constant_RX (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    PowerSeries.constantCoeff (seriesLocalMap X Y hX hY).RX = 1 := by
  let m := seriesLocalMap X Y hX hY
  have h := congrArg (PowerSeries.constantCoeff (R := R)) m.one_add_XY_mul_RX
  change PowerSeries.constantCoeff ((1 + X * Y) * m.RX) =
    PowerSeries.constantCoeff (1 : PowerSeries R) at h
  simp only [map_mul, constant_one_add_XY X Y hX hY, one_mul, map_one] at h
  exact h

theorem coeff_one_XY (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    PowerSeries.coeff 1 (X * Y) = 0 := by
  rw [coeff_one_mul_ordered]
  simp [hX, hY]

theorem coeff_one_one_add_XY (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    PowerSeries.coeff 1 (1 + X * Y) = 0 := by
  rw [map_add, coeff_one_XY X Y hX hY]
  simp

/-- The resolvent has no t-linear term: `RX = 1 + O(t²)`. -/
theorem coeff_one_RX (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    PowerSeries.coeff 1 (seriesLocalMap X Y hX hY).RX = 0 := by
  let m := seriesLocalMap X Y hX hY
  have h := congrArg (PowerSeries.coeff (R := R) 1) m.one_add_XY_mul_RX
  change PowerSeries.coeff 1 ((1 + X * Y) * m.RX) =
    PowerSeries.coeff 1 (1 : PowerSeries R) at h
  rw [coeff_one_mul_ordered, constant_one_add_XY X Y hX hY,
    coeff_one_one_add_XY X Y hX hY, constant_RX X Y hX hY] at h
  simpa using h

/-- The substituted field has zero constant term. -/
theorem constant_B (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    PowerSeries.constantCoeff (seriesLocalMap X Y hX hY).B = 0 := by
  simp only [LocalMap.B, map_mul, seriesLocalMap_Y, hY, zero_mul]

/-- Identity linear part of the formal coordinate change in t-degree one. -/
theorem coeff_one_B (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    PowerSeries.coeff 1 (seriesLocalMap X Y hX hY).B = PowerSeries.coeff 1 Y := by
  rw [LocalMap.B, coeff_one_mul_ordered]
  simp only [seriesLocalMap_Y, hY, zero_mul, zero_add, constant_RX X Y hX hY,
    mul_one]

/-- The direct inverse substitution now has an explicitly constructed denominator unit. -/
theorem series_inverse_Y (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    (seriesLocalMap X Y hX hY).B *
      ((((seriesLocalMap X Y hX hY).inverseDenom)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)
      = Y := by
  simpa only [seriesLocalMap_Y] using (seriesLocalMap X Y hX hY).inverse_Y_form

end YMEYM.QTDSFormalSeries120
