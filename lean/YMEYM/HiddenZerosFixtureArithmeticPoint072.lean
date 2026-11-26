import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 72).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 26, -2, -18, 5, 3, 16, -25, -11]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(12 / 13), 0, (6 / 17), (4 / 13), (-7 / 2), (5 / 4), (5 / 7), 2, 0, (1 / 13)],
  [(72 / 221), 0, (-9947 / 1105), (-347 / 78), (-141 / 35), (-267 / 182), 0, (2 / 13), 0, 0],
  [(-119364 / 14365), 0, (-5068551 / 154700), (833 / 208), 0, (-267 / 2366), 0, 0, 0, 0]
]
private def rotations : List ℚ := [(7978538521 / 3619980), 0, (-7978538521 / 3619980), 0, 0, 0, 0, 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate072 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
