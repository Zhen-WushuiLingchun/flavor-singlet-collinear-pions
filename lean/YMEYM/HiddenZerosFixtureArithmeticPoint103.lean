import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 103).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 0, 21, -5, -26, -5, 9]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [-1, (4 / 13), 1, 0, 3, (4 / 5), 0, (-7 / 2), (-5 / 18), (5 / 6), 0, (-2 / 27)],
  [(-183 / 26), (4 / 13), (5 / 3), (73 / 5), 0, (-14 / 5), 0, (-23 / 9), 0, (-5 / 81), 0, (4744 / 351)],
  [(-3121 / 273), (-4879 / 39), 0, (-511 / 10), 0, (-283 / 330), (100 / 81), (-53 / 126), 0, (11860 / 1053), 0, (6071 / 486)],
  [0, (34153 / 78), 0, (-161719 / 12870), (160775 / 14256), (-1641379 / 187110), (-24575 / 30618), (374441 / 22113), 0, (30355 / 2916), 0, (-12384394 / 110565)]
]
private def rotations : List ℚ := [(-11013025 / 42), 0, (-129350 / 81), 0, (1660400 / 27), 0, (9865375 / 486), 0, (309609850 / 1701), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate103 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
