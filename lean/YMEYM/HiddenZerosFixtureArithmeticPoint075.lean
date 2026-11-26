import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 75).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, -14, 3, -2, -12, 19]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(29 / 31), (3 / 23), -2, (1 / 7), 0, (4 / 7), (3 / 2), (5 / 6), 0, (-10 / 13)],
  [(-10512 / 4991), (2533 / 1449), 0, (4 / 49), 0, (431 / 357), 0, (-25 / 39), 0, (31063 / 37076)],
  [0, (10132 / 10143), 0, (5086 / 42483), (-83 / 1190), (-15307 / 37128), 0, (155315 / 222456), 0, (10750225 / 2335788)]
]
private def rotations : List ℚ := [(-100540 / 2139), 0, (-6000 / 91), 0, (-465945 / 18538), 0, (53751125 / 389298), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate075 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
