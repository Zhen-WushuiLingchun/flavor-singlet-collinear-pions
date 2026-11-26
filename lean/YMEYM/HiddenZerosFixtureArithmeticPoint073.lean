import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 73).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, -48, -16, 9, 2, 7, 19, 21]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(9 / 29), (6 / 11), 0, -7, (7 / 5), (8 / 9), (11 / 13), (5 / 24), 0, (-4 / 17)],
  [0, (-42 / 11), 0, (368 / 45), (-359 / 135), (-142 / 585), 0, (-5 / 102), 0, (-2058 / 5423)],
  [0, (736 / 165), 0, (255769 / 365040), 0, (568 / 9945), 0, (-1715 / 21692), 0, (14406 / 5423)]
]
private def rotations : List ℚ := [(53714959 / 24882), 0, (2335433 / 663), 0, (-518763147 / 140998), 0, (-638666 / 319), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate073 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
