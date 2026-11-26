import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 76).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, -18, 15, -10, 7]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(1 / 5), 2, (-1 / 18), (9 / 4), (-1 / 17), 0, (7 / 2), (10 / 7), 0, (-1 / 4)],
  [(247 / 225), (1781 / 648), (-891 / 544), 0, (-7 / 34), (-55 / 98), (605 / 147), (-5 / 14), 0, (-7 / 50)],
  [(-4577993 / 2203200), 0, (-6237 / 1088), (294305 / 213248), (-47245 / 19992), (-16445 / 12348), (11605 / 1176), (-1 / 5), 0, (22271 / 51840)]
]
private def rotations : List ℚ := [(-19605229 / 9792), 0, (2376325 / 2176), 0, (3969 / 17), 0, (779485 / 1152), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate076 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
