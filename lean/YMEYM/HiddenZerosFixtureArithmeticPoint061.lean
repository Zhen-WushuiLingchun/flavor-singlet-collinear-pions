import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 61).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, -52, -13, 3, 27, 48, 14, -27]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(5 / 12), 3, 0, (-1 / 3), 2, (7 / 15), (5 / 12), (9 / 19), 0, (-11 / 15)],
  [0, -1, 0, (-1 / 50), (1457 / 2700), (1147 / 5472), 0, (-33 / 95), 0, (101 / 60)],
  [0, (-3 / 50), 0, (372553 / 1969920), 0, (-12617 / 82080), 0, (303 / 380), 0, (-101 / 180)]
]
private def rotations : List ℚ := [(27934337 / 18240), 0, (-10595783 / 22800), 0, (-6983581673 / 91200), 0, (377538 / 5), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate061 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
