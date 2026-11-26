import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 84).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 158, -14, -1, -4, 26, -1, -10, -28, -71, -55]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(82 / 73), 0, (7 / 5), 4, (-2 / 13), (11 / 32), (9 / 11), (3 / 4), (10 / 11), (1 / 3), 0, (-9 / 73)],
  [(574 / 365), 0, (893 / 845), (34351 / 19136), (7269 / 201344), (327 / 4048), (283 / 330), (3431 / 8712), 0, (-3 / 73), 0, 0],
  [(73226 / 61685), 0, (2617795493 / 4289382240), (-14042333 / 138927360), (-615555751 / 1736592000), (1929073 / 20037600), 0, (-47 / 968), 0, 0, 0, 0],
  [(107329615213 / 156562451760), 0, (8070407189497 / 7720888032000), (43585755217 / 88566192000), 0, (-1929073 / 162527200), 0, 0, 0, 0, 0, 0]
]
private def rotations : List ℚ := [(697737670631927037 / 521874839200), 0, (-697737670631927037 / 521874839200), 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate084 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
