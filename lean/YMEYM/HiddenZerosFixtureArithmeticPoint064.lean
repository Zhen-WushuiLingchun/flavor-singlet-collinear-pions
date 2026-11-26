import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 64).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 54, 3, -13, -44]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(45 / 16), (-5 / 64), (7 / 5), (7 / 8), -2, 0, (-2 / 7), (6 / 17), 0, (9 / 61)],
  [(15709 / 1920), (-79 / 80), (-29 / 60), 0, (4 / 7), 0, (-2553 / 1666), (54 / 1037), 0, (1903 / 18544)],
  [(62059 / 23680), 0, (29 / 210), (11433 / 15232), (105783 / 53312), (-558441 / 508130), (11774103 / 3252032), (5709 / 157624), 0, (-3594093 / 5489024)]
]
private def rotations : List ℚ := [(84752811 / 11840), 0, (335907 / 1220), 0, (-22042449 / 9272), 0, (-13876793073 / 2744512), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate064 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
