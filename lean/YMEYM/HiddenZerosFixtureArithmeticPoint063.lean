import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 63).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, -57, 27, 19, 21, -10]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(15 / 22), (11 / 29), (10 / 7), (1 / 9), 0, (-5 / 8), (3 / 7), (6 / 11), 0, (-12 / 11)],
  [(6473 / 4466), (-15137 / 42021), 0, (-5 / 72), 0, (-1593 / 5236), 0, (-72 / 121), 0, (-471 / 12122)],
  [0, (75685 / 336168), 0, (-376199 / 4146912), (-3631 / 27608), (404963 / 115192), 0, (-1413 / 66671), 0, (-3113305 / 2927463)]
]
private def rotations : List ℚ := [(-1538892783 / 58696), 0, (-389538 / 11), 0, (-5964273 / 2552), 0, (1877322915 / 29348), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate063 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
