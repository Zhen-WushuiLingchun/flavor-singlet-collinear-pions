import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 100).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 94, -19, -9, -33, -11, -39, -29, 40]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(83 / 71), (-5 / 64), (-5 / 8), 0, (5 / 6), (-1 / 4), -1, (9 / 23), (8 / 31), (5 / 2), 0, (-2 / 31)],
  [(-167687 / 245376), 0, (-25 / 48), 0, (-433 / 324), (-599 / 805), (-8571 / 39928), (7619 / 6417), 0, (-5 / 31), 0, (338027 / 7606656)],
  [(-838435 / 1472256), 0, (2165 / 2592), 0, (-646955329 / 1568571480), (-22788571 / 9657585), 0, (-15238 / 198927), 0, (1690135 / 15213312), 0, 0],
  [(72608471 / 79501824), 0, (646955329 / 2509714368), (-2069363654 / 14854745385), (-51734091350 / 14694153543), (45577142 / 299385135), 0, (2575427713 / 48811911552), 0, 0, 0, 0]
]
private def rotations : List ℚ := [(-116310032293334851 / 1587174414336), 0, (41279598673547 / 802073664), 0, (1073355300063313213 / 49202406844416), 0, 0, 0, 0, 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate100 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
