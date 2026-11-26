import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 74).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 45, -8, -27, -16, -6, 6]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(2 / 7), (6 / 13), (5 / 21), 0, (3 / 4), (1 / 3), (1 / 3), (8 / 11), 0, (-4 / 31)],
  [(-11 / 39), 0, (5 / 28), 0, (59 / 228), (182 / 627), 0, (-32 / 341), 0, (477 / 2821)],
  [(-11 / 52), 0, (295 / 4788), (4 / 627), (-1333 / 14421), (-728 / 19437), 0, (3816 / 31031), 0, 0]
]
private def rotations : List ℚ := [(-22849 / 143), 0, (20032 / 341), 0, (447903 / 4433), 0, 0, 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate074 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
