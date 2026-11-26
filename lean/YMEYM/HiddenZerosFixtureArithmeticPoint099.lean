import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 99).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, -9, 1, 8, -23, 1, 11, 8, -17, 14]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(29 / 23), (-7 / 20), 0, 1, 0, (-10 / 13), (1 / 22), (11 / 2), -4, (1 / 14), 0, (-1 / 26)],
  [0, (-7 / 20), 0, (-8 / 15), (2491 / 4862), (6065 / 143), (69 / 44), (873 / 238), 0, (-1 / 364), 0, (-763 / 5980)],
  [0, (14 / 75), 0, (70917851 / 1312740), (-91027 / 92378), (-701827 / 29172), 0, (-873 / 6188), 0, (-109 / 11960), 0, (-763 / 5980)],
  [0, (-496424957 / 26254800), 0, (-538978696 / 218243025), 0, (701827 / 758472), 0, (-95157 / 203320), 0, (-109 / 11960), 0, (1526 / 22425)]
]
private def rotations : List ℚ := [(46918838843 / 122522400), 0, (26320324229 / 159279120), 0, (976353418399 / 174448560), 0, (-891668723 / 143520), 0, (4565792 / 67275), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate099 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
