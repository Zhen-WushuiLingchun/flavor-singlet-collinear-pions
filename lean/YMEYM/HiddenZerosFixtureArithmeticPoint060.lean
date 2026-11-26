import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 60).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 95, -42, -31, 22, -7, -5, -33, 1]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(74 / 71), 0, (11 / 35), (-5 / 9), 2, (2 / 9), 1, (5 / 16), 0, (-3 / 71)],
  [(814 / 2485), 0, (1901 / 2625), (29 / 18), -6, (65 / 224), 0, (-15 / 1136), 0, 0],
  [(140674 / 186375), 0, (-3529193 / 1134000), (-6161 / 4032), 0, (-195 / 15904), 0, 0, 0, 0]
]
private def rotations : List ℚ := [(-1113513259 / 113600), 0, (1113513259 / 113600), 0, 0, 0, 0, 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate060 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
