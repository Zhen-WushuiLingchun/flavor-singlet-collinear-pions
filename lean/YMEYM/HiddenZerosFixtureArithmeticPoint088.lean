import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 88).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 29, 10, -10, 9, 25, -63]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(-8 / 7), (9 / 7), (2 / 3), (4 / 3), (5 / 16), 0, (4 / 5), (-7 / 5), (11 / 12), -1, 0, (-5 / 8)],
  [14, (58 / 27), (69 / 160), 0, (1 / 4), 0, (247 / 930), (43 / 36), 0, (5 / 8), 0, (-145 / 224)],
  [(8573347 / 967680), 0, (69 / 200), 0, (247 / 2976), (13076 / 465), (3269 / 2511), (-215 / 288), 0, (145 / 224), 0, (733379 / 193536)],
  [(8573347 / 1209600), 0, (5681 / 49600), (1928243 / 33480), (-1519151 / 50220), (-3664549 / 100440), (-652399 / 112995), (-6235 / 8064), 0, (-733379 / 193536), 0, 0]
]
private def rotations : List ℚ := [(-81631525225 / 580608), 0, (4142815 / 256), 0, (140591275 / 10752), 0, (64643691955 / 580608), 0, 0, 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate088 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
