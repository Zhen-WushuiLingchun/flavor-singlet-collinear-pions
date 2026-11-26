import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 90).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 20, 4, -17, -7]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(9 / 7), (4 / 55), (-7 / 8), (-3 / 2), 3, (9 / 8), (11 / 7), 0, (1 / 2), -10, 0, (1 / 15)],
  [(-2377 / 1463), (-8011 / 24640), (127 / 112), (-37 / 116), (80 / 49), 0, (11 / 14), (-189 / 44), (-609 / 20), (-2 / 3), 0, (-71 / 2310)],
  [(2797527 / 1287440), (-9582823 / 7145600), (-774481 / 2364544), 0, (40 / 49), (81 / 11), (-66585 / 2464), (-9051 / 440), (-7079 / 290), (71 / 231), 0, (27599903 / 36516480)],
  [(-5836786860869 / 951315164800), 0, (-774481 / 4729088), (-4773969 / 500192), (-1418337 / 24200), (-3606107 / 98560), (-20038955 / 214368), (-1501019 / 280720), (29460643 / 9697600), (-27599903 / 3651648), 0, (45283153 / 25105080)]
]
private def rotations : List ℚ := [(-8454896020631 / 4077064992), 0, (171352469 / 760032), 0, (1449607 / 19404), 0, (469198351 / 1369368), 0, (769813601 / 537966), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate090 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
