import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 86).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 72, 15, -8, 0, -7, -3, -22, -47]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(36 / 17), (-4 / 5), -3, 0, (7 / 18), (9 / 23), -4, (-7 / 5), -6, 4, 0, (9 / 31)],
  [(-1291 / 850), 0, (-7 / 6), 0, (-7018 / 8487), (-5627 / 3335), (-1196 / 135), (71 / 155), 0, (36 / 31), 0, (-59 / 26350)],
  [(-9037 / 15300), 0, (7018 / 2829), 0, (-48244727 / 12552273), (-175126159 / 23447718), 0, (639 / 4805), 0, (-118 / 13175), 0, 0],
  [(4530119 / 3606975), 0, (48244727 / 4184091), (107842149866 / 23951035395), (9803831806 / 681718275), (-175126159 / 80764362), 0, (-4189 / 4084250), 0, 0, 0, 0]
]
private def rotations : List ℚ := [(-15860971721912147 / 8459140500), 0, (737719614972658 / 394207005), 0, (21762728641693411 / 6031367176500), 0, 0, 0, 0, 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate086 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
