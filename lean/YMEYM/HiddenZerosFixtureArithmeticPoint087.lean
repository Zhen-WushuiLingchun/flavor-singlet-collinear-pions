import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 87).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, -87, 19, 20, 22, 11, 24, -9]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(10 / 9), (-3 / 2), 1, (1 / 18), 0, (-2 / 5), (-5 / 16), (7 / 27), (7 / 23), (-2 / 3), 0, (1 / 11)],
  [(347 / 846), (-101 / 126), 0, (-1 / 45), 0, (317 / 4320), (-4339 / 53406), (-4 / 8901), 0, (-2 / 33), 0, (1007 / 1782)],
  [0, (101 / 315), 0, (317 / 77760), 0, (-30173869 / 200806560), 0, (-4 / 97911), 0, (-1007 / 2673), 0, (168199 / 293139)],
  [0, (-32017 / 544320), 0, (90675860083 / 32530662720), (4408166003 / 200806560), (-262642719 / 40905040), 0, (-2014 / 7930791), 0, (-336398 / 879417), 0, (-336398 / 1465695)]
]
private def rotations : List ℚ := [(-18658547714 / 27581715), 0, (-96178081 / 102465), 0, (-96851327567 / 922185), 0, (264635136098 / 2638251), 0, (281228728 / 44415), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate087 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
