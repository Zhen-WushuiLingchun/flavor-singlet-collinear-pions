import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 102).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, -63, 25, -2, 25, 6, 3]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(-11 / 15), (-3 / 2), (5 / 8), (3 / 11), (11 / 9), 0, (3 / 11), (11 / 23), (10 / 7), (3 / 5), 0, (1 / 17)],
  [(-3679 / 1920), (-439 / 660), (1711 / 2574), 0, (1 / 3), 0, (6546 / 9361), (8131 / 13685), 0, (3 / 85), 0, (83 / 867)],
  [(-9215539 / 2361216), 0, (1711 / 9438), 0, (2182 / 2553), (7184696 / 250640775), (-27840697 / 44558360), (8131 / 232645), 0, (83 / 1445), 0, (2303905 / 13122912)],
  [(-9215539 / 8657792), 0, (1866701 / 4015869), (131120702 / 1181592225), (1888676961 / 222791800), (-42920475817 / 323827881300), (10675560169 / 6916232400), (674873 / 11864895), 0, (460781 / 4374304), 0, 0]
]
private def rotations : List ℚ := [(543704927509 / 206788032), 0, (2820585043 / 6812784), 0, (-649330331 / 1974159), 0, (-18024040918585 / 6640193472), 0, 0, 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate102 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
