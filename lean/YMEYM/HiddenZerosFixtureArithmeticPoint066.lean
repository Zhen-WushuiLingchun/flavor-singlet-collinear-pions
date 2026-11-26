import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 66).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [42, 50, -19, -14, 1, -15, -2, 2, -21, -30]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(2 / 31), (4 / 15), (1 / 4), 3, (1 / 4), (7 / 10), (9 / 5), (1 / 4), (11 / 14), (-2 / 17)],
  [(12683 / 59520), (-1489 / 840), (59 / 44), (92 / 15), (33 / 10), (437 / 620), (2003 / 2800), (-869 / 5712), (31767 / 140182), (67271 / 229245)],
  [(-51623203 / 96243840), (-90329 / 4200), (2479 / 1240), (74349 / 12400), (3055603 / 3038000), (-173899 / 4426800), (51865031 / 88114400), (668888963 / 1658633424), (-9082239751 / 7805333760), (75859159 / 15894320)]
]
private def rotations : List ℚ := [(-478251586949271 / 473580800), (-29221972887 / 303800), (2464999490551 / 36521100), (4001397839 / 11214560), (1223475658939 / 2764389040), (-27246719253 / 520355584), (1593042339 / 3178864), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate066 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
