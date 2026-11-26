import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 85).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, -11, 16, -5, -33, -2, 14, 14, 7, 0]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, -3, 0, 0, 4, (7 / 27), (5 / 9), (5 / 11), (9 / 2), -5, 0, (-1 / 5)],
  [0, 0, 0, (217 / 198), (38 / 21), (26 / 11), (2081 / 528), (-203 / 286), 0, 1, 0, (-16 / 5)],
  [0, (-217 / 66), 0, (2965 / 4158), (2322395 / 33264), (88963 / 185328), 0, (203 / 1430), 0, 16, 0, 0],
  [0, (-2965 / 1386), 0, (298038415 / 864864), 0, (-88963 / 926640), 0, (1624 / 715), 0, 0, 0, (-1736 / 495)]
]
private def rotations : List ℚ := [(56781199 / 2574), 0, (56781199 / 38610), 0, (-21975104 / 585), 0, 0, 0, (4168136 / 297), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate085 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
