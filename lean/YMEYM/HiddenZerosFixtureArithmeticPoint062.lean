import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 62).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, -145, 21, 43, 24, 2, 55]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(47 / 43), (-8 / 97), (5 / 4), 0, (9 / 19), (3 / 10), (4 / 11), (1 / 4), 0, (1 / 12)],
  [(479835 / 383732), 0, (45 / 76), 0, (1583 / 15466), (641 / 11660), 0, (1 / 48), 0, (-49397 / 4604784)],
  [(4318515 / 7290908), 0, (7915 / 61864), (-83141 / 8010685), (-13884547 / 72282460), (641 / 139920), 0, (-49397 / 18419136), 0, 0]
]
private def rotations : List ℚ := [(-173341552783 / 58327264), 0, (89397397 / 14592), 0, (-4415963219609 / 1399854336), 0, 0, 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate062 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
