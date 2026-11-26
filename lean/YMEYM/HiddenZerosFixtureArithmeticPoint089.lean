import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 89).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 0, 51, 3, 6, -34, -26]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(117 / 89), (-11 / 124), (4 / 11), (1 / 4), (7 / 24), (-2 / 15), 0, (3 / 2), 1, -2, 0, (4 / 117)],
  [(115419 / 242792), (-293 / 109120), (1765 / 12936), (-19 / 120), 0, (-1 / 5), 0, (-21 / 8), 0, (-8 / 117), 0, (-1039567 / 52939692)],
  [(620617355 / 2284187136), (591631 / 23258928), 0, (-19 / 80), 0, (1349 / 2640), (-85 / 128), (-16339 / 45864), 0, (1039567 / 26469846), 0, (1367959787 / 67292230720)],
  [0, (591631 / 15505952), 0, (23505 / 62656), (218331 / 872960), (262806839 / 242161920), (3485969 / 36283520), (45032859563 / 166018874112), 0, (-1367959787 / 33646115360), 0, (415003060961477 / 2950629732610560)]
]
private def rotations : List ℚ := [(2770296257375 / 22080475648), 0, (8755 / 1274), 0, (8924682695 / 423517536), 0, (348829745685 / 13458446144), 0, (-35275260181725545 / 196708648840704), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate089 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
