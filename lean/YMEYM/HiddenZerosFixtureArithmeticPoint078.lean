import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 78).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [-40, -63, -5, 3, 9, 2, 23, 35, -10, 0, 10, 36]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(11 / 56), (-1 / 4), (1 / 3), (-6 / 7), (5 / 12), (4 / 11), (-5 / 4), 1, (3 / 2), (3 / 5), 2, (-12 / 49)],
  [(-851 / 5880), (211 / 1134), (146 / 483), (-24025 / 42504), (-135 / 506), (711 / 836), (5 / 32), (9 / 10), (28 / 15), (3453 / 10045), (3239 / 9996), (7363 / 9016)],
  [(-44790713 / 55989360), (36916255 / 119351232), (-144205 / 48576), (-44502067 / 8883336), (1971275 / 7075904), (370609 / 1019920), (-6259 / 6480), (1033996 / 271215), (-456401 / 17759560), (-273054991 / 565573680), (-41775473 / 35635740), (47961419 / 94938480)],
  [(3070395081911 / 1489204997280), (-2085106380073 / 87305426208), (-32816269847 / 29421608832), (-60161339978339 / 25923706448640), (-1378311556601 / 7079813436960), (-7726809366961 / 5642999097120), (7123414187 / 2517417630), (-4904729623 / 1441658400), (-4857698452433 / 4330597667760), (12005814548059 / 22891717648800), (-269763144866987 / 136939168613520), (-1106711383003 / 336272096160)]
]
private def rotations : List ℚ := [(-645027571169441428643 / 1113541026998400), (-7740235174389328679 / 48457389746304), (983047180329566376559 / 23985003362398848), (-24107451409427 / 1908898992), (1392940111375790221 / 158056836537600), (98099209273085 / 18828685512), (239471851805311 / 84092024016), 0, 0, 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate078 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
