import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 119).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, -89, 21, -10, 13, 65]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(41 / 38), (1 / 20), (1 / 10), (1 / 3), (4 / 5), (11 / 17), -8, (10 / 23), 0, (6 / 11), (-7 / 6), (3 / 5), 0, (7 / 137)],
  [(43 / 2565), (143 / 1940), (27 / 80), (98 / 255), (522 / 85), (-13185 / 1564), 0, (60 / 253), 0, (61 / 396), 0, (21 / 685), 0, (132901 / 6143080)],
  [(48067927 / 114450300), (3625583 / 104876400), (309113 / 20400), (141671 / 82110), 0, (-39555 / 8602), 0, (31271 / 3142260), (2327 / 104940), (3951653 / 2712600), 0, (398703 / 30715400), 0, (1033656593 / 36050664980)],
  [(272762440216057 / 14849239723200), (-36888567367 / 47278281120), 0, (141671 / 150535), 0, (269106221 / 480765780), (-9595610219 / 8077179330), (-731123441 / 4056168864), (4293764111 / 10926352800), (19662998 / 167245353), 0, (3100969779 / 180253324900), 0, (58610034006067297 / 4114905240536014320)],
  [0, (-36888567367 / 86676848720), 0, (-92480637859 / 159854621850), (177118011328453 / 64476961956000), (-745133155138471133 / 45148201582968000), (-47111571696343063 / 5045975471037600), (-12488891010856613 / 7033586943091500), (2839890798286867 / 8137155404862000), (-1293708351479051 / 133838093738250), 0, (58610034006067297 / 6858175400893357200), 0, (914013001592465027533789 / 278249892365045288318400)]
]
private def rotations : List ℚ := [(-585761547121604477 / 39845459923920), 0, (-1040844077 / 267835), 0, (-1468803112959 / 2401944280), 0, (2417003705571 / 1802533249), 0, (-5333513094552124027 / 68581754008933572), 0, (11882169020702045357939257 / 662499743726298305520), 0, 0, 0]

private theorem checkRegular : fixtureRegular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : fixtureChargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : fixtureCurrentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => fixtureCandidateRotation point.r j charges currents).sum =
      point.value := by
  have hs : (List.range point.r).map (fun j => fixtureCandidateRotation point.r j charges currents) =
      rotations := by
    change (List.range 14).map (fun j => fixtureCandidateRotation 14 j charges currents) = rotations
    simp_rw [fixtureRotationWithShapes_eq 14 _ fixtureShapes14 fixtureSourceShapes14]
    decide +kernel
  rw [hs]
  decide +kernel

theorem fixtureChecksFast119 : ((fixtures.drop 119).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
