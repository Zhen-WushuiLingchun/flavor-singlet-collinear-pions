import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 132).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, -133, 9, 36, 13, -10, 33, -1, 47]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(49 / 54), (7 / 67), -2, (7 / 8), (4 / 3), 0, 0, (-10 / 3), (5 / 16), (10 / 13), (11 / 13), (8 / 17), 0, (9 / 62)],
  [(-459803 / 227934), (7015 / 42344), (31 / 8), 0, 0, 0, (445 / 24), (-67759 / 20592), (90 / 403), (4306 / 6409), 0, (36 / 527), 0, (27085 / 760182)],
  [(375267971 / 114900444), 0, 0, 0, (445 / 18), 0, (-26124925 / 2712996), (-58254757685 / 19826574768), 0, (19377 / 198679), 0, (108340 / 6461547), 0, (-163836957481 / 18251246126736)],
  [0, 0, (13795 / 192), 0, (-26124925 / 2034747), (-350560853081 / 297398621520), (-350560853081 / 12903008976), (-58254757685 / 136583070624), 0, (58314005 / 2436003219), 0, (-163836957481 / 38783898019314), 0, 0],
  [(166994247095 / 2757610656), 0, (-26124925 / 700128), (-52934688815231 / 24267727516032), (-572465873081273 / 14716104202800), (51513865677693707 / 3023949183615360), (-51459178184613071 / 1663172050988448), (-1577830111898225 / 15071805260287776), 0, (-352740969456593 / 58486118213125512), 0, 0, 0, 0]
]
private def rotations : List ℚ := [(-27284063862816736039056595 / 12149771967159450624), 0, (29086630478620673 / 13007911488), 0, (112544483787634418315 / 2870820049578624), 0, (-680780720141619125975514959 / 22975218789898521129984), 0, 0, 0, 0, 0, 0, 0]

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

theorem fixtureChecksFast132 : ((fixtures.drop 132).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
