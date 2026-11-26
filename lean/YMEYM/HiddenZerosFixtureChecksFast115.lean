import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 115).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 122, 47, -26, -31, -36, -24, -18, -5, -29]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(23 / 29), (11 / 36), (-2 / 3), (11 / 29), 0, 0, (3 / 8), (11 / 19), (3 / 20), (5 / 16), (6 / 23), (2 / 5), 0, (-3 / 22)],
  [(-709 / 1218), (1031 / 6496), 0, 0, 0, (61 / 152), (1201 / 7600), (14213 / 51680), (3 / 6256), (3331 / 90160), 0, (-3 / 55), 0, (-8803 / 141636)],
  [0, 0, 0, (671 / 4408), 0, (-51627 / 217600), (22604283 / 1164867200), (1729963 / 21599200), 0, (-9993 / 1983520), 0, (-8803 / 354090), 0, (123889765 / 690050592)],
  [0, (62891 / 987392), 0, (-567897 / 6310400), 0, (-2739353246569 / 9458721664000), 0, (-5189889 / 475182400), 0, (-29322793 / 12769901760), 0, (24777953 / 345025296), 0, 0],
  [0, (-53227437 / 1413529600), 0, (-452754221323363 / 3977392459712000), 0, (967294882797 / 3715926368000), 0, (-15228864289 / 3059224291200), 0, (82535361443 / 12442992274944), 0, 0, 0, (7557275665 / 104887689984)]
]
private def rotations : List ℚ := [(544292805259170641 / 197498108344320), 0, (4853733360019 / 663558280), 0, (-42727414768247257 / 16498713073920), 0, (-110466200395641916307 / 16076346019227648), 0, 0, 0, (-1775959781275 / 2913546944), 0, 0, 0]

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

theorem fixtureChecksFast115 : ((fixtures.drop 115).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
