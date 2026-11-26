import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 130).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, -1, -16, 30, -26, -19, 13, -17, 24, -6, 12]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(-14 / 5), (2 / 25), -3, 0, (1 / 4), (3 / 17), (1 / 4), (12 / 17), (2 / 11), 3, (9 / 4), (5 / 12), 0, (9 / 13)],
  [(-9 / 20), 0, (-3 / 4), 0, (191 / 272), (-111 / 68), (995 / 17204), (5598 / 2431), (56 / 11), (209 / 108), 0, (15 / 52), 0, (-4551 / 1300)],
  [(-9 / 80), 0, (-573 / 272), 0, (384601 / 206448), (7304379 / 894608), (-40433407 / 8946080), (21814211 / 9451728), 0, (209 / 156), 0, (-1517 / 1040), 0, 0],
  [(-1719 / 5440), 0, (-384601 / 68816), 0, (6669345901 / 80514720), (-8426259713 / 7608641040), 0, (21814211 / 13652496), 0, (-317053 / 46800), 0, 0, 0, 0],
  [(-1153803 / 1376320), 0, (-6669345901 / 26838240), (-491119124021 / 4426845696), (2455595620105 / 170433559296), (-8426259713 / 10990259280), 0, (-33092158087 / 4095748800), 0, 0, 0, 0, 0, 0]
]
private def rotations : List ℚ := [(362127827116271 / 1646892000), 0, (-19059359321909 / 196254630), 0, (-28913048091335953 / 235505556000), 0, 0, 0, 0, 0, 0, 0, 0, 0]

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

theorem fixtureChecksFast130 : ((fixtures.drop 130).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
