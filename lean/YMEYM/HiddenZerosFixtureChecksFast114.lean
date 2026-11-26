import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 114).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, -3, -25, 7, -30, 13, 12, 10, 17, 16, -17]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(18 / 23), (1 / 3), (7 / 23), 0, 0, (11 / 9), -2, (-3 / 8), (3 / 5), (1 / 16), (3 / 2), (-7 / 6), 0, (-4 / 33)],
  [(181 / 690), 0, 0, 0, (-4 / 7), (-487 / 300), (299 / 60), (53 / 600), (2997 / 3280), (-167 / 336), 0, (14 / 99), 0, (559 / 7590)],
  [0, 0, (-4 / 23), 0, (-135559 / 151200), (31463 / 9000), (1962997 / 557600), (225923 / 688800), 0, (167 / 2772), 0, (-3913 / 45540), 0, 0],
  [(-362 / 2415), 0, (-135559 / 496800), 0, (423740983 / 711358200), (-16739193283 / 3688524000), 0, (-225923 / 5682600), 0, (-93353 / 2550240), 0, 0, 0, 0],
  [(-24536179 / 104328000), 0, (18423521 / 101622600), (26295576073 / 163612386000), (1235892075431 / 1024355808000), (16739193283 / 30430323000), 0, (126290957 / 5227992000), 0, 0, 0, 0, 0, 0]
]
private def rotations : List ℚ := [(-495948407709143 / 64161720000), 0, (9099970783654 / 2205559125), 0, (2543441834031293 / 705778920000), 0, 0, 0, 0, 0, 0, 0, 0, 0]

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

theorem fixtureChecksFast114 : ((fixtures.drop 114).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
