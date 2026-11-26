import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 136).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -79, 18, 21, 34]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(58 / 41), (9 / 94), (-11 / 2), (-10 / 3), -7, (9 / 7), (11 / 19), (1 / 6), 0, 0, (1 / 4), 0, 0, (3 / 34)],
  [(-1642883 / 242802), (-27595 / 25944), (79 / 12), (-263 / 42), (-8068 / 1729), (53 / 399), (-623 / 456), 0, 0, (-11 / 48), (-69 / 44), 0, 0, (-113690 / 1736227)],
  [(9872037683 / 1250915904), (-2393021 / 1906884), (175519 / 259350), (90529 / 31122), (-1362367 / 331968), 0, (-623 / 1824), (101 / 1272), (-13837 / 34848), (-15601 / 98736), (-1381503 / 674696), 0, 0, (-355177394837 / 1308212319960)],
  [(1506173560299 / 1593924987200), (-137237820071 / 29437521750), (285243407 / 9172800), 0, (-1362367 / 1327872), (4932079 / 20301120), (4821583141 / 3333733920), (-62936053 / 52330080), (-39371119 / 22264968), (6050923341 / 13445341888), (72469649075 / 5327399616), 0, 0, (22705347673 / 13417562256)],
  [(6402033536057391611 / 183763611774288000), 0, (285243407 / 36691200), (-16810017641 / 20057506560), (344903065418683 / 47082990898944), (-3657171276161 / 3967143364800), (767806727291369 / 102238951858560), (5108551845059 / 1210080769920), (1342040915989 / 479465965440), (-5457369333403469 / 30392388617310720), (-500559274883491687 / 8864446680048960), 0, 0, (-2846732412274798031 / 23653002029804784000)]
]
private def rotations : List ℚ := [(-28546839317217251581 / 2916882726576000), 0, (-28044872889 / 276640), 0, (-707630719125 / 42486496), 0, (-364767184497599 / 14281999040), 0, (5381167398501 / 37584208), 0, (224891860569709044449 / 22084969215504000), 0, 0, 0]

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

theorem fixtureChecksFast136 : ((fixtures.drop 136).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
