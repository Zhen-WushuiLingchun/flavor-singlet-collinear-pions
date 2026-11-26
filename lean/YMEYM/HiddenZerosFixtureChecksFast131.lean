import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 131).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 113, -11, -1, -49, 9, 9, -11, -28, -37]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 0, (10 / 19), (5 / 17), 0, (9 / 19), (9 / 19), (-11 / 6), (9 / 10), (-2 / 7), (6 / 5), (6 / 11), 0, (5 / 27)],
  [(677 / 1406), (781 / 18734), 0, (45 / 323), 0, (-391 / 2736), (-789 / 38), (-503 / 210), (2427 / 2590), (-41 / 203), 0, (10 / 99), 0, (70 / 1431)],
  [0, (7029 / 355946), 0, (-115 / 2736), 0, (-258896 / 1995), (-34383899 / 2362080), (-19344157 / 10976790), 0, (-205 / 5481), 0, (140 / 5247), 0, (365977 / 29173797)],
  [0, (-17963 / 3015072), 0, (-258896 / 6783), 0, (-456476987681699 / 5395838706720), 0, (-19344157 / 59274666), 0, (-410 / 41499), 0, (731954 / 106970589), 0, (365977 / 61589127)],
  [0, (-101098888 / 18687165), 0, (-5154035560643147 / 191797539484320), (-16404443686247 / 191406440610), (-1858698729887719 / 20812520725920), 0, (-135409099 / 1570778649), 0, (-15005057 / 5922280791), 0, (731954 / 225826799), 0, (-143097007 / 79819508592)]
]
private def rotations : List ℚ := [(1598922584770447 / 254365418628), 0, (7395571622435 / 110355534), 0, (-51769001357045 / 525128346), 0, (7384873793600498722 / 294409268722305), 0, (32389330477 / 155742620), 0, (-11018469539 / 1108604286), 0, 0, 0]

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

theorem fixtureChecksFast131 : ((fixtures.drop 131).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
