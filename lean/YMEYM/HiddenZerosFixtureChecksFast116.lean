import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 116).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, -22, 6, 14, 21, -28, -7, -29, 45]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(5 / 3), (-11 / 34), (4 / 3), (1 / 2), (11 / 15), 0, (-1 / 2), (10 / 17), 2, (-5 / 9), (7 / 19), -1, 0, (-1 / 6)],
  [(2767 / 1836), (-869 / 4590), (26 / 17), 0, (-11 / 30), 0, (17 / 2), (112 / 765), (19 / 54), (6502 / 1197), 0, (1 / 6), 0, (-43 / 238)],
  [(106237 / 59670), 0, (-13 / 17), 0, (187 / 30), 0, (6472237 / 1395360), (-148051 / 52326), 0, (-3251 / 3591), 0, (43 / 238), 0, (-33053 / 417690)],
  [(-106237 / 119340), 0, 13, 0, (71194607 / 20930400), (-7142170981 / 527446080), (-30516548737 / 1318615200), (148051 / 313956), 0, (-139793 / 142443), 0, (33053 / 417690), 0, 0],
  [(106237 / 7020), 0, (84139081 / 11860560), (-96743952379 / 55381838400), (-2680911270959 / 89665833600), (78563880791 / 15823382400), (-657729018523 / 18460612800), (6366193 / 12453588), 0, (-107455303 / 249987465), 0, 0, 0, 0]
]
private def rotations : List ℚ := [(-8317235010119 / 2775371040), 0, (-2816537423 / 3745440), 0, (-17301587027 / 2965140), 0, (13299287348917 / 1387685520), 0, 0, 0, 0, 0, 0, 0]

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

theorem fixtureChecksFast116 : ((fixtures.drop 116).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
