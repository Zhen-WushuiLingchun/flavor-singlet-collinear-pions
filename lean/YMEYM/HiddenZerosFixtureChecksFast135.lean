import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 135).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 12, -14, 1, -9]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(7 / 6), 0, 0, (11 / 5), (2 / 5), -1, (-9 / 2), (4 / 19), 0, (7 / 11), (5 / 3), (5 / 16), 0, (-11 / 16)],
  [(29 / 51), (-129 / 115), (-32 / 45), (-107 / 5), (-44 / 35), (917 / 646), 0, (28 / 209), 0, (2249 / 4752), 0, (-55 / 256), 0, (-53 / 80)],
  [(18794 / 1035), (131128 / 1035), (21572 / 63), (1582806 / 79135), 0, (6419 / 7106), 0, (-104527 / 67716), (6785 / 1188), (103597 / 6912), 0, (-53 / 256), 0, (-119651 / 5520)],
  [(-346874893 / 492660), (23264909 / 87975), 0, (1582806 / 124355), 0, (69976241 / 15348960), (251045 / 33858), (-20528381 / 4333824), (3475277 / 9504), (8731969 / 933120), 0, (-119651 / 17664), 0, (160017799 / 4222800)],
  [0, (162854363 / 967725), 0, (716301394051 / 11845559880), (-239519999 / 83939625), (-2513882924233 / 12524751360), (-64673435339 / 26002944), (-111240483839 / 780088320), (20389832833 / 21811680), (535854112549 / 1337783040), 0, (160017799 / 13512960), 0, (-69302451929629 / 66834255600)]
]
private def rotations : List ℚ := [(851554711663 / 13260765), 0, (6108865499 / 325584), 0, (459563 / 1615), 0, (-56116319 / 6992), 0, (-1120124593 / 422280), 0, (-69302451929629 / 954775080), 0, 0, 0]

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

theorem fixtureChecksFast135 : ((fixtures.drop 135).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
