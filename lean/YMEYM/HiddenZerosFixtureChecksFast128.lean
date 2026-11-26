import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 128).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, -121, 13, -28, -20, 23, 3, 3, 53, 42, 17, 50, -41]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(35 / 31), 0, 1, (10 / 13), (1 / 10), (-4 / 5), (1 / 9), (3 / 2), (4 / 7), (11 / 34), (4 / 9), 2, 0, (-4 / 31)],
  [(35 / 31), 0, (-36 / 65), (-257 / 1820), (-1193 / 2880), (-1673 / 1350), (508 / 1449), (-69 / 406), (749 / 4488), (9491 / 12852), 0, (-8 / 31), 0, 0],
  [(-252 / 403), 0, (145241 / 2620800), (-99860557 / 19656000), (40084417 / 76507200), (-2831282477 / 6107752350), (9346849 / 86437197), (305051119 / 401779224), 0, (-9491 / 99603), 0, 0, 0, 0],
  [(145241 / 2321280), 0, (-757238521817 / 626593968000), (-22325086949954051 / 18586134711144000), (1335488502691303 / 3121696657094400), (-563977971974569 / 805203674837100), 0, (-305051119 / 3113788986), 0, 0, 0, 0, 0, 0],
  [(-757238521817 / 554983228800), 0, (-118964679802772017 / 504808597092800000), (-2560089743887950046047851 / 666472621463950549248000), 0, (563977971974569 / 6240328479987525), 0, 0, 0, 0, 0, 0, 0, 0]
]
private def rotations : List ℚ := [(2978218307020249489058779337 / 3593573387995558968000), 0, (-2978218307020249489058779337 / 3593573387995558968000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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

theorem fixtureChecksFast128 : ((fixtures.drop 128).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
