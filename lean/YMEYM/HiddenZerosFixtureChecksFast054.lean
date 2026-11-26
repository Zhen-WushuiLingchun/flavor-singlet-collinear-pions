import YMEYM.HiddenZerosFixtureCertificates

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 54).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [-39, -33, -34, 30, 30, 21, 26, 12, -24, 11]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(4 / 25), (5 / 7), 1, (8 / 3), (6 / 5), (2 / 5), (-7 / 4), (10 / 9), (8 / 7), (1 / 10)],
  [(974 / 6825), (949 / 315), (17 / 24), (442 / 345), (-289 / 150), (-107 / 45), -22, (1403 / 5145), (247 / 1022), (2041 / 17500)],
  [(-36319 / 104000), (906137 / 854910), (1389323 / 289800), (-9298199 / 3477600), (-2680523 / 189000), (7742201 / 771750), (-242989 / 28080), (8408344489 / 20281590000), (-1990152317 / 15345330000), (-567127 / 1023750)]
]
private def rotations : List ℚ := [(-49034626380250159 / 40009788000), (7336798611763 / 2028600), (195596382861 / 225400), (13776134973 / 15184), (-553691654737 / 34492500), (117418986703 / 28105000), (-9074032 / 1875), 0, 0, 0]

private theorem checkRegular : fixtureRegular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : fixtureChargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : fixtureCurrentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => fixtureCandidateRotation point.r j charges currents).sum =
      point.value := by
  have hs : (List.range point.r).map (fun j => fixtureCandidateRotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem fixtureChecksFast054 : ((fixtures.drop 54).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
