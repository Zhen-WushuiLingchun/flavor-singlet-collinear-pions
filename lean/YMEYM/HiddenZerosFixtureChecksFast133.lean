import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 133).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 0, -7, 42, -4, 7, 1, -8, -37]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(7 / 31), (11 / 38), (-2 / 7), (7 / 9), (-7 / 4), 1, 0, (5 / 6), (12 / 5), (-3 / 2), (5 / 12), -10, 0, (3 / 16)],
  [(39593 / 16492), (901 / 2772), (-1619 / 2268), (487 / 900), 0, (5 / 6), 0, (-287 / 660), (353 / 360), (-53 / 18), 0, (-15 / 8), 0, (-13431 / 292144)],
  [(-265336469 / 411442416), (110098507 / 319958100), 0, (487 / 1080), 0, (-287 / 660), 0, (91841 / 2178), 0, (-53 / 96), 0, (67155 / 146072), 0, (2573120821 / 3036836880)],
  [0, (110098507 / 383949720), 0, (-139769 / 594000), 0, (322294 / 1815), (-1474559 / 892980), (-45088867 / 4181760), 0, (237281 / 1752864), 0, (-2573120821 / 303683688), 0, (8620550795819 / 17218865109600)],
  [0, (-4514038787 / 30167478000), 0, (418389209 / 3702600), (-10423657571 / 125017200), (20715700937 / 228602880), (-351568780457 / 15945050880), (-8258062176323 / 267241645440), 0, (-136375403513 / 54663063840), 0, (-8620550795819 / 1721886510960), 0, (8620550795819 / 20662638131520)]
]
private def rotations : List ℚ := [(-3474239237206 / 109627749), 0, (233409319 / 28350), 0, (8492869 / 1922), 0, (1394631484982 / 29968785), 0, (-236832392013535387 / 8609432554800), 0, (8620550795819 / 737951361840), 0, 0, 0]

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

theorem fixtureChecksFast133 : ((fixtures.drop 133).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
