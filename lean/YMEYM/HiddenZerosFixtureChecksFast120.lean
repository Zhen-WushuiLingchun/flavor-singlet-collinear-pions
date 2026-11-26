import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 120).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -60, 11, 9, 40]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(16 / 11), (-2 / 7), (-5 / 3), (1 / 6), (-2 / 13), (-5 / 4), -1, (6 / 5), (2 / 15), 0, 2, (12 / 19), 0, (-1 / 2)],
  [(1487 / 1155), (1193 / 546), (50 / 57), (179 / 780), (-113 / 520), (-41 / 68), (44 / 195), 0, (4 / 15), (-155 / 608), (279 / 95), (-6 / 19), 0, (426 / 385)],
  [(16689947 / 5990985), (121538 / 164255), (489491 / 296400), (5427 / 11050), (326987 / 954720), 0, (88 / 195), (-47027 / 383040), (-131471 / 173280), (-1271 / 4800), (233647 / 62700), (5112 / 7315), 0, (397321 / 154440)],
  [(-540725866661 / 97133836800), (26232651463 / 13403208000), (2090774347 / 2630253600), 0, (326987 / 477360), (-38706011 / 338607360), (4039765 / 1351584), (26126087 / 172846800), (10794479 / 95304000), (58632377 / 70224000), (49619189 / 3730650), (397321 / 244530), 0, (-11934858281 / 5099526432)],
  [(34096679060076293 / 44175740472864000), 0, (2090774347 / 1315126800), (-9205619477 / 18623404800), (-22666673651 / 75057964800), (-987161740069 / 87312326400), (-2197807957063 / 1271164752000), (-135767905939 / 247170924000), (-2337467303449 / 90729408000), (24095481849953 / 419026608000), (6118868922787 / 580526446500), (-11934858281 / 8074250184), 0, (-3718307073432319 / 1938747230784000)]
]
private def rotations : List ℚ := [(957396928451612741 / 58008548095680), 0, (5278536230 / 365313), 0, (3971243 / 238), 0, (-23044618 / 507), 0, (-59674291405 / 1485876), 0, (40901377807755509 / 1077081794880), 0, 0, 0]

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

theorem fixtureChecksFast120 : ((fixtures.drop 120).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
