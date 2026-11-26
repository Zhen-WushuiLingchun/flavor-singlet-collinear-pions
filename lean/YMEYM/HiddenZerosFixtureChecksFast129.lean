import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 129).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, -41, 16, -21, 27, 2, 25, -49, 34, -9, 7, 3]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(49 / 48), (-7 / 54), 0, (-1 / 4), -6, 4, (1 / 2), (11 / 14), (5 / 6), 6, (1 / 4), (8 / 15), 0, (-3 / 26)],
  [0, (7 / 216), 0, (31 / 108), (33 / 2), (949 / 252), (-23 / 7), (-953 / 42), (-25 / 18), (291 / 125), 0, (-4 / 65), 0, (-1259 / 5616)],
  [0, (-217 / 5832), 0, (1159 / 13608), (-1021 / 1176), (-13877 / 1638), (-9209 / 2520), (43591 / 20160), 0, (-873 / 3250), 0, (-1259 / 10530), 0, (1259 / 22464)],
  [0, (-1159 / 104976), 0, (622657045 / 3560193), (-326749139 / 305760), (708551243 / 16380000), 0, (-43591 / 174720), 0, (-122123 / 234000), 0, (1259 / 42120), 0, (-39029 / 606528)],
  [0, (-622657045 / 27464346), 0, (-6261931435742687 / 38450084400000), 0, (-708551243 / 141960000), 0, (-54881069 / 113218560), 0, (122123 / 936000), 0, (-39029 / 1137240), 0, (-1459181 / 76422528)]
]
private def rotations : List ℚ := [(1887292960984409 / 38211264000), 0, (40155169382647 / 766584000), 0, (-2160920457285727 / 20697768000), 0, (8043372041 / 11321856), 0, (22377238121 / 10917504), 0, (-471315463 / 3639168), 0, 0, 0]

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

theorem fixtureChecksFast129 : ((fixtures.drop 129).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
