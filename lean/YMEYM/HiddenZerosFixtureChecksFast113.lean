import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 113).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 272, -5, -9, -20, -43, -41, 1, -38, -42, -38, -37]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(168 / 157), (-2 / 39), 0, (8 / 9), (3 / 2), (2 / 5), (-2 / 17), -3, (-3 / 13), (11 / 8), (1 / 2), (3 / 4), 0, (3 / 160)],
  [0, (-16 / 351), 0, (2 / 3), (3397 / 5610), (-12 / 425), (-9942 / 5083), (-9691 / 3016), (367 / 728), (243 / 232), 0, (9 / 640), 0, (36769 / 979680)],
  [0, (-4 / 117), 0, (-1581251 / 1220175), (-384878761 / 155158575), (124344349 / 235851200), (-92659607 / 103184900), (-737697 / 263900), 0, (729 / 37120), 0, (36769 / 1306240), 0, (36769 / 1102140)],
  [0, (3162502 / 47586825), 0, (-122073184633343 / 76889142158400), (-647007821981 / 557167696800), (6415101233 / 82547920000), 0, (-2213091 / 42224000), 0, (2978289 / 75761920), 0, (36769 / 1469520), 0, (36769 / 1469520)],
  [0, (122073184633343 / 1499338272088800), 0, (-3443856607991925569 / 2112529180802040000), 0, (19245303699 / 13207667200000), 0, (-9041460331 / 86179184000), 0, (330921 / 9470240), 0, (36769 / 1959360), 0, (-58141018019 / 1195381044000)]
]
private def rotations : List ℚ := [(-825435646008214187 / 2064024602640), 0, (-825435646008214187 / 2067507904000), 0, (2808279629768056771961 / 8764166005056000), 0, (317904816789592829 / 699841265760), 0, (-31947370723 / 7053696), 0, (8668418799506767 / 298845261000), 0, 0, 0]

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

theorem fixtureChecksFast113 : ((fixtures.drop 113).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
