import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 134).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 92, -38, -11, -20, 11, -40]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(28 / 23), (-5 / 134), 1, 0, (-1 / 22), (6 / 7), (10 / 3), 0, (7 / 23), (5 / 22), 1, (-1 / 3), 0, (8 / 125)],
  [(266221 / 224986), (-1 / 1943), (-151 / 286), (-101 / 252), (53 / 88), 0, (70 / 69), 0, (10223 / 22264), (-197 / 462), 0, (-8 / 375), 0, (-101623 / 43533250)],
  [(-40725885041 / 54114982636), (34835261 / 420107688), (8630 / 9009), 0, (371 / 2024), 0, (51115 / 33396), (-5427 / 206668), (-201 / 484), (-788 / 28875), 0, (101623 / 130599750), 0, (1793092331 / 2580476927000)],
  [(1249558044226655 / 1656892538349048), 0, (8630 / 29601), 0, (541819 / 1959232), (-17336853 / 219894752), (-75912273 / 58693712), (-19257207 / 206668000), (-19484471 / 68183500), (20019731 / 20112361500), 0, (-1793092331 / 7741430781000), 0, (80479765071874237 / 5850901776045075750)],
  [(1249558044226655 / 5444075483146872), 0, (44112245 / 100288188), (9168699219 / 285423388096), (-1754965809783 / 11248825985936), (359000053719 / 1419320672000), (-1623264182339 / 5020146554500), (3402097054849 / 46998886550000), (-46414446097 / 79638328000), (-353239189207 / 1192180340274000), 0, (-80479765071874237 / 17552705328135227250), 0, 0]
]
private def rotations : List ℚ := [(1826554147958972131807 / 171488377719126468), 0, (-130460542676 / 15540525), 0, (-2616259168972721 / 4163258830500), 0, (-9823945849589863 / 57231291845250), 0, (-881860727844255258142402 / 605568333820665340125), 0, 0, 0, 0, 0]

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

theorem fixtureChecksFast134 : ((fixtures.drop 134).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
