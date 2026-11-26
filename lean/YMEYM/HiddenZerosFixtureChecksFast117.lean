import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 117).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 0, -182, 19, 26, 12, 26, 35, 64]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(128 / 157), (-1 / 16), (1 / 4), (11 / 17), (1 / 9), (-4 / 11), 0, (6 / 13), (2 / 3), (10 / 13), (3 / 5), (9 / 17), 0, (-1 / 26)],
  [(48635 / 308976), (-19 / 748), (-103 / 1224), (-1186 / 3553), 0, (-24 / 143), 0, (367 / 1131), (64 / 195), (853 / 2730), 0, (-9 / 442), 0, (-32639 / 2367560)],
  [(-75640511 / 1213348752), (-100915 / 7930296), 0, (-7116 / 46189), 0, (-1468 / 12441), 0, (36490 / 240149), 0, (-853 / 70980), 0, (-293751 / 40248520), 0, (-717471193 / 211418372880)],
  [0, (-100915 / 17182308), 0, (-435262 / 4018443), 0, (-13381 / 3499314), (27715166 / 673617945), (-589988159 / 816506600), 0, (-27841067 / 6463438800), 0, (-717471193 / 399345815440), 0, (192861630130991 / 3704631293383020)],
  [0, (-37035805 / 8969164776), 0, (-1380341095033 / 68319679217790), (263294077 / 19897637760), (-450701107949 / 215557742400), (-1325851968691 / 71915451808200), (8404408922857 / 89221309195200), 0, (-612002927629 / 577172157962400), 0, (192861630130991 / 6997636887501260), 0, (192861630130991 / 8026701135663210)]
]
private def rotations : List ℚ := [(52597297497053774 / 3611441929095), 0, (58679967092177 / 22048781040), 0, (1513032767349673 / 194249419650), 0, (-1072887693861649121 / 700851906097200), 0, (-268798196353661981983027 / 12280852737564711300), 0, (-14078898999562343 / 8820550698531), 0, 0, 0]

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

theorem fixtureChecksFast117 : ((fixtures.drop 117).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
