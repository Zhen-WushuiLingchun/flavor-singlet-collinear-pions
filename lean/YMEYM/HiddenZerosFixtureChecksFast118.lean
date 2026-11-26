import YMEYM.HiddenZerosFixtureCutShapes14

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 118).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, -71, 23, 10, 4, 6, 28]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(59 / 60), (12 / 97), (9 / 16), (9 / 17), (7 / 6), (8 / 3), (2 / 3), 0, (7 / 29), (1 / 9), 10, (-10 / 7), 0, (10 / 97)],
  [(2843 / 3492), (747 / 844288), (13169 / 24480), (1151 / 255), (-131 / 48), 0, (14 / 87), 0, (37297 / 8352), (2689 / 693), 0, (-100 / 679), 0, (3 / 50440)],
  [(140216101 / 175717440), (73647353 / 588890880), (-48343 / 53280), 0, (-917 / 1392), 0, (37297 / 12528), 0, (5009297 / 39872448), (26890 / 67221), 0, (-3 / 35308), 0, (-82433189 / 2963450880)],
  [(-11547892920043 / 39220132608000), 0, (-11669 / 53280), 0, (-4885907 / 400896), (-1537507 / 63667296), (36255407 / 425306112), (249125731 / 58014411840), (44798043877 / 1160288236800), (2689 / 11651640), 0, (82433189 / 2074415616), 0, (-1376478492461 / 4593348864000)],
  [(-80835250440301 / 1137383845632000), 0, (-62174099 / 15344640), (-432337049 / 21467980800), (-3430405320857 / 12252643780608), (-603889153837 / 16900198318080), (8402135469983 / 473397600614400), (3617065515043 / 90502482470400), (-22009604496599 / 36200992988160), (-221662845221 / 2053671459840), 0, (1376478492461 / 3215344204800), 0, 0]
]
private def rotations : List ℚ := [(-229415160781908177563 / 968313273984000), 0, (104064899579 / 1869966), 0, (13098540089 / 56710080), 0, (-46945844816548427 / 8121337136640), 0, (783906900658551859523 / 4196024187264000), 0, 0, 0, 0, 0]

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

theorem fixtureChecksFast118 : ((fixtures.drop 118).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
