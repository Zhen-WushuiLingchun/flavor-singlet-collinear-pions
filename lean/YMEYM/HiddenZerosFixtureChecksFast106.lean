import YMEYM.HiddenZerosFixtureCertificates

/-! Exact arithmetic certificate for one point of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 106).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [57, 89, -12, -14, -9, -23, -28, -4, 1, -5, -25, 22, -46, -3]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(-3 / 119), -2, (9 / 26), 0, 4, (10 / 19), (2 / 3), (-7 / 13), 2, (-5 / 2), 0, (5 / 2), (5 / 14), (-1 / 21)],
  [(2372 / 6851), (-623 / 286), (2413 / 936), (-43 / 3), 12, (-2300 / 2223), (76 / 39), (-107 / 26), (-1 / 14), (-71 / 6), (-15 / 14), (-745 / 4032), (409 / 3417), (4708 / 11305)],
  [(10127587189 / 2164970808), (-3187663 / 635778), (31645 / 702), (3506 / 20007), (173894 / 11115), (-30131 / 15561), (115 / 21), (18425 / 819), (-9455 / 3192), (960077 / 334656), (-10128743 / 57405600), (49329155081 / 36211452480), (899181 / 4535300), (167211839 / 859115400)],
  [(-261263692831 / 31271800560), (1191760547 / 194548068), (1703825107 / 29910465), (434222 / 420147), (-122819 / 11115), (106268 / 10773), (18075163 / 2614248), (-331324534 / 17386425), (14786215497 / 17602789400), (-7293766631 / 384333824), (178729028258189 / 9952572868318080), (18527034652471 / 26656337635200), (-456448504755091 / 130547739722400), (-67134034402613 / 5968167294375)],
  [(-59220810978911 / 2280056098320), (28612121806417 / 11276006021280), (-87871326947 / 3320841888), (958729586 / 10503675), (-302788812307 / 7947313920), (-13630245603677 / 927600546600), (20814900422701577 / 2422002999124800), (9949216604933581 / 395429061081600), (17216721176345330963 / 12540241814080780800), (-1446002438753587559417 / 144283870668131251200), (-30204409468173386021161 / 951266914753842086400), (-2055026678530132171493687 / 76459356857902898880000), (95107013093432725019 / 1074843057047760000), (-4850232176750347 / 31416432637590000)]
]
private def rotations : List ℚ := [(-110227026471593395891313639 / 118266509819858400), (-883485907781610712883 / 666537244813440), (-3037492827560626370389 / 1852232771450880), (-191917653152584175393497 / 354996439586006400), (954758504811366373516547 / 360631303706419200), (3833295626857739908416277 / 265494833835253102080), (222804112193629693780337489 / 1905943388341927334400), (34180570026782653072554727 / 4637426209424980171200), (-30859856705535836032110103947869 / 17432733363601860944640000), (95107013093432725019 / 586278031116960), (-780887380456805867 / 48960674240400), 0, 0, 0]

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

theorem fixtureChecksFast106 : ((fixtures.drop 106).take 1).all fixtureFastVerified = true := by
  have h := fixtureCheckedCertificate point charges currents checkRegular checkCharges checkCurrents checkValue
  change (fixtureFastVerified point && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
