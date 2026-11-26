import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 92).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [-39, -16, 6, -12, -31, -9, 8, 16, 44, 41, -15, 1]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 1, (1 / 11), (1 / 6), (11 / 7), (12 / 17), (11 / 18), (1 / 14), (-8 / 3), (6 / 11), (-5 / 4), (-10 / 27)],
  [(-19 / 506), (109 / 1782), (-3629 / 9702), (1059 / 2380), (19807 / 20349), (-1271 / 41769), (-8177 / 4536), (1357 / 5082), (172 / 165), (-206 / 27), (-1685 / 2592), (-143 / 486)],
  [(2909099 / 68282676), (3143821 / 6361740), (-38008304 / 211527855), (-207626663 / 799959888), (3139590137 / 2799859608), (662548855 / 1738592856), (148601687 / 87816960), (122402543 / 38419920), (66379 / 1069200), (-7432127 / 598752), (-1125215 / 5246208), (-130028 / 3750219)],
  [(-8864108921 / 100841097420), (-11577907905209 / 49893498214560), (9660057844889 / 7391629365120), (-7379485552610377 / 1602443649446640), (-1618666119420011 / 3729323402348544), (3449489800044131 / 1892701726755840), (3133147319 / 3655380960), (629082962539 / 152142883200), (3503579243 / 91808640), (-2527412238691 / 652998132864), (-2462930347417 / 14395080623616), (-365681144263 / 4373505397800)]
]
private def rotations : List ℚ := [(-472353019482514882667269 / 13750714632597022080), (30074011571793582245033 / 576879713800790400), (47232116113553566417 / 70815370728960), (-70901302186082808653 / 230234169765600), (-6537573447785415251 / 6142768909200), (2844167861471 / 40538880), (59117671246594 / 463777083), (10804875434118379 / 245370692448), (-284865611380877 / 19879569990), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate092 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
