import YMEYM.HiddenZerosFixtureArithmetic

/-! Kernel checks of exact rational data for one frozen point. -/

namespace PionProjection.HiddenZeros.FixtureArithmetic

set_option maxHeartbeats 16000000

private def point : Fixture := (fixtures.drop 101).headD ⟨"", 0, [], 0⟩
private def charges : List ℚ := [0, 0, 0, 0, 0, -113, 25, 14, 14, 4, 29, 21]
private def currents : List (List ℚ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [(74 / 79), (1 / 16), (11 / 20), (7 / 26), 0, (9 / 16), (5 / 19), 4, (6 / 11), (3 / 4), 0, (1 / 104)],
  [(10521 / 16985), (-323 / 6500), 0, (63 / 416), 0, (-643 / 304), (1721 / 1254), (1779 / 1100), 0, (3 / 416), 0, (-71 / 14144)],
  [0, (-2907 / 104000), 0, (-4501 / 7904), 0, (156677 / 4012800), 0, (1779 / 114400), 0, (-213 / 56576), 0, (-255321941 / 78076648000)],
  [0, (10931 / 104000), 0, (-430165393 / 3964646400), (2696237 / 1655280), (-2375392979 / 1773657600), 0, (-126309 / 15558400), 0, (-765965823 / 312306592000), 0, (-2297897469 / 1249226368000)]
]
private def rotations : List ℚ := [(1032531192612643 / 443023152000), 0, (-157535492671 / 135632640), 0, (-237979148503 / 70946304), 0, (425312903844905237 / 195816233184000), 0, (8241026289657 / 624613184000), 0, 0, 0]

private theorem checkRegular : regular point.r point.pairs = true := by decide +kernel
private theorem checkCharges : chargesOK point.r point.pairs charges = true := by decide +kernel
private theorem checkCurrents : currentsOK point.r point.pairs currents = true := by decide +kernel

private theorem checkValue :
    ((List.range point.r).map fun j => rotation point.r j charges currents).sum = point.value := by
  have hs : (List.range point.r).map (fun j => rotation point.r j charges currents) =
      rotations := by decide +kernel
  rw [hs]
  decide +kernel

theorem certificate101 : Checked point :=
  ⟨by decide +kernel, charges, currents, checkRegular, checkCharges, checkCurrents, checkValue⟩

end PionProjection.HiddenZeros.FixtureArithmetic
