import YMEYM.HiddenZerosFixtureGeometry

/-! Exact geometric certificates on a slice of the frozen fixture list. -/

set_option maxHeartbeats 16000000

namespace PionProjection.HiddenZeros

private def point098 : Fixture := (fixtures.drop 98).headD ⟨"", 0, [], 0⟩

private theorem regular098 : fixturePrefixRegular point098.r point098.pairs = true := by
  decide +kernel

theorem fixtureChecksFast098 : ((fixtures.drop 98).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point098.r point098.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular098
  have h := fixtureFastVerified_of_skinny point098 ⟨1, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point098 && true) = true
  rw [h, Bool.true_and]

private def point104 : Fixture := (fixtures.drop 104).headD ⟨"", 0, [], 0⟩
private def charges104 : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 16, 0, -12, -10]

private theorem regular104 : fixturePrefixRegular point104.r point104.pairs = true := by
  decide +kernel

theorem fixtureChecksFast104 : ((fixtures.drop 104).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point104.r point104.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular104
  have h := fixtureFastVerified_of_bulk point104 charges104 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point104 && true) = true
  rw [h, Bool.true_and]

private def point105 : Fixture := (fixtures.drop 105).headD ⟨"", 0, [], 0⟩
private def charges105 : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 20, -2, -24]

private theorem regular105 : fixturePrefixRegular point105.r point105.pairs = true := by
  decide +kernel

theorem fixtureChecksFast105 : ((fixtures.drop 105).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point105.r point105.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular105
  have h := fixtureFastVerified_of_bulk point105 charges105 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point105 && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
