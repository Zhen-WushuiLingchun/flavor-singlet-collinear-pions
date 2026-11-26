import YMEYM.HiddenZerosFixtureGeometry

/-! Exact geometric certificates on a slice of the frozen fixture list. -/

set_option maxHeartbeats 16000000

namespace PionProjection.HiddenZeros

private def point123 : Fixture := (fixtures.drop 123).headD ⟨"", 0, [], 0⟩

private theorem regular123 : fixturePrefixRegular point123.r point123.pairs = true := by
  decide +kernel

theorem fixtureChecksFast123 : ((fixtures.drop 123).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point123.r point123.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular123
  have h := fixtureFastVerified_of_skinny point123 ⟨6, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point123 && true) = true
  rw [h, Bool.true_and]

private def point124 : Fixture := (fixtures.drop 124).headD ⟨"", 0, [], 0⟩
private def charges124 : List ℚ := [2, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem regular124 : fixturePrefixRegular point124.r point124.pairs = true := by
  decide +kernel

theorem fixtureChecksFast124 : ((fixtures.drop 124).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point124.r point124.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular124
  have h := fixtureFastVerified_of_bulk point124 charges124 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point124 && true) = true
  rw [h, Bool.true_and]

private def point125 : Fixture := (fixtures.drop 125).headD ⟨"", 0, [], 0⟩
private def charges125 : List ℚ := [2, 0, 3, 0, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem regular125 : fixturePrefixRegular point125.r point125.pairs = true := by
  decide +kernel

theorem fixtureChecksFast125 : ((fixtures.drop 125).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point125.r point125.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular125
  have h := fixtureFastVerified_of_bulk point125 charges125 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point125 && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
