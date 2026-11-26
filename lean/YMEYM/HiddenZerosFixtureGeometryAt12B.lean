import YMEYM.HiddenZerosFixtureGeometry

/-! Exact geometric certificates on a slice of the frozen fixture list. -/

set_option maxHeartbeats 16000000

namespace PionProjection.HiddenZeros

private def point083 : Fixture := (fixtures.drop 83).headD ⟨"", 0, [], 0⟩

private theorem regular083 : fixturePrefixRegular point083.r point083.pairs = true := by
  decide +kernel

theorem fixtureChecksFast083 : ((fixtures.drop 83).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point083.r point083.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular083
  have h := fixtureFastVerified_of_skinny point083 ⟨0, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point083 && true) = true
  rw [h, Bool.true_and]

private def point091 : Fixture := (fixtures.drop 91).headD ⟨"", 0, [], 0⟩
private def charges091 : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 2, -18]

private theorem regular091 : fixturePrefixRegular point091.r point091.pairs = true := by
  decide +kernel

theorem fixtureChecksFast091 : ((fixtures.drop 91).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point091.r point091.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular091
  have h := fixtureFastVerified_of_bulk point091 charges091 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point091 && true) = true
  rw [h, Bool.true_and]

private def point093 : Fixture := (fixtures.drop 93).headD ⟨"", 0, [], 0⟩

private theorem regular093 : fixturePrefixRegular point093.r point093.pairs = true := by
  decide +kernel

theorem fixtureChecksFast093 : ((fixtures.drop 93).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point093.r point093.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular093
  have h := fixtureFastVerified_of_skinny point093 ⟨5, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point093 && true) = true
  rw [h, Bool.true_and]

private def point094 : Fixture := (fixtures.drop 94).headD ⟨"", 0, [], 0⟩
private def charges094 : List ℚ := [2, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem regular094 : fixturePrefixRegular point094.r point094.pairs = true := by
  decide +kernel

theorem fixtureChecksFast094 : ((fixtures.drop 94).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point094.r point094.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular094
  have h := fixtureFastVerified_of_bulk point094 charges094 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point094 && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
