import YMEYM.HiddenZerosFixtureGeometry

/-! Exact geometric certificates on a slice of the frozen fixture list. -/

set_option maxHeartbeats 16000000

namespace PionProjection.HiddenZeros

private def point055 : Fixture := (fixtures.drop 55).headD ⟨"", 0, [], 0⟩

private theorem regular055 : fixturePrefixRegular point055.r point055.pairs = true := by
  decide +kernel

theorem fixtureChecksFast055 : ((fixtures.drop 55).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point055.r point055.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular055
  have h := fixtureFastVerified_of_skinny point055 ⟨4, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point055 && true) = true
  rw [h, Bool.true_and]

private def point056 : Fixture := (fixtures.drop 56).headD ⟨"", 0, [], 0⟩
private def charges056 : List ℚ := [2, 0, -2, 0, 0, 0, 0, 0, 0, 0]

private theorem regular056 : fixturePrefixRegular point056.r point056.pairs = true := by
  decide +kernel

theorem fixtureChecksFast056 : ((fixtures.drop 56).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point056.r point056.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular056
  have h := fixtureFastVerified_of_bulk point056 charges056 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point056 && true) = true
  rw [h, Bool.true_and]

private def point057 : Fixture := (fixtures.drop 57).headD ⟨"", 0, [], 0⟩
private def charges057 : List ℚ := [2, 0, 3, 0, -5, 0, 0, 0, 0, 0]

private theorem regular057 : fixturePrefixRegular point057.r point057.pairs = true := by
  decide +kernel

theorem fixtureChecksFast057 : ((fixtures.drop 57).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point057.r point057.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular057
  have h := fixtureFastVerified_of_bulk point057 charges057 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point057 && true) = true
  rw [h, Bool.true_and]

private def point058 : Fixture := (fixtures.drop 58).headD ⟨"", 0, [], 0⟩
private def charges058 : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem regular058 : fixturePrefixRegular point058.r point058.pairs = true := by
  decide +kernel

theorem fixtureChecksFast058 : ((fixtures.drop 58).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point058.r point058.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular058
  have h := fixtureFastVerified_of_bulk point058 charges058 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point058 && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
