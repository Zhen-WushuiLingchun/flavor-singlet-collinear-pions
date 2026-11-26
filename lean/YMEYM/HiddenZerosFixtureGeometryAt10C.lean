import YMEYM.HiddenZerosFixtureGeometry

/-! Exact geometric certificates on a slice of the frozen fixture list. -/

set_option maxHeartbeats 16000000

namespace PionProjection.HiddenZeros

private def point069 : Fixture := (fixtures.drop 69).headD ⟨"", 0, [], 0⟩
private def charges069 : List ℚ := [2, 0, 3, 0, -11, 0, 0, 0, 0, 0]

private theorem regular069 : fixturePrefixRegular point069.r point069.pairs = true := by
  decide +kernel

theorem fixtureChecksFast069 : ((fixtures.drop 69).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point069.r point069.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular069
  have h := fixtureFastVerified_of_bulk point069 charges069 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point069 && true) = true
  rw [h, Bool.true_and]

private def point070 : Fixture := (fixtures.drop 70).headD ⟨"", 0, [], 0⟩
private def charges070 : List ℚ := [0, -6, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem regular070 : fixturePrefixRegular point070.r point070.pairs = true := by
  decide +kernel

theorem fixtureChecksFast070 : ((fixtures.drop 70).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point070.r point070.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular070
  have h := fixtureFastVerified_of_bulk point070 charges070 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point070 && true) = true
  rw [h, Bool.true_and]

private def point071 : Fixture := (fixtures.drop 71).headD ⟨"", 0, [], 0⟩

private theorem regular071 : fixturePrefixRegular point071.r point071.pairs = true := by
  decide +kernel

theorem fixtureChecksFast071 : ((fixtures.drop 71).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point071.r point071.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular071
  have h := fixtureFastVerified_of_skinny point071 ⟨0, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point071 && true) = true
  rw [h, Bool.true_and]

private def point077 : Fixture := (fixtures.drop 77).headD ⟨"", 0, [], 0⟩
private def charges077 : List ℚ := [0, 0, 0, 0, 0, 0, 0, 50, -19, -37]

private theorem regular077 : fixturePrefixRegular point077.r point077.pairs = true := by
  decide +kernel

theorem fixtureChecksFast077 : ((fixtures.drop 77).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point077.r point077.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular077
  have h := fixtureFastVerified_of_bulk point077 charges077 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point077 && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
