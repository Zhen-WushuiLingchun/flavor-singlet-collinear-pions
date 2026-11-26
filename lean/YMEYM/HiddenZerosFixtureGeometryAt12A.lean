import YMEYM.HiddenZerosFixtureGeometry

/-! Exact geometric certificates on a slice of the frozen fixture list. -/

set_option maxHeartbeats 16000000

namespace PionProjection.HiddenZeros

private def point079 : Fixture := (fixtures.drop 79).headD ⟨"", 0, [], 0⟩

private theorem regular079 : fixturePrefixRegular point079.r point079.pairs = true := by
  decide +kernel

theorem fixtureChecksFast079 : ((fixtures.drop 79).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point079.r point079.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular079
  have h := fixtureFastVerified_of_skinny point079 ⟨5, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point079 && true) = true
  rw [h, Bool.true_and]

private def point080 : Fixture := (fixtures.drop 80).headD ⟨"", 0, [], 0⟩
private def charges080 : List ℚ := [2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem regular080 : fixturePrefixRegular point080.r point080.pairs = true := by
  decide +kernel

theorem fixtureChecksFast080 : ((fixtures.drop 80).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point080.r point080.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular080
  have h := fixtureFastVerified_of_bulk point080 charges080 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point080 && true) = true
  rw [h, Bool.true_and]

private def point081 : Fixture := (fixtures.drop 81).headD ⟨"", 0, [], 0⟩
private def charges081 : List ℚ := [2, 0, 3, 0, -5, 0, 0, 0, 0, 0, 0, 0]

private theorem regular081 : fixturePrefixRegular point081.r point081.pairs = true := by
  decide +kernel

theorem fixtureChecksFast081 : ((fixtures.drop 81).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point081.r point081.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular081
  have h := fixtureFastVerified_of_bulk point081 charges081 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point081 && true) = true
  rw [h, Bool.true_and]

private def point082 : Fixture := (fixtures.drop 82).headD ⟨"", 0, [], 0⟩
private def charges082 : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem regular082 : fixturePrefixRegular point082.r point082.pairs = true := by
  decide +kernel

theorem fixtureChecksFast082 : ((fixtures.drop 82).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point082.r point082.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular082
  have h := fixtureFastVerified_of_bulk point082 charges082 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point082 && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
