import YMEYM.HiddenZerosFixtureGeometry

/-! Exact geometric certificates on a slice of the frozen fixture list. -/

set_option maxHeartbeats 16000000

namespace PionProjection.HiddenZeros

private def point107 : Fixture := (fixtures.drop 107).headD ⟨"", 0, [], 0⟩

private theorem regular107 : fixturePrefixRegular point107.r point107.pairs = true := by
  decide +kernel

theorem fixtureChecksFast107 : ((fixtures.drop 107).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point107.r point107.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular107
  have h := fixtureFastVerified_of_skinny point107 ⟨6, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point107 && true) = true
  rw [h, Bool.true_and]

private def point108 : Fixture := (fixtures.drop 108).headD ⟨"", 0, [], 0⟩
private def charges108 : List ℚ := [2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem regular108 : fixturePrefixRegular point108.r point108.pairs = true := by
  decide +kernel

theorem fixtureChecksFast108 : ((fixtures.drop 108).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point108.r point108.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular108
  have h := fixtureFastVerified_of_bulk point108 charges108 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point108 && true) = true
  rw [h, Bool.true_and]

private def point109 : Fixture := (fixtures.drop 109).headD ⟨"", 0, [], 0⟩
private def charges109 : List ℚ := [2, 0, 3, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem regular109 : fixturePrefixRegular point109.r point109.pairs = true := by
  decide +kernel

theorem fixtureChecksFast109 : ((fixtures.drop 109).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point109.r point109.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular109
  have h := fixtureFastVerified_of_bulk point109 charges109 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point109 && true) = true
  rw [h, Bool.true_and]

private def point110 : Fixture := (fixtures.drop 110).headD ⟨"", 0, [], 0⟩
private def charges110 : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem regular110 : fixturePrefixRegular point110.r point110.pairs = true := by
  decide +kernel

theorem fixtureChecksFast110 : ((fixtures.drop 110).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point110.r point110.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular110
  have h := fixtureFastVerified_of_bulk point110 charges110 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point110 && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
