import YMEYM.HiddenZerosFixtureGeometry

/-! Exact geometric certificates on a slice of the frozen fixture list. -/

set_option maxHeartbeats 16000000

namespace PionProjection.HiddenZeros

private def point126 : Fixture := (fixtures.drop 126).headD ⟨"", 0, [], 0⟩
private def charges126 : List ℚ := [0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem regular126 : fixturePrefixRegular point126.r point126.pairs = true := by
  decide +kernel

theorem fixtureChecksFast126 : ((fixtures.drop 126).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point126.r point126.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular126
  have h := fixtureFastVerified_of_bulk point126 charges126 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point126 && true) = true
  rw [h, Bool.true_and]

private def point127 : Fixture := (fixtures.drop 127).headD ⟨"", 0, [], 0⟩

private theorem regular127 : fixturePrefixRegular point127.r point127.pairs = true := by
  decide +kernel

theorem fixtureChecksFast127 : ((fixtures.drop 127).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point127.r point127.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular127
  have h := fixtureFastVerified_of_skinny point127 ⟨0, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point127 && true) = true
  rw [h, Bool.true_and]

private def point137 : Fixture := (fixtures.drop 137).headD ⟨"", 0, [], 0⟩
private def charges137 : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 6, -27]

private theorem regular137 : fixturePrefixRegular point137.r point137.pairs = true := by
  decide +kernel

theorem fixtureChecksFast137 : ((fixtures.drop 137).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point137.r point137.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular137
  have h := fixtureFastVerified_of_bulk point137 charges137 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point137 && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
