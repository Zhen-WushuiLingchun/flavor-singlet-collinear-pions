import YMEYM.HiddenZerosFixtureGeometry

/-! Exact geometric certificates on a slice of the frozen fixture list. -/

set_option maxHeartbeats 16000000

namespace PionProjection.HiddenZeros

private def point095 : Fixture := (fixtures.drop 95).headD ⟨"", 0, [], 0⟩
private def charges095 : List ℚ := [2, 0, 3, 0, -11, 0, 0, 0, 0, 0, 0, 0]

private theorem regular095 : fixturePrefixRegular point095.r point095.pairs = true := by
  decide +kernel

theorem fixtureChecksFast095 : ((fixtures.drop 95).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point095.r point095.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular095
  have h := fixtureFastVerified_of_bulk point095 charges095 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point095 && true) = true
  rw [h, Bool.true_and]

private def point096 : Fixture := (fixtures.drop 96).headD ⟨"", 0, [], 0⟩
private def charges096 : List ℚ := [0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem regular096 : fixturePrefixRegular point096.r point096.pairs = true := by
  decide +kernel

theorem fixtureChecksFast096 : ((fixtures.drop 96).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point096.r point096.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular096
  have h := fixtureFastVerified_of_bulk point096 charges096 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point096 && true) = true
  rw [h, Bool.true_and]

private def point097 : Fixture := (fixtures.drop 97).headD ⟨"", 0, [], 0⟩

private theorem regular097 : fixturePrefixRegular point097.r point097.pairs = true := by
  decide +kernel

theorem fixtureChecksFast097 : ((fixtures.drop 97).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point097.r point097.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular097
  have h := fixtureFastVerified_of_skinny point097 ⟨0, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point097 && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
