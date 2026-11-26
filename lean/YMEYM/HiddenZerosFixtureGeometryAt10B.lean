import YMEYM.HiddenZerosFixtureGeometry

/-! Exact geometric certificates on a slice of the frozen fixture list. -/

set_option maxHeartbeats 16000000

namespace PionProjection.HiddenZeros

private def point059 : Fixture := (fixtures.drop 59).headD ⟨"", 0, [], 0⟩

private theorem regular059 : fixturePrefixRegular point059.r point059.pairs = true := by
  decide +kernel

theorem fixtureChecksFast059 : ((fixtures.drop 59).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point059.r point059.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular059
  have h := fixtureFastVerified_of_skinny point059 ⟨0, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point059 && true) = true
  rw [h, Bool.true_and]

private def point065 : Fixture := (fixtures.drop 65).headD ⟨"", 0, [], 0⟩
private def charges065 : List ℚ := [0, 0, 0, 0, 0, 0, 0, -8, -4, 12]

private theorem regular065 : fixturePrefixRegular point065.r point065.pairs = true := by
  decide +kernel

theorem fixtureChecksFast065 : ((fixtures.drop 65).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point065.r point065.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular065
  have h := fixtureFastVerified_of_bulk point065 charges065 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point065 && true) = true
  rw [h, Bool.true_and]

private def point067 : Fixture := (fixtures.drop 67).headD ⟨"", 0, [], 0⟩

private theorem regular067 : fixturePrefixRegular point067.r point067.pairs = true := by
  decide +kernel

theorem fixtureChecksFast067 : ((fixtures.drop 67).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point067.r point067.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular067
  have h := fixtureFastVerified_of_skinny point067 ⟨4, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point067 && true) = true
  rw [h, Bool.true_and]

private def point068 : Fixture := (fixtures.drop 68).headD ⟨"", 0, [], 0⟩
private def charges068 : List ℚ := [2, 0, -8, 0, 0, 0, 0, 0, 0, 0]

private theorem regular068 : fixturePrefixRegular point068.r point068.pairs = true := by
  decide +kernel

theorem fixtureChecksFast068 : ((fixtures.drop 68).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point068.r point068.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular068
  have h := fixtureFastVerified_of_bulk point068 charges068 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point068 && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
