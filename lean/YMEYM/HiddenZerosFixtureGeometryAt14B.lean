import YMEYM.HiddenZerosFixtureGeometry

/-! Exact geometric certificates on a slice of the frozen fixture list. -/

set_option maxHeartbeats 16000000

namespace PionProjection.HiddenZeros

private def point111 : Fixture := (fixtures.drop 111).headD ⟨"", 0, [], 0⟩

private theorem regular111 : fixturePrefixRegular point111.r point111.pairs = true := by
  decide +kernel

theorem fixtureChecksFast111 : ((fixtures.drop 111).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point111.r point111.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular111
  have h := fixtureFastVerified_of_skinny point111 ⟨0, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point111 && true) = true
  rw [h, Bool.true_and]

private def point112 : Fixture := (fixtures.drop 112).headD ⟨"", 0, [], 0⟩

private theorem regular112 : fixturePrefixRegular point112.r point112.pairs = true := by
  decide +kernel

theorem fixtureChecksFast112 : ((fixtures.drop 112).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point112.r point112.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular112
  have h := fixtureFastVerified_of_skinny point112 ⟨1, by decide +kernel⟩ hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point112 && true) = true
  rw [h, Bool.true_and]

private def point121 : Fixture := (fixtures.drop 121).headD ⟨"", 0, [], 0⟩
private def charges121 : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, -10, -26]

private theorem regular121 : fixturePrefixRegular point121.r point121.pairs = true := by
  decide +kernel

theorem fixtureChecksFast121 : ((fixtures.drop 121).take 1).all fixtureFastVerified = true := by
  have hreg : fixtureRegular point121.r point121.pairs = true :=
    (fixtureRegular_eq_fixturePrefixRegular _ _).trans regular121
  have h := fixtureFastVerified_of_bulk point121 charges121 hreg
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change (fixtureFastVerified point121 && true) = true
  rw [h, Bool.true_and]

end PionProjection.HiddenZeros
