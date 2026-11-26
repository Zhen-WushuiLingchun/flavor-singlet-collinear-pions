import YMEYM.HiddenZerosFixtureLow
import YMEYM.HiddenZerosFixtureAt10
import YMEYM.HiddenZerosFixtureAt12
import YMEYM.HiddenZerosFixtureAt14

/-! Assemble the independently verified slices in their frozen order. -/

namespace PionProjection.HiddenZeros

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem fixtureChecksAll : (fixtures).all fixtureFastVerified = true := by
  have hsplit : fixtures =
    fixtures.take 54 ++
    (fixtures.drop 54).take 24 ++
    (fixtures.drop 78).take 28 ++
    (fixtures.drop 106).take 32
    := rfl
  rw [hsplit]
  simp only [List.all_append,
    fixtureChecksThroughEight,
    fixtureChecksAt10,
    fixtureChecksAt12,
    fixtureChecksAt14, Bool.true_and]

theorem fixtureValues : FixtureContract := by
  intro c hc
  exact fixtureFastVerified_sound c (List.all_eq_true.mp fixtureChecksAll c hc)

end PionProjection.HiddenZeros
