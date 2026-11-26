import YMEYM.HiddenZerosFixtureChecksFast032
import YMEYM.HiddenZerosFixtureChecksFast034
import YMEYM.HiddenZerosFixtureChecksFast036
import YMEYM.HiddenZerosFixtureChecksFast038
import YMEYM.HiddenZerosFixtureChecksFast040
import YMEYM.HiddenZerosFixtureChecksFast042
import YMEYM.HiddenZerosFixtureChecksFast044
import YMEYM.HiddenZerosFixtureChecksFast046
import YMEYM.HiddenZerosFixtureChecksFast048
import YMEYM.HiddenZerosFixtureChecksFast050
import YMEYM.HiddenZerosFixtureChecksFast052

/-! Assemble the independently verified slices in their frozen order. -/

namespace PionProjection.HiddenZeros

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem fixtureChecksAt8 : ((fixtures.drop 32).take 22).all fixtureFastVerified = true := by
  have hsplit : (fixtures.drop 32).take 22 =
    (fixtures.drop 32).take 2 ++
    (fixtures.drop 34).take 2 ++
    (fixtures.drop 36).take 2 ++
    (fixtures.drop 38).take 2 ++
    (fixtures.drop 40).take 2 ++
    (fixtures.drop 42).take 2 ++
    (fixtures.drop 44).take 2 ++
    (fixtures.drop 46).take 2 ++
    (fixtures.drop 48).take 2 ++
    (fixtures.drop 50).take 2 ++
    (fixtures.drop 52).take 2
    := rfl
  rw [hsplit]
  simp only [List.all_append,
    fixtureChecksFast032,
    fixtureChecksFast034,
    fixtureChecksFast036,
    fixtureChecksFast038,
    fixtureChecksFast040,
    fixtureChecksFast042,
    fixtureChecksFast044,
    fixtureChecksFast046,
    fixtureChecksFast048,
    fixtureChecksFast050,
    fixtureChecksFast052, Bool.true_and]

end PionProjection.HiddenZeros
