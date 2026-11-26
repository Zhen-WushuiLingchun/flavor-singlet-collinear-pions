import YMEYM.HiddenZerosFixtureChecksFast014
import YMEYM.HiddenZerosFixtureChecksFast020
import YMEYM.HiddenZerosFixtureChecksFast026

/-! Assemble the independently verified slices in their frozen order. -/

namespace PionProjection.HiddenZeros

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem fixtureChecksAt6 : ((fixtures.drop 14).take 18).all fixtureFastVerified = true := by
  have hsplit : (fixtures.drop 14).take 18 =
    (fixtures.drop 14).take 6 ++
    (fixtures.drop 20).take 6 ++
    (fixtures.drop 26).take 6
    := rfl
  rw [hsplit]
  simp only [List.all_append,
    fixtureChecksFast014,
    fixtureChecksFast020,
    fixtureChecksFast026, Bool.true_and]

end PionProjection.HiddenZeros
