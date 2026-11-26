import YMEYM.HiddenZerosFixtureChecksFast054
import YMEYM.HiddenZerosFixtureGeometryAt10A
import YMEYM.HiddenZerosFixtureGeometryAt10B
import YMEYM.HiddenZerosFixtureArithmeticAt10
import YMEYM.HiddenZerosFixtureGeometryAt10C

/-! Assemble the independently verified slices in their frozen order. -/

namespace PionProjection.HiddenZeros

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem fixtureChecksAt10 : ((fixtures.drop 54).take 24).all fixtureFastVerified = true := by
  have hsplit : (fixtures.drop 54).take 24 =
    (fixtures.drop 54).take 1 ++
    (fixtures.drop 55).take 1 ++
    (fixtures.drop 56).take 1 ++
    (fixtures.drop 57).take 1 ++
    (fixtures.drop 58).take 1 ++
    (fixtures.drop 59).take 1 ++
    (fixtures.drop 60).take 1 ++
    (fixtures.drop 61).take 1 ++
    (fixtures.drop 62).take 1 ++
    (fixtures.drop 63).take 1 ++
    (fixtures.drop 64).take 1 ++
    (fixtures.drop 65).take 1 ++
    (fixtures.drop 66).take 1 ++
    (fixtures.drop 67).take 1 ++
    (fixtures.drop 68).take 1 ++
    (fixtures.drop 69).take 1 ++
    (fixtures.drop 70).take 1 ++
    (fixtures.drop 71).take 1 ++
    (fixtures.drop 72).take 1 ++
    (fixtures.drop 73).take 1 ++
    (fixtures.drop 74).take 1 ++
    (fixtures.drop 75).take 1 ++
    (fixtures.drop 76).take 1 ++
    (fixtures.drop 77).take 1
    := rfl
  rw [hsplit]
  simp only [List.all_append,
    fixtureChecksFast054,
    fixtureChecksFast055,
    fixtureChecksFast056,
    fixtureChecksFast057,
    fixtureChecksFast058,
    fixtureChecksFast059,
    fixtureChecksFast060,
    fixtureChecksFast061,
    fixtureChecksFast062,
    fixtureChecksFast063,
    fixtureChecksFast064,
    fixtureChecksFast065,
    fixtureChecksFast066,
    fixtureChecksFast067,
    fixtureChecksFast068,
    fixtureChecksFast069,
    fixtureChecksFast070,
    fixtureChecksFast071,
    fixtureChecksFast072,
    fixtureChecksFast073,
    fixtureChecksFast074,
    fixtureChecksFast075,
    fixtureChecksFast076,
    fixtureChecksFast077, Bool.true_and]

end PionProjection.HiddenZeros
