import YMEYM.HiddenZerosFixtureChecksFast106
import YMEYM.HiddenZerosFixtureGeometryAt14A
import YMEYM.HiddenZerosFixtureGeometryAt14B
import YMEYM.HiddenZerosFixtureChecksFast113
import YMEYM.HiddenZerosFixtureChecksFast114
import YMEYM.HiddenZerosFixtureChecksFast115
import YMEYM.HiddenZerosFixtureChecksFast116
import YMEYM.HiddenZerosFixtureChecksFast117
import YMEYM.HiddenZerosFixtureChecksFast118
import YMEYM.HiddenZerosFixtureChecksFast119
import YMEYM.HiddenZerosFixtureChecksFast120
import YMEYM.HiddenZerosFixtureChecksFast122
import YMEYM.HiddenZerosFixtureGeometryAt14C
import YMEYM.HiddenZerosFixtureGeometryAt14D
import YMEYM.HiddenZerosFixtureChecksFast128
import YMEYM.HiddenZerosFixtureChecksFast129
import YMEYM.HiddenZerosFixtureChecksFast130
import YMEYM.HiddenZerosFixtureChecksFast131
import YMEYM.HiddenZerosFixtureChecksFast132
import YMEYM.HiddenZerosFixtureChecksFast133
import YMEYM.HiddenZerosFixtureChecksFast134
import YMEYM.HiddenZerosFixtureChecksFast135
import YMEYM.HiddenZerosFixtureChecksFast136

/-! Assemble the independently verified slices in their frozen order. -/

namespace PionProjection.HiddenZeros

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem fixtureChecksAt14 : ((fixtures.drop 106).take 32).all fixtureFastVerified = true := by
  have hsplit : (fixtures.drop 106).take 32 =
    (fixtures.drop 106).take 1 ++
    (fixtures.drop 107).take 1 ++
    (fixtures.drop 108).take 1 ++
    (fixtures.drop 109).take 1 ++
    (fixtures.drop 110).take 1 ++
    (fixtures.drop 111).take 1 ++
    (fixtures.drop 112).take 1 ++
    (fixtures.drop 113).take 1 ++
    (fixtures.drop 114).take 1 ++
    (fixtures.drop 115).take 1 ++
    (fixtures.drop 116).take 1 ++
    (fixtures.drop 117).take 1 ++
    (fixtures.drop 118).take 1 ++
    (fixtures.drop 119).take 1 ++
    (fixtures.drop 120).take 1 ++
    (fixtures.drop 121).take 1 ++
    (fixtures.drop 122).take 1 ++
    (fixtures.drop 123).take 1 ++
    (fixtures.drop 124).take 1 ++
    (fixtures.drop 125).take 1 ++
    (fixtures.drop 126).take 1 ++
    (fixtures.drop 127).take 1 ++
    (fixtures.drop 128).take 1 ++
    (fixtures.drop 129).take 1 ++
    (fixtures.drop 130).take 1 ++
    (fixtures.drop 131).take 1 ++
    (fixtures.drop 132).take 1 ++
    (fixtures.drop 133).take 1 ++
    (fixtures.drop 134).take 1 ++
    (fixtures.drop 135).take 1 ++
    (fixtures.drop 136).take 1 ++
    (fixtures.drop 137).take 1
    := rfl
  rw [hsplit]
  simp only [List.all_append,
    fixtureChecksFast106,
    fixtureChecksFast107,
    fixtureChecksFast108,
    fixtureChecksFast109,
    fixtureChecksFast110,
    fixtureChecksFast111,
    fixtureChecksFast112,
    fixtureChecksFast113,
    fixtureChecksFast114,
    fixtureChecksFast115,
    fixtureChecksFast116,
    fixtureChecksFast117,
    fixtureChecksFast118,
    fixtureChecksFast119,
    fixtureChecksFast120,
    fixtureChecksFast121,
    fixtureChecksFast122,
    fixtureChecksFast123,
    fixtureChecksFast124,
    fixtureChecksFast125,
    fixtureChecksFast126,
    fixtureChecksFast127,
    fixtureChecksFast128,
    fixtureChecksFast129,
    fixtureChecksFast130,
    fixtureChecksFast131,
    fixtureChecksFast132,
    fixtureChecksFast133,
    fixtureChecksFast134,
    fixtureChecksFast135,
    fixtureChecksFast136,
    fixtureChecksFast137, Bool.true_and]

end PionProjection.HiddenZeros
