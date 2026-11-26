import YMEYM.HiddenZerosFixtureArithmeticAt12
import YMEYM.HiddenZerosFixtureGeometryAt12A
import YMEYM.HiddenZerosFixtureGeometryAt12B
import YMEYM.HiddenZerosFixtureGeometryAt12C
import YMEYM.HiddenZerosFixtureGeometryAt12D

/-! Assemble the independently verified slices in their frozen order. -/

namespace PionProjection.HiddenZeros

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem fixtureChecksAt12 : ((fixtures.drop 78).take 28).all fixtureFastVerified = true := by
  have hsplit : (fixtures.drop 78).take 28 =
    (fixtures.drop 78).take 1 ++
    (fixtures.drop 79).take 1 ++
    (fixtures.drop 80).take 1 ++
    (fixtures.drop 81).take 1 ++
    (fixtures.drop 82).take 1 ++
    (fixtures.drop 83).take 1 ++
    (fixtures.drop 84).take 1 ++
    (fixtures.drop 85).take 1 ++
    (fixtures.drop 86).take 1 ++
    (fixtures.drop 87).take 1 ++
    (fixtures.drop 88).take 1 ++
    (fixtures.drop 89).take 1 ++
    (fixtures.drop 90).take 1 ++
    (fixtures.drop 91).take 1 ++
    (fixtures.drop 92).take 1 ++
    (fixtures.drop 93).take 1 ++
    (fixtures.drop 94).take 1 ++
    (fixtures.drop 95).take 1 ++
    (fixtures.drop 96).take 1 ++
    (fixtures.drop 97).take 1 ++
    (fixtures.drop 98).take 1 ++
    (fixtures.drop 99).take 1 ++
    (fixtures.drop 100).take 1 ++
    (fixtures.drop 101).take 1 ++
    (fixtures.drop 102).take 1 ++
    (fixtures.drop 103).take 1 ++
    (fixtures.drop 104).take 1 ++
    (fixtures.drop 105).take 1
    := rfl
  rw [hsplit]
  simp only [List.all_append,
    fixtureChecksFast078,
    fixtureChecksFast079,
    fixtureChecksFast080,
    fixtureChecksFast081,
    fixtureChecksFast082,
    fixtureChecksFast083,
    fixtureChecksFast084,
    fixtureChecksFast085,
    fixtureChecksFast086,
    fixtureChecksFast087,
    fixtureChecksFast088,
    fixtureChecksFast089,
    fixtureChecksFast090,
    fixtureChecksFast091,
    fixtureChecksFast092,
    fixtureChecksFast093,
    fixtureChecksFast094,
    fixtureChecksFast095,
    fixtureChecksFast096,
    fixtureChecksFast097,
    fixtureChecksFast098,
    fixtureChecksFast099,
    fixtureChecksFast100,
    fixtureChecksFast101,
    fixtureChecksFast102,
    fixtureChecksFast103,
    fixtureChecksFast104,
    fixtureChecksFast105, Bool.true_and]

end PionProjection.HiddenZeros
