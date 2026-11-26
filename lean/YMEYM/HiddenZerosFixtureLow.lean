import YMEYM.HiddenZerosFixtureAt4
import YMEYM.HiddenZerosFixtureAt6
import YMEYM.HiddenZerosFixtureAt8

/-! Assemble the independently verified slices in their frozen order. -/

namespace PionProjection.HiddenZeros

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem fixtureChecksThroughEight : (fixtures.take 54).all fixtureFastVerified = true := by
  have hsplit : fixtures.take 54 =
    fixtures.take 14 ++
    (fixtures.drop 14).take 18 ++
    (fixtures.drop 32).take 22
    := rfl
  rw [hsplit]
  simp only [List.all_append,
    fixtureChecksAt4,
    fixtureChecksAt6,
    fixtureChecksAt8, Bool.true_and]

theorem fixtureValuesThroughEight (c : Fixture) (hc : c ∈ fixtures.take 54) :
    Regular c.r (tableOfPairs c.r c.pairs) ∧ F c.r (tableOfPairs c.r c.pairs) = c.value :=
  fixtureFastVerified_sound c (List.all_eq_true.mp fixtureChecksThroughEight c hc)

end PionProjection.HiddenZeros
