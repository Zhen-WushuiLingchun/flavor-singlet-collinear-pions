import YMEYM.HiddenZerosFixtureChecksFast000

/-! Assemble the independently verified slices in their frozen order. -/

namespace PionProjection.HiddenZeros

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem fixtureChecksAt4 : (fixtures.take 14).all fixtureFastVerified = true := by
  have hsplit : fixtures.take 14 =
    fixtures.take 14
    := rfl
  rw [hsplit]
  simp only [List.all_append,
    fixtureChecksFast000]

end PionProjection.HiddenZeros
