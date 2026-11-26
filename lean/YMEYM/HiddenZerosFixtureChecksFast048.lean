import YMEYM.HiddenZerosFixtureEval

/-! Kernel reduction on a slice of the frozen fixture list. -/

namespace PionProjection.HiddenZeros

set_option maxHeartbeats 16000000 in
theorem fixtureChecksFast048 : ((fixtures.drop 48).take 2).all fixtureFastVerified = true := by
  decide +kernel

end PionProjection.HiddenZeros
