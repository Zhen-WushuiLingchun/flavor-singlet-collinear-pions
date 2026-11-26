import YMEYM.HiddenZerosFixtureArithmeticSound
import YMEYM.HiddenZerosFixtureArithmeticPoint060
import YMEYM.HiddenZerosFixtureArithmeticPoint061
import YMEYM.HiddenZerosFixtureArithmeticPoint062
import YMEYM.HiddenZerosFixtureArithmeticPoint063
import YMEYM.HiddenZerosFixtureArithmeticPoint064
import YMEYM.HiddenZerosFixtureArithmeticPoint066
import YMEYM.HiddenZerosFixtureArithmeticPoint072
import YMEYM.HiddenZerosFixtureArithmeticPoint073
import YMEYM.HiddenZerosFixtureArithmeticPoint074
import YMEYM.HiddenZerosFixtureArithmeticPoint075
import YMEYM.HiddenZerosFixtureArithmeticPoint076

/-! Transfer the exact arithmetic certificates to the frozen form factor. -/

namespace PionProjection.HiddenZeros

theorem fixtureChecksFast060 : ((fixtures.drop 60).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 60).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate060
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast061 : ((fixtures.drop 61).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 61).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate061
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast062 : ((fixtures.drop 62).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 62).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate062
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast063 : ((fixtures.drop 63).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 63).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate063
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast064 : ((fixtures.drop 64).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 64).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate064
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast066 : ((fixtures.drop 66).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 66).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate066
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast072 : ((fixtures.drop 72).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 72).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate072
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast073 : ((fixtures.drop 73).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 73).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate073
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast074 : ((fixtures.drop 74).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 74).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate074
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast075 : ((fixtures.drop 75).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 75).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate075
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast076 : ((fixtures.drop 76).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 76).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate076
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

end PionProjection.HiddenZeros
