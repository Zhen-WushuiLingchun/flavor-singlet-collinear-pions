import YMEYM.HiddenZerosFixtureArithmeticSound
import YMEYM.HiddenZerosFixtureArithmeticPoint078
import YMEYM.HiddenZerosFixtureArithmeticPoint084
import YMEYM.HiddenZerosFixtureArithmeticPoint085
import YMEYM.HiddenZerosFixtureArithmeticPoint086
import YMEYM.HiddenZerosFixtureArithmeticPoint087
import YMEYM.HiddenZerosFixtureArithmeticPoint088
import YMEYM.HiddenZerosFixtureArithmeticPoint089
import YMEYM.HiddenZerosFixtureArithmeticPoint090
import YMEYM.HiddenZerosFixtureArithmeticPoint092
import YMEYM.HiddenZerosFixtureArithmeticPoint099
import YMEYM.HiddenZerosFixtureArithmeticPoint100
import YMEYM.HiddenZerosFixtureArithmeticPoint101
import YMEYM.HiddenZerosFixtureArithmeticPoint102
import YMEYM.HiddenZerosFixtureArithmeticPoint103

/-! Transfer the exact arithmetic certificates to the frozen form factor. -/

namespace PionProjection.HiddenZeros

theorem fixtureChecksFast078 : ((fixtures.drop 78).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 78).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate078
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast084 : ((fixtures.drop 84).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 84).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate084
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast085 : ((fixtures.drop 85).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 85).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate085
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast086 : ((fixtures.drop 86).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 86).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate086
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast087 : ((fixtures.drop 87).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 87).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate087
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast088 : ((fixtures.drop 88).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 88).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate088
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast089 : ((fixtures.drop 89).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 89).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate089
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast090 : ((fixtures.drop 90).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 90).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate090
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast092 : ((fixtures.drop 92).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 92).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate092
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast099 : ((fixtures.drop 99).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 99).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate099
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast100 : ((fixtures.drop 100).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 100).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate100
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast101 : ((fixtures.drop 101).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 101).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate101
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast102 : ((fixtures.drop 102).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 102).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate102
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

theorem fixtureChecksFast103 : ((fixtures.drop 103).take 1).all fixtureFastVerified = true := by
  let c := (fixtures.drop 103).headD ⟨"", 0, [], 0⟩
  have hc : FixtureArithmetic.Checked c := FixtureArithmetic.certificate103
  change (fixtureFastVerified c && true) = true
  rw [FixtureArithmetic.checked_sound c hc, Bool.true_and]

end PionProjection.HiddenZeros
