import PionToolkit.TruncatedPhase

namespace PionToolkit.Examples.TruncatedPhase

open YMEYM.TruncatedPhase095

/-- Compose opposite-sign rational phase weights modulo the fourth power of the variable. -/
theorem oppositeSignPhaseWeights :
    q4 ℚ (3 / 2) * q4 ℚ (-2 / 3) = q4 ℚ (5 / 6) := by
  have hSum : (3 : ℚ) / 2 + (-2 / 3) = 5 / 6 := by norm_num
  rw [← q4_add, hSum]

/-- The same multiplicative equality fails before passing to the quotient. -/
theorem oppositeSignPhaseWeights_notPolynomialEquality :
    qPoly ℚ (3 / 2) * qPoly ℚ (-2 / 3) ≠ qPoly ℚ (5 / 6) := by
  intro h
  have hAtOne := congrArg (Polynomial.eval (1 : ℚ)) h
  norm_num [qPoly] at hAtOne

end PionToolkit.Examples.TruncatedPhase
