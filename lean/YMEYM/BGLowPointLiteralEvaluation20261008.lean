import YMEYM.BGCommonDenominator20261008
import YMEYM.LowPointCoefficientSeeds20261008

/-! Direct finite evaluation of the literal root-amputated BG recursion, not
of a replacement amplitude. Its actual directed phase and zeta2 are retained.
All two three-point orders and all six four-point orders are covered. -/
noncomputable section
namespace YMEYM.BGLowPointLiteralEvaluation20261008
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MvPolynomial
open scoped BigOperators
open YMEYM.DiskPeriodBG
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.BGCommonPairDictionary20261008 YMEYM.BGRawPhase20261008
open YMEYM.LowPointIntegralDictionary20261008 YMEYM.LowPointCoefficientSeeds20261008

variable {K : Type*} [Field K]

theorem literal_numer_three_forward (s : ℕ → ℕ → K) : numer s [1,2] [1,2] = (1,0) := by
  simp only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, phi_single]
  norm_num

theorem literal_numer_three_reverse (s : ℕ → ℕ → K) : numer s [1,2] [2,1] = (-1,0) := by
  simp only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, phi_single]
  norm_num

theorem literal_numer_four_123 (s : ℕ → ℕ → K) :
    numer s [1,2,3] [1,2,3] = (1 / sp s 1 2 + 1 / sp s 2 3, -(sp s 1 2 + sp s 2 3)) := by
  simp (config := { decide := true, maxSteps := 4000000 }) only
    [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil,
    phi_single, phi_zero_of_not_perm, phi_pair, kdot]
  norm_num [sp]
  constructor <;> ring

theorem literal_numer_four_132 (s : ℕ → ℕ → K) :
    numer s [1,2,3] [1,3,2] = (-1 / sp s 2 3, sp s 1 2) := by
  simp (config := { decide := true, maxSteps := 4000000 }) only
    [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil,
    phi_single, phi_zero_of_not_perm, phi_pair_swap, kdot]
  norm_num [sp]


theorem literal_numer_four_213 (s : ℕ → ℕ → K) :
    numer s [1,2,3] [2,1,3] = (-1 / sp s 1 2, sp s 2 3) := by
  simp (config := { decide := true, maxSteps := 4000000 }) only
    [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil,
    phi_single, phi_zero_of_not_perm, phi_pair_swap, kdot]
  norm_num [sp]


theorem literal_numer_four_231 (s : ℕ → ℕ → K) :
    numer s [1,2,3] [2,3,1] = (-1 / sp s 2 3, sp s 1 2) := by
  simp (config := { decide := true, maxSteps := 4000000 }) only
    [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil,
    phi_single, phi_zero_of_not_perm, phi_pair, kdot]
  norm_num [sp]
  ring

theorem literal_numer_four_312 (s : ℕ → ℕ → K) :
    numer s [1,2,3] [3,1,2] = (-1 / sp s 1 2, sp s 2 3) := by
  simpa only [neg_div] using numer_four s

theorem literal_numer_four_321 (s : ℕ → ℕ → K) :
    numer s [1,2,3] [3,2,1] = (1 / sp s 1 2 + 1 / sp s 2 3, -(sp s 1 2 + sp s 2 3)) := by
  simp (config := { decide := true, maxSteps := 4000000 }) only
    [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil,
    phi_single, phi_zero_of_not_perm, phi_pair_swap, kdot]
  norm_num [sp]
  constructor <;> ring

/-- Natural finite labels are exactly the already accepted original four-point word. -/
theorem integrandWord_four (Q : Equiv.Perm (CommonPoint 1)) : integrandWord Q = fourWord Q := rfl

theorem domainWord_three : domainWord 0 = [1,2] := rfl
theorem domainWord_four : domainWord 1 = [1,2,3] := rfl

theorem rawPhase_three : rawPhase 0 = -1 := by norm_num [rawPhase]
theorem rawPhase_four : rawPhase 1 = 1 := by norm_num [rawPhase]

theorem bg_pair01 (q : CommonParameter 1) : sp (bgTable q) 1 2 = q pair01 := by
  simpa [finiteLabel, pair01] using bgTable_pair q pair01

theorem bg_pair12 (q : CommonParameter 1) : sp (bgTable q) 2 3 = q pair12 := by
  simpa [finiteLabel, pair12] using bgTable_pair q pair12

/-- Complete six-word enumeration, grouped only by their proved literal values. -/
theorem fourWord_classes (Q : Equiv.Perm (CommonPoint 1)) :
    (fourWord Q = [1,2,3] ∨ fourWord Q = [3,2,1]) ∨
    (fourWord Q = [3,1,2] ∨ fourWord Q = [2,1,3]) ∨
    (fourWord Q = [1,3,2] ∨ fourWord Q = [2,3,1]) := by
  have hc := fourWord_cases Q
  tauto

theorem raw_BG_four_same (q : CommonParameter 1) (Q : Equiv.Perm (CommonPoint 1))
    (hQ : fourWord Q = [1,2,3] ∨ fourWord Q = [3,2,1]) :
    rawBGCoefficient q Q 0 = 1 / q pair01 + 1 / q pair12 ∧
      rawBGCoefficient q Q 1 = 0 ∧
      rawBGCoefficient q Q 2 = -riemannZeta 2 * (q pair01 + q pair12) := by
  rcases hQ with hQ | hQ
  all_goals
    simp [rawBGCoefficient, rawBGPair, domainWord_four, integrandWord_four, hQ,
      literal_numer_four_123, literal_numer_four_321, rawPhase_four, bg_pair01, bg_pair12]
  all_goals ring

theorem raw_BG_four_s (q : CommonParameter 1) (Q : Equiv.Perm (CommonPoint 1))
    (hQ : fourWord Q = [3,1,2] ∨ fourWord Q = [2,1,3]) :
    rawBGCoefficient q Q 0 = -1 / q pair01 ∧ rawBGCoefficient q Q 1 = 0 ∧
      rawBGCoefficient q Q 2 = riemannZeta 2 * q pair12 := by
  rcases hQ with hQ | hQ
  all_goals
    simp [rawBGCoefficient, rawBGPair, domainWord_four, integrandWord_four, hQ,
      literal_numer_four_312, literal_numer_four_213, rawPhase_four, bg_pair01, bg_pair12]

theorem raw_BG_four_t (q : CommonParameter 1) (Q : Equiv.Perm (CommonPoint 1))
    (hQ : fourWord Q = [1,3,2] ∨ fourWord Q = [2,3,1]) :
    rawBGCoefficient q Q 0 = -1 / q pair12 ∧ rawBGCoefficient q Q 1 = 0 ∧
      rawBGCoefficient q Q 2 = riemannZeta 2 * q pair01 := by
  rcases hQ with hQ | hQ
  all_goals
    simp [rawBGCoefficient, rawBGPair, domainWord_four, integrandWord_four, hQ,
      literal_numer_four_132, literal_numer_four_231, rawPhase_four, bg_pair01, bg_pair12]

end YMEYM.BGLowPointLiteralEvaluation20261008
end
