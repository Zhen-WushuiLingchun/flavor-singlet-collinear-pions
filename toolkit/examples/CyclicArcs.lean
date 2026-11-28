import PionToolkit.CyclicArcs

namespace PionToolkit.Examples.CyclicArcs

open YMEYM.CycleArcCombinatorics20261014 YMEYM.CycleChargePolynomial20261014
open YMEYM.CyclicColorEvaluation20261014 YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerCurrentStep20261014

private noncomputable def wraparoundEdges : Fin 7 →₀ ℕ :=
  Finsupp.single 6 1 + Finsupp.single 0 1

/-- The directed edges 6 to 0 and 0 to 1 give a proper arc through the cyclic boundary. -/
theorem wraparoundArc :
    wraparoundEdges = pathDegree (6 : Fin 7) 2 ∧ advance (6 : Fin 7) 2 = 1 := by
  have hDegree : degree wraparoundEdges = 2 := by
    simp [wraparoundEdges]
  have hSquarefree : SquarefreePosition wraparoundEdges := by
    intro i
    simp only [wraparoundEdges, Finsupp.add_apply, Finsupp.single_apply]
    fin_cases i <;> decide
  have hCharge : incidence wraparoundEdges = endpoint (6 : Fin 7) 1 := by
    have hSix : finRotate 7 (6 : Fin 7) = 0 := by decide
    have hZero : finRotate 7 (0 : Fin 7) = 1 := by decide
    rw [wraparoundEdges, incidence_add, incidence_single, incidence_single, hSix, hZero,
      endpoint_telescope]
  obtain ⟨_, hPath, hEnd⟩ := squarefree_proper_charge_is_arc wraparoundEdges 6 1
    (by rw [hDegree]; decide) (by rw [hDegree]; decide) hSquarefree hCharge
  exact ⟨by simpa only [hDegree] using hPath, by simpa only [hDegree] using hEnd.symm⟩

/-- A squarefree loop of length seven carries the charge of coincident endpoints. -/
theorem fullLoopCounterexample :
    let d := pathDegree (6 : Fin 7) 7
    degree d = 7 ∧ SquarefreePosition d ∧ incidence d = endpoint (6 : Fin 7) 6 ∧
      ¬ ((6 : Fin 7) ≠ 6) := by
  dsimp only
  refine ⟨pathDegree_degree (6 : Fin 7) 7, ?_, ?_, fun h => h rfl⟩
  · intro i
    simpa only [pathDegree_full, allDegree_apply] using (le_rfl : (1 : ℕ) ≤ 1)
  · rw [pathDegree_charge, advance_length]

end PionToolkit.Examples.CyclicArcs
