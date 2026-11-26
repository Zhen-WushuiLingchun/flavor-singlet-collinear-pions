import AlgebraAppendicesFrozen
import Mathlib.Tactic

set_option autoImplicit false
universe u

namespace PionProjection.SevenVertex

open scoped BigOperators

theorem seven_vertex : SevenVertexContract := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ s t l ε
    fin_cases l <;>
      simp [dV7, Fin.sum_univ_succ, Fin.add_def] <;> ring
  · intro K _ _ s t ε
    rw [dV7, dV7, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro a
    fin_cases a <;> norm_num [kW, mdot]
  · funext a
    fin_cases a <;> norm_num [kW, Finset.sum_apply, Fin.sum_univ_succ]
  · norm_num [PW, mdot]
  · norm_num [dV7, kW, PW, mdot, Fin.sum_univ_succ, Fin.add_def]

end PionProjection.SevenVertex
