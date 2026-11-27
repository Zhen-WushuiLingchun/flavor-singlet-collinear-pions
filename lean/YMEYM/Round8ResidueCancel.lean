import YMEYM.Round8YMResidue
import YMEYM.Round8NLSMResidue
import YMEYM.Round8SeedContracts

/-! The two residues cancel by odd-multiplicity vanishing or the cut phase. -/
set_option autoImplicit false

namespace PionProjection.Residues
noncomputable section

open YMEYM TensorGenerators275

theorem residueCancelContract : ResidueCancelContract := by
  intro K _ _ σ _ _ G k n i j pre I post hC hi hj hn hL hR
  let ev := pointEval n G k
  let s := CayleyTrees.prop (Matrix.toBilin' (PionProjection.gram n)) (I.map (q n))
  let Y := rawYM n i j (pre ++ I ++ post)
  let A := genericPions n (pre ++ I ++ post)
  let YL := projectedTree G (Function.update k 0 (-(mom k I))) i 0 (I ++ [0])
  let YR := projectedTree G (Function.update k 0 (mom k I)) 0 j (pre ++ [0] ++ post)
  let AL := CayleyTrees.amplitude (Matrix.toBilin' G) (I.map k ++ [-(I.map k).sum])
  let AR := CayleyTrees.amplitude (Matrix.toBilin' G) (pre.map k ++ [(I.map k).sum] ++ post.map k)
  let f := (-1 : K) ^ (n / 2)
  have hY : RegularAt ev (s * Y) (YL * YR) := ymResidueContract K σ G k n i j pre I post hC hi hj
  have hA : RegularAt ev (s * A) (-(AL * AR)) := nlsmResidueContract K σ G k n pre I post hC
  have hPhase : RegularAt ev ((-1 : Func n) ^ (n / 2)) f := (regularAt_one.neg).pow _
  have hz : YL * YR + -(f * (-(AL * AR))) = 0 := by
    by_cases hOdd : I.length % 2 = 1
    · let nL := I.length + 1
      let nR := n + 1 - I.length
      have hLen := hC.2.2.2.1
      have hP := CutPhase.cutPhaseContract K nL nR (by dsimp [nL]; omega) (by dsimp [nR]; omega)
        (by dsimp [nL, nR]; omega)
      have hSum : nL + nR - 2 = n := by dsimp [nL, nR]; omega
      rw [hSum] at hP
      have hYL : YL = (-1 : K) ^ (nL / 2) * AL := hL hOdd
      have hYR : YR = (-1 : K) ^ (nR / 2) * AR := hR hOdd
      rw [hYL, hYR, show f = _ from hP]
      ring
    · have hIlen : (I ++ [0]).length % 2 = 1 := by simp only [List.length_append, List.length_singleton]; omega
      have hY0 : YL = 0 := OddZero.projectedOddContract K σ G _ i 0 _ hIlen
      have hAlen : (I.map k ++ [-(I.map k).sum]).length % 2 = 1 := by
        simp only [List.length_append, List.length_map, List.length_singleton]; omega
      have hA0 : AL = 0 := OddZero.cayleyOddContract K (σ → K) (Matrix.toBilin' G) _ hAlen
      rw [hY0, hA0]
      ring
  have hv := hY.add (hPhase.mul hA).neg
  rw [hz] at hv
  change RegularAt ev (s * (Y - (-1 : Func n) ^ (n / 2) * A)) 0
  convert hv using 1
  ring

end
end PionProjection.Residues
