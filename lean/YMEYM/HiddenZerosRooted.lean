import YMEYM.HiddenZerosRootedRelabel
import YMEYM.HiddenZerosRootedPhysicalSum
import YMEYM.HiddenZerosRootedDirectDiagrams
import YMEYM.HiddenZerosRootedInputs
import YMEYM.HiddenZerosRootedDirect

namespace PionProjection.HiddenZeros
open YMEYM Spine
open scoped Classical BigOperators
noncomputable section
universe u

private theorem sum_over_splits {K : Type*} [AddCommMonoid K] (r : ℕ) (w : List (Fin r))
    (g : List (List (Fin r)) → K) :
    (∑ p ∈ rootedTriples w, g [p.1, p.2.1, p.2.2]) = ((threeBlocks r w).map g).sum := by
  rw [rootedTriples_sum_eq_threeBlocks w (fun a b c => g [a,b,c])]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have len : p.length = 3 := by simpa using (List.mem_filter.mp hp).2
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c,t⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len
  any_goals omega
  have ht : t.length = 0 := by omega
  rw [List.length_eq_zero_iff.mp ht]
  rfl

/-- Classify the complete planar source-tree expansion at its marked pion. -/
theorem rootedIdentity : RootedContract.{u} := by
  intro K _ _ im r s i phase _ even table reg
  classical
  refine ⟨directSum_factor r s im i even, ?_⟩
  let w := (cyc r i.val).tail
  let tip := leg K r i
  let W := Diagram.sourceWeight (form r s) (src K r) true tip
  have symm : (gmat r s).IsSymm := by
    ext a b; exact congrArg (· / 2) (table.1 b a)
  have head : cyc r i.val = i :: w := cyclic_word_head r i
  have marked : F r s = ∑ d ∈ diagrams tip (vec K r w), W d := by
    rw [F_eq_marked_dm r s im phase i table reg, head]
    exact actual_source_at_mark (gmat r s) symm im phase (src K r) tip (vec K r w) true
  have direct : (∑ d ∈ (diagrams tip (vec K r w)).filter (fun d => d.path = []), W d) =
      directSum r s im i false := (directSum_eq_sourceWeight r s im phase i table).symm
  rw [marked, rootedDiagramSum (diagrams tip) (mem_diagrams tip) W, direct]
  have relabel := map_rootedTriples (leg K r) w
  change _ = rootedTriples (vec K r w) at relabel
  rw [← relabel, Finset.sum_image (mapTriple_injective _ (injective_leg r)).injOn]
  have reduced := Finset.sum_congr (s₁ := rootedTriples w) rfl (fun p hp => by
    obtain ⟨flat,ol,om,on⟩ := mem_rootedTriples.mp hp
    exact rooted_three_sum r s im phase i table p.1 p.2.1 p.2.2
      (head.trans (congrArg (i :: ·) flat.symm)) ol om on)
  change (∑ p ∈ rootedTriples w, ∑ k : Fin 3, ∑ q ∈ rootedBranchChoices (diagrams tip)
      (mapTriple (leg K r) p) k, W (prependRootCorner k q)) = _ at reduced
  have edge := sum_over_splits r w (fun p => pairSum r s i (p.getD 1 []) * T3 r s im p)
  change (∑ p ∈ rootedTriples w, pairSum r s i p.2.1 * T3 r s im [p.1,p.2.1,p.2.2]) = _ at edge
  rw [reduced, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_over_splits r w (mid3 r s im), edge]
  dsimp only [w]
  ring

end
end PionProjection.HiddenZeros
