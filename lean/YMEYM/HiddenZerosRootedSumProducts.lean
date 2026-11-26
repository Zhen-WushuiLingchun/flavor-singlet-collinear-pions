import YMEYM.HiddenZerosRootedSum

/-! Factor the three independent sums for one placement of the sourced branch. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros.Spine

theorem rootedBranchChoices_sum_mul {A K : Type*} [DecidableEq A] [Semiring K]
    (diagrams : List A → Finset (Diagram A)) (p : RootedTriple A) (source : Fin 3)
    (first second : Tree A → K) (sourced : Diagram A → K) :
    let w := rootedBranchWords p source
    (∑ q ∈ rootedBranchChoices diagrams p source, first q.1 * second q.2.1 * sourced q.2.2) =
      (∑ t ∈ (ordinaryTrees w.1).toFinset, first t) *
      (∑ t ∈ (ordinaryTrees w.2.1).toFinset, second t) *
      (∑ d ∈ diagrams w.2.2, sourced d) := by
  let w := rootedBranchWords p source
  let L := (ordinaryTrees w.1).toFinset
  let M := (ordinaryTrees w.2.1).toFinset
  let D := diagrams w.2.2
  change (∑ q ∈ L ×ˢ (M ×ˢ D), first q.1 * second q.2.1 * sourced q.2.2) =
    (∑ t ∈ L, first t) * (∑ t ∈ M, second t) * (∑ d ∈ D, sourced d)
  calc
    _ = ∑ l ∈ L, ∑ m ∈ M, ∑ d ∈ D, first l * second m * sourced d := by
      simp only [Finset.sum_product]
    _ = ∑ l ∈ L, ∑ m ∈ M, (first l * second m) * (∑ d ∈ D, sourced d) := by
      simp only [Finset.mul_sum]
    _ = ∑ l ∈ L, (first l * (∑ m ∈ M, second m)) * (∑ d ∈ D, sourced d) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]

end PionProjection.HiddenZeros.Spine
