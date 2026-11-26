import YMEYM.HiddenZerosRootedPhysical
import YMEYM.HiddenZerosRootedPhysicalRotation
import YMEYM.HiddenZerosDiagramSum
import YMEYM.HiddenZerosRootedSumProducts

/-! Each fixed three-block split gives the three physical source-current insertions. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros.Spine

open YMEYM
open scoped Classical BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem ordinary_sum_eq_JQ (r : ℕ) (s : Fin r → Fin r → K) (im : K)
    (symm : (gmat r s).IsSymm) (phase : im ^ 2 = -1) (b : Bool) (u : List (Fin r)) :
    (∑ t ∈ (ordinaryTrees (vec K r u)).toFinset, weight id (ordinaryVertexWeight (form r s)) b t) =
      JQ r s im b u := by
  have h := ordinaryTrees_weight_eq_current (gmat r s) symm im phase id (vec K r u) b
  simp only [List.map_id] at h
  rw [List.sum_toFinset _ (ordinaryTrees_nodup _)]
  exact h

private theorem source_sum_eq_dm (r : ℕ) (s : Fin r → Fin r → K) (im : K)
    (symm : (gmat r s).IsSymm) (phase : im ^ 2 = -1) (i : Fin r) (pol : Bool) (b : List (Fin r)) :
    let ρ := rootLeg K r b
    (∑ d ∈ diagrams (leg K r i) (vec K r b), Diagram.sourceWeight (form r s) (src K r) (!pol) ρ d) =
      dm r s im (if pol then 1 else 0) (ρ :: vec K r b) := by
  let ρ := rootLeg K r b
  have domain : diagrams (leg K r i) (vec K r b) = diagrams ρ (vec K r b) :=
    Finset.ext fun d => (mem_diagrams _ _ d).trans (mem_diagrams _ _ d).symm
  dsimp only
  rw [domain]
  have h := actual_source_at_mark (gmat r s) symm im phase (src K r) ρ (vec K r b) (!pol)
  change dm r s im (if !pol then 0 else 1) (ρ :: vec K r b) = _ at h
  cases pol <;> exact h.symm

/-- Aggregate the original diagram weights for one position of the sourced branch.
The two ordinary sums give the frozen quartic currents and the sourced sum gives
the frozen (J_phi), including its zero value on a singleton. -/
theorem rooted_placement_sum (r : ℕ) (s : Fin r → Fin r → K) (im : K)
    (phase : im ^ 2 = -1) (i : Fin r) (table : IsTable r s)
    (l m n : List (Fin r)) (flat : cyc r i.val = i :: (l ++ m ++ n))
    (ol : l.length % 2 = 1) (om : m.length % 2 = 1) (on : n.length % 2 = 1) (placement : Fin 3) :
    let p : RootedTriple (Fin r → K) := (vec K r l,vec K r m,vec K r n)
    let u := rootedPhysicalWords placement l m n
    (∑ q ∈ rootedBranchChoices (diagrams (leg K r i)) p placement,
      Diagram.sourceWeight (form r s) (src K r) true (leg K r i) (prependRootCorner placement q)) =
      (-pairSum r s i m - if placement = 1 then charge r s i else 0) *
        JQ r s im (decide (placement = 0)) u.1 * JQ r s im (decide (placement = 2)) u.2.1 *
        Jphi r s im (decide (placement = 1)) u.2.2 := by
  let p : RootedTriple (Fin r → K) := (vec K r l,vec K r m,vec K r n)
  let u := rootedPhysicalWords placement l m n
  let ρ := rootLeg K r u.2.2
  let ker := -pairSum r s i m - if placement = 1 then charge r s i else 0
  let W := weight id (ordinaryVertexWeight (form r s))
  let a := decide (placement = 0)
  let b := decide (placement = 2)
  let c := decide (placement = 1)
  let inv := -((form r s ρ ρ)⁻¹)
  let S := Diagram.sourceWeight (form r s) (src K r) (!c) ρ
  have hwords : rootedBranchWords p placement = (vec K r u.1,vec K r u.2.1,vec K r u.2.2) := by
    fin_cases placement <;> rfl
  have odd : u.2.2.length % 2 = 1 := by
    fin_cases placement <;> assumption
  have symm : (gmat r s).IsSymm := by
    ext x y
    exact congrArg (· / 2) (table.1 y x)
  change (∑ q ∈ rootedBranchChoices (diagrams (leg K r i)) p placement,
    Diagram.sourceWeight (form r s) (src K r) true (leg K r i) (prependRootCorner placement q)) =
    ker * JQ r s im a u.1 * JQ r s im b u.2.1 * Jphi r s im c u.2.2
  calc
    _ = (ker * inv) * ∑ q ∈ rootedBranchChoices (diagrams (leg K r i)) p placement,
        W a q.1 * W b q.2.1 * S q.2.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨h₁,h₂,-⟩ := (mem_rootedBranchChoices (diagrams (leg K r i)) p placement q).mp hq
      rw [hwords] at h₁ h₂
      have mom₁ : momentum id q.1 = (vec K r u.1).sum := by simp [momentum, h₁]
      have mom₂ : momentum id q.2.1 = (vec K r u.2.1).sum := by simp [momentum, h₂]
      let corner := rootedPhysicalCorner placement q.1 q.2.1
      have prep : prependRootCorner placement q = ⟨corner :: q.2.2.path, q.2.2.branches⟩ := by
        fin_cases placement <;> rfl
      have pol : corner.childPol true = !c := by fin_cases placement <;> rfl
      have step := rooted_corner_physical r s im phase i table l m n flat placement
        q.1 q.2.1 mom₁ mom₂
      rw [prep, shrink_weight (form r s) (src K r) (leg K r i) true corner q.2.2,
        step.1, step.2, pol]
      change (inv * ker * W a q.1 * W b q.2.1) * S q.2.2 = _
      ring
    _ = _ := by
      rw [rootedBranchChoices_sum_mul (diagrams (leg K r i)) p placement (W a) (W b) S, hwords]
      change ker * inv * (((∑ t ∈ (ordinaryTrees (vec K r u.1)).toFinset, W a t) *
        (∑ t ∈ (ordinaryTrees (vec K r u.2.1)).toFinset, W b t)) *
        (∑ d ∈ diagrams (leg K r i) (vec K r u.2.2), S d)) = _
      rw [ordinary_sum_eq_JQ r s im symm phase a u.1, ordinary_sum_eq_JQ r s im symm phase b u.2.1,
        source_sum_eq_dm r s im symm phase i c, Jphi_eq_dm_prepend r s im c u.2.2 odd]
      change ker * inv * _ = ker * _ * _ * (inv * _)
      ring

/-- The three placements give the two frozen terms for a fixed three-block split. -/
theorem rooted_three_sum (r : ℕ) (s : Fin r → Fin r → K) (im : K)
    (phase : im ^ 2 = -1) (i : Fin r) (table : IsTable r s)
    (l m n : List (Fin r)) (flat : cyc r i.val = i :: (l ++ m ++ n))
    (ol : l.length % 2 = 1) (om : m.length % 2 = 1) (on : n.length % 2 = 1) :
    let p : RootedTriple (Fin r → K) := (vec K r l,vec K r m,vec K r n)
    (∑ placement : Fin 3, ∑ q ∈ rootedBranchChoices (diagrams (leg K r i)) p placement,
      Diagram.sourceWeight (form r s) (src K r) true (leg K r i) (prependRootCorner placement q)) =
      -charge r s i * mid3 r s im [l,m,n] - pairSum r s i m * T3 r s im [l,m,n] := by
  dsimp only
  simp_rw [rooted_placement_sum r s im phase i table l m n flat ol om on]
  simp [Fin.sum_univ_succ, rootedPhysicalWords, mid3, T3]
  ring

end
end PionProjection.HiddenZeros.Spine
