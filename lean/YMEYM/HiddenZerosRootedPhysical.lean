import YMEYM.HiddenZerosOrdinaryEnumeration
import YMEYM.HiddenZerosRootedVertex

/-! Match the last old ordinary vertex to the new root of the three physical branches. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros.Spine

open YMEYM

/-- The first and second arguments are the ordinary branches in the new cyclic order. -/
def rootedPhysicalCorner {A : Type*} (placement : Fin 3) (first second : A) : Corner A :=
  match placement.val with
  | 0 => .right first second
  | 1 => .middle second first
  | _ => .left first second

/-- The two ordinary words followed by the sourced word. -/
def rootedPhysicalWords {A : Type*} (placement : Fin 3) (l m r : List A) :
    List A × List A × List A :=
  match placement.val with
  | 0 => (m,r,l)
  | 1 => (l,r,m)
  | _ => (l,m,r)

section

variable {K : Type*} [Field K] [CharZero K]

private def sourceAttached (r : ℕ) (placement branch : Fin 3) (b : List (Fin r)) :
    List (Fin r → K) :=
  vec K r b ++ if placement = branch then [src K r] else []

private theorem rooted_vertex_momenta (r : ℕ) (s : Fin r → Fin r → K) (im : K)
    (phase : im ^ 2 = -1) (i : Fin r) (table : IsTable r s) (l m n : List (Fin r))
    (flat : cyc r i.val = i :: (l ++ m ++ n)) (placement : Fin 3) :
    vertex (form r s) false
      ((sourceAttached (K := K) r placement 0 l).sum,
        (sourceAttached (K := K) r placement 1 m).sum,
        (sourceAttached (K := K) r placement 2 n).sum) =
      -pairSum r s i m - if placement = 1 then charge r s i else 0 := by
  have hs : (gmat r s).IsSymm := by
    ext a b
    exact congrArg (· / 2) (table.1 b a)
  have ker : QTDSQuarticAction238.quarticActionVertex (gmat r s) im
      [sourceAttached r placement 0 l, sourceAttached r placement 1 m,
        sourceAttached r placement 2 n] (!false) =
        -pairSum r s i m - if placement = 1 then charge r s i else 0 :=
    rooted_quartic_kernel r s im phase i table l m n flat placement
  rw [vertex_actual (gmat r s) hs im phase false] at ker
  exact ker

omit [CharZero K] in
private theorem source_conservation (r : ℕ) (i : Fin r) (l m n : List (Fin r))
    (flat : cyc r i.val = i :: (l ++ m ++ n)) :
    src K r = -(leg K r i + (vec K r l).sum + (vec K r m).sum + (vec K r n).sum) := by
  have hrot : (vec K r (cyc r i.val)).sum = (vec K r (List.finRange r)).sum :=
    ((List.rotate_perm (List.finRange r) i.val).map (leg K r)).sum_eq
  rw [src_eq_neg_sum_legs, ← hrot, flat]
  simp only [vec, List.map_cons, List.map_append, List.sum_append, List.sum_cons, add_assoc]

/-- Detaching the last old ordinary vertex yields the off-shell sourced momentum
and the literal new root vertex. Only the middle placement gets a marked charge. -/
theorem rooted_corner_physical (r : ℕ) (s : Fin r → Fin r → K) (im : K)
    (phase : im ^ 2 = -1) (i : Fin r) (table : IsTable r s) (l m n : List (Fin r))
    (flat : cyc r i.val = i :: (l ++ m ++ n)) (placement : Fin 3)
    (t u : Tree (Fin r → K))
    (ht : momentum id t = (vec K r (rootedPhysicalWords placement l m n).1).sum)
    (hu : momentum id u = (vec K r (rootedPhysicalWords placement l m n).2.1).sum) :
    let c := rootedPhysicalCorner placement t u
    let ρ := rootLeg K r (rootedPhysicalWords placement l m n).2.2
    let v := ordinaryVertexWeight (form r s)
    momentum id (graft c (.leaf (leg K r i))) = ρ ∧
    weight id v (c.childPol true) (graft c (.leaf (leg K r i))) =
      -((form r s ρ ρ)⁻¹) * (-pairSum r s i m - if placement = 1 then charge r s i else 0) *
        weight id v (decide (placement = 0)) t * weight id v (decide (placement = 2)) u := by
  dsimp only
  let c := rootedPhysicalCorner placement t u
  let cv := rootedPhysicalCorner placement (momentum id t) (momentum id u)
  let abc := cv.slots (leg K r i)
  let ρ := rootLeg K r (rootedPhysicalWords placement l m n).2.2
  have hsum : abc.1 + abc.2.1 + abc.2.2 = ρ := by
    fin_cases placement <;>
      simp only [abc, cv, ht, hu, ρ, rootLeg, rootedPhysicalCorner, rootedPhysicalWords,
        Corner.slots, source_conservation r i l m n flat] <;> abel
  have hnewPol : cv.turnPol (c.childPol true) = false := by
    fin_cases placement <;> rfl
  have hturned : cv.turn.slots (-ρ) =
      ((sourceAttached (K := K) r placement 0 l).sum,
        (sourceAttached (K := K) r placement 1 m).sum,
        (sourceAttached (K := K) r placement 2 n).sum) := by
    fin_cases placement <;>
      simp [cv, ht, hu, ρ, rootLeg, rootedPhysicalCorner, rootedPhysicalWords, Corner.turn,
        Corner.slots, sourceAttached, List.sum_append]
  have hsym : (gmat r s).IsSymm := by
    ext a b
    exact congrArg (· / 2) (table.1 b a)
  have switch := vertex_turn (form r s) (QTDSQuarticAction238.metric_bilin_symm hsym)
    cv (c.childPol true) (leg K r i)
  change vertex (form r s) (cv.turnPol (c.childPol true)) (cv.turn.slots (outgoing abc)) =
    vertex (form r s) (c.childPol true) abc at switch
  rw [hnewPol, outgoing, hsum, hturned, rooted_vertex_momenta r s im phase i table l m n flat] at switch
  have hmom : momentum id (graft c (.leaf (leg K r i))) = abc.1 + abc.2.1 + abc.2.2 := by
    fin_cases placement <;> simp only [c, cv, abc, rootedPhysicalCorner, graft, Corner.slots,
      momentum_node] <;> simp [momentum, Tree.word]
  let v := ordinaryVertexWeight (form r s)
  have hw : weight id v (c.childPol true) (graft c (.leaf (leg K r i))) =
      (-1 / form r s (abc.1 + abc.2.1 + abc.2.2) (abc.1 + abc.2.1 + abc.2.2)) *
        vertex (form r s) (c.childPol true) abc *
        weight id v (decide (placement = 0)) t * weight id v (decide (placement = 2)) u := by
    fin_cases placement <;> simp [c, cv, abc, rootedPhysicalCorner, graft, Corner.slots,
      Corner.childPol, weight, ordinaryVertexWeight, v, momentum, Tree.word] <;>
      ring
  refine ⟨hmom.trans hsum, ?_⟩
  change weight id v (c.childPol true) (graft c (.leaf (leg K r i))) = _
  rw [hw, hsum, ← switch, div_eq_mul_inv, neg_one_mul]

end
end PionProjection.HiddenZeros.Spine
