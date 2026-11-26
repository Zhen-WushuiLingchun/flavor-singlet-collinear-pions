import YMEYM.ActualCollarPoints20261008
import YMEYM.PhysicalKNParameters20261005

/-! Literal sorted finite pair tables under the actual subtree contraction.
Internal pairs are restricted along the real point inclusion; every surviving
external pair carries the sum of its parent contraction fiber. -/
namespace YMEYM.ActualKNPairTables20261008
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.ActualCollarPoints20261008
open YMEYM.ActualPairKobaNielsen20261005 YMEYM.PhysicalKNParameters20261005
open YMEYM.CartesianDensityControls20261005
open scoped BigOperators

/-- The original parameter array, evaluated at an actual sorted pair. -/
def pairCoupling (S : GapShape) (q : PairParameter S) (a : PairIndex S) : ℂ :=
  q ((pairEnumeration S).symm a)

@[simp] theorem pairCoupling_enumeration (S : GapShape) (q : PairParameter S)
    (a : Fin (Fintype.card (PairIndex S))) :
    pairCoupling S q (pairEnumeration S a) = q a := by simp [pairCoupling]

theorem pairCoupling_sum (S : GapShape) (q : PairParameter S) :
    (∑ a : PairIndex S, pairCoupling S q a) = ∑ a, q a := by
  simpa only [pairCoupling_enumeration] using
    ((pairEnumeration S).sum_comp (pairCoupling S q)).symm

def internalPairPredicate (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (a : PairIndex S) : Prop :=
  a.val.1 ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ∧
  a.val.2 ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp

abbrev InternalPair (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :=
  {a : PairIndex S // internalPairPredicate S p hp a}
abbrev ExternalPair (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :=
  {a : PairIndex S // ¬internalPairPredicate S p hp a}

instance internalPairDecidable (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    DecidablePred (internalPairPredicate S p hp) := Classical.decPred _
instance internalPairFintype (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    Fintype (InternalPair S p hp) := by classical exact inferInstance
instance externalPairFintype (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    Fintype (ExternalPair S p hp) := by classical exact inferInstance

theorem internalPoint_mem (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (a : PointIndex (subtreeShape S p)) :
    internalPointIndex S p hp a ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp := by
  rw [mem_subtreePointSet]
  have ha := a.isLt
  have hT := subtree_pos_of_nodePath S p hp
  change subtreeStart S p ≤ subtreeStart S p + a.val ∧
    subtreeStart S p + a.val ≤ subtreeStart S p + (subtreeShape S p).size
  omega

/-- Sorted-pair inclusion induced by the literal contiguous point inclusion. -/
def liftInternalPair (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (a : PairIndex (subtreeShape S p)) : PairIndex S :=
  ⟨(internalPointIndex S p hp a.val.1, internalPointIndex S p hp a.val.2), by
    have ha := a.property
    change subtreeStart S p + a.val.1.val < subtreeStart S p + a.val.2.val
    exact Nat.add_lt_add_left ha _⟩

theorem liftInternalPair_mem (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (a : PairIndex (subtreeShape S p)) :
    internalPairPredicate S p hp (liftInternalPair S p hp a) :=
  ⟨internalPoint_mem S p hp a.val.1, internalPoint_mem S p hp a.val.2⟩

theorem liftInternalPair_injective (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    Function.Injective (liftInternalPair S p hp) := by
  intro a b he
  apply Subtype.ext
  apply Prod.ext
  · exact internalPointIndex_injective S p hp (congrArg (fun c : PairIndex S => c.val.1) he)
  · exact internalPointIndex_injective S p hp (congrArg (fun c : PairIndex S => c.val.2) he)

/-- Actual finite bijection, with forward map equal to the literal pair lift. -/
def internalPairEquiv (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) :
    PairIndex (subtreeShape S p) ≃ InternalPair S p hp :=
  Equiv.ofBijective (fun a => ⟨liftInternalPair S p hp a, liftInternalPair_mem S p hp a⟩) (by
    constructor
    · intro a b he
      exact liftInternalPair_injective S p hp (congrArg Subtype.val he)
    · intro a
      obtain ⟨i, hi⟩ := (internalPointIndex_range S p hp a.val.val.1).mpr
        ((mem_subtreePointSet S (shape_pos_of_nodePath S p hp) p hp _).mp a.property.1)
      obtain ⟨j, hj⟩ := (internalPointIndex_range S p hp a.val.val.2).mpr
        ((mem_subtreePointSet S (shape_pos_of_nodePath S p hp) p hp _).mp a.property.2)
      have hij : i < j := by
        have h := a.val.property
        rw [← hi, ← hj] at h
        change subtreeStart S p + i.val < subtreeStart S p + j.val at h
        change i.val < j.val
        omega
      refine ⟨⟨(i, j), hij⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext hi hj)

@[simp] theorem internalPairEquiv_val (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (a : PairIndex (subtreeShape S p)) :
    (internalPairEquiv S p hp a).val = liftInternalPair S p hp a := rfl

/-- Lower internal array is an actual restriction of the parent array. -/
def internalPairParameter (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (q : PairParameter S) : PairParameter (subtreeShape S p) :=
  fun a => pairCoupling S q (liftInternalPair S p hp (pairEnumeration (subtreeShape S p) a))

@[simp] theorem internalPairParameter_byPair (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (q : PairParameter S) (a : PairIndex (subtreeShape S p)) :
    pairCoupling (subtreeShape S p) (internalPairParameter S p hp q) a =
      pairCoupling S q (liftInternalPair S p hp a) := by
  simp [pairCoupling, internalPairParameter]

theorem internalPairParameter_sum (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (q : PairParameter S) :
    (∑ a, internalPairParameter S p hp q a) =
      ∑ a : InternalPair S p hp, pairCoupling S q a.val := by
  rw [← pairCoupling_sum]
  simp only [internalPairParameter_byPair]
  exact (internalPairEquiv S p hp).sum_comp (fun a => pairCoupling S q a.val)

theorem internalPairParameter_sum_mellin (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (q : PairParameter S) :
    (∑ a, internalPairParameter S p hp q a) =
      mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) := by
  classical
  rw [internalPairParameter_sum, mellinExponentMap_subtree]
  unfold subtreePairSum
  simp only [radialCoordinate_path]
  have hs := Finset.sum_subtype (p := internalPairPredicate S p hp) (F := inferInstance)
    (Finset.univ.filter (internalPairPredicate S p hp))
    (by simp) (pairCoupling S q)
  rw [Finset.sum_filter] at hs
  rw [← hs]
  simpa only [internalPairPredicate, pairCoupling_enumeration] using
    ((pairEnumeration S).sum_comp
      (fun a => if internalPairPredicate S p hp a then pairCoupling S q a else 0)).symm

theorem contractPointIndex_mono (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) : Monotone (contractPointIndex S p hp hne) := by
  intro k l hkl
  have hv : k.val ≤ l.val := hkl
  change collapsePosition (subtreeStart S p) (subtreeShape S p).size k.val ≤
    collapsePosition (subtreeStart S p) (subtreeShape S p).size l.val
  unfold collapsePosition
  omega

theorem contractPair_strict (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (a : ExternalPair S p hp) :
    contractPointIndex S p hp hne a.val.val.1 < contractPointIndex S p hp hne a.val.val.2 := by
  apply lt_of_le_of_ne (contractPointIndex_mono S p hp hne a.val.property.le)
  intro he
  rcases (contract_eq_iff S p hp hne _ _).mp he with he | he
  · exact (ne_of_lt a.val.property) he
  · exact a.property he

/-- The literal sorted external pair left after collapsing the cluster. -/
def contractPair (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (a : ExternalPair S p hp) : PairIndex (prune S p) :=
  ⟨(contractPointIndex S p hp hne a.val.val.1, contractPointIndex S p hp hne a.val.val.2),
    contractPair_strict S p hp hne a⟩

/-- Genuine coupling of a lower exterior pair, summing its finite parent fiber. -/
def externalCoupling (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (q : PairParameter S) (b : PairIndex (prune S p)) : ℂ :=
  ∑ a : ExternalPair S p hp,
    if contractPair S p hp hne a = b then pairCoupling S q a.val else 0

def externalPairParameter (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (q : PairParameter S) : PairParameter (prune S p) :=
  fun b => externalCoupling S p hp hne q (pairEnumeration (prune S p) b)

@[simp] theorem externalPairParameter_byPair (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (q : PairParameter S) (b : PairIndex (prune S p)) :
    pairCoupling (prune S p) (externalPairParameter S p hp hne q) b =
      externalCoupling S p hp hne q b := by
  simp [pairCoupling, externalPairParameter]

theorem externalCoupling_fiber (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (q : PairParameter S) (b : PairIndex (prune S p)) :
    externalCoupling S p hp hne q b =
      ∑ a : {a : ExternalPair S p hp // contractPair S p hp hne a = b},
        pairCoupling S q a.val.val := by
  classical
  have hs := Finset.sum_subtype (p := fun a : ExternalPair S p hp => contractPair S p hp hne a = b)
    (F := inferInstance) (Finset.univ.filter (fun a => contractPair S p hp hne a = b))
    (by simp) (fun a : ExternalPair S p hp => pairCoupling S q a.val)
  rw [Finset.sum_filter] at hs
  exact hs

theorem externalPairParameter_sum (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (q : PairParameter S) :
    (∑ b, externalPairParameter S p hp hne q b) =
      ∑ a : ExternalPair S p hp, pairCoupling S q a.val := by
  classical
  rw [← pairCoupling_sum]
  simp only [externalPairParameter_byPair, externalCoupling_fiber]
  exact Fintype.sum_fiberwise (contractPair S p hp hne) (fun a => pairCoupling S q a.val)

/-- No finite-total-zero constraint is imposed; the lost total is exactly sigma_I. -/
theorem externalPairParameter_total (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (q : PairParameter S) :
    (∑ b, externalPairParameter S p hp hne q b) = (∑ a, q a) -
      mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) := by
  classical
  rw [externalPairParameter_sum, ← internalPairParameter_sum_mellin S p hp hne q,
    internalPairParameter_sum, ← pairCoupling_sum]
  have h := Fintype.sum_subtype_add_sum_subtype (internalPairPredicate S p hp) (pairCoupling S q)
  linear_combination h

/-- Principal complex powers group by actual contraction fibers at nonzero lower distances. -/
theorem external_cpow_product (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (q : PairParameter S) (z : PairIndex (prune S p) → ℂ)
    (hz : ∀ b, z b ≠ 0) :
    (∏ a : ExternalPair S p hp, z (contractPair S p hp hne a) ^ pairCoupling S q a.val) =
      ∏ b : PairIndex (prune S p), z b ^ externalCoupling S p hp hne q b := by
  classical
  simp only [externalCoupling_fiber]
  calc
    _ = ∏ b : PairIndex (prune S p),
        ∏ a : {a : ExternalPair S p hp // contractPair S p hp hne a = b},
          z (contractPair S p hp hne a.val) ^ pairCoupling S q a.val.val :=
      (Fintype.prod_fiberwise (contractPair S p hp hne)
        (fun a => z (contractPair S p hp hne a) ^ pairCoupling S q a.val)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro b _
      rw [nonzero_cpow_sum _ _ (hz b)]
      apply Finset.prod_congr rfl
      intro a _
      rw [a.property]

/-- The two lower finite sums vanish when the original finite sum and sigma_I vanish.
This states only finite pair-parameter constraints, with no state or cut interpretation. -/
theorem lowerPairParameter_totals_zero (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (q : PairParameter S) (hq : ∑ a, q a = 0)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0) :
    (∑ a, internalPairParameter S p hp q a) = 0 ∧
      (∑ b, externalPairParameter S p hp hne q b) = 0 := by
  rw [internalPairParameter_sum_mellin S p hp hne q, externalPairParameter_total,
    hq, hsig, sub_zero]
  exact ⟨rfl, rfl⟩
end
end YMEYM.ActualKNPairTables20261008