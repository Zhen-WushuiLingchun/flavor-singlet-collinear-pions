import YMEYM.LowerAtlasOrders20261008
import YMEYM.ActualKNPairTables20261008
import YMEYM.ActualPeriodAssembly20261007

/-! Literal lower CommonParameter arrays for a fixed actual cluster. -/
namespace YMEYM.LowerPairTables20261008
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianGraftFamily20261007
open YMEYM.CartesianDensityControls20261005
open YMEYM.ActualCollarPoints20261008 YMEYM.ActualKNPairTables20261008
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.LowerAtlasFamily20261008 YMEYM.LowerAtlasOrders20261008
open scoped BigOperators

def commonInternalPoint {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (a : CommonPoint (h - 1)) : CommonPoint (e + h - 1) :=
  ⟨k.val + a.val, by have ha := a.isLt; have hk := k.isLt; omega⟩

def commonInternalPair {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (a : CommonPair (h - 1)) : CommonPair (e + h - 1) :=
  ⟨(commonInternalPoint he hh k a.val.1, commonInternalPoint he hh k a.val.2),
    Nat.add_lt_add_left a.property k.val⟩

def internalTableMap {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    CommonParameter (e + h - 1) →L[ℂ] CommonParameter (h - 1) :=
  ContinuousLinearMap.pi (fun a => ContinuousLinearMap.proj (commonInternalPair he hh k a))

theorem internalTableMap_apply {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) (a : CommonPair (h - 1)) :
    internalTableMap he hh k q a = q (commonInternalPair he hh k a) := rfl

/-- Every exterior sorted pair gets exactly the sum over its actual collapse fiber. -/
def externalTableMap {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    CommonParameter (e + h - 1) →L[ℂ] CommonParameter (e - 1) := by
  classical
  exact ContinuousLinearMap.pi (fun b => ∑ a : CommonPair (e + h - 1),
    if commonExternalLabel he hh k a.val.1 = b.val.1 ∧
        commonExternalLabel he hh k a.val.2 = b.val.2
    then ContinuousLinearMap.proj a else 0)

theorem externalTableMap_apply {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) (b : CommonPair (e - 1)) :
    externalTableMap he hh k q b = ∑ a : CommonPair (e + h - 1),
      if commonExternalLabel he hh k a.val.1 = b.val.1 ∧
        commonExternalLabel he hh k a.val.2 = b.val.2 then q a else 0 := by
  classical
  simp only [externalTableMap, ContinuousLinearMap.pi_apply, sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> rfl

def pairSetSum {m : ℕ} (q : CommonParameter m) (A : Finset (CommonPoint m)) : ℂ :=
  ∑ a : CommonPair m, if a.val.1 ∈ A ∧ a.val.2 ∈ A then q a else 0

def fixedSigma {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e + h - 1)) : ℂ := pairSetSum q (fixedCluster he hh k)

theorem pairCoupling_tableTransport {S : GapShape} {m : ℕ} (hm : S.size - 1 = m)
    (q : CommonParameter m) (a : PairIndex S) :
    pairCoupling S (tableTransport hm q) a = q (pairEquiv hm a) := by
  simp only [pairCoupling, tableTransport_apply, Equiv.apply_symm_apply]

theorem facet_internal_point {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (a : PointIndex (subtreeShape d.val.1 d.val.2)) :
    pointEquiv (facetParentDimension d) (internalPointIndex d.val.1 d.val.2 d.property.2.1 a) =
      commonInternalPoint he hh k (pointEquiv (facetInternalDimension d) a) := by
  apply Fin.ext
  change subtreeStart d.val.1 d.val.2 + a.val = k.val + a.val
  rw [d.property.2.2.2.2]

theorem facet_internal_pair {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (a : PairIndex (subtreeShape d.val.1 d.val.2)) :
    pairEquiv (facetParentDimension d) (liftInternalPair d.val.1 d.val.2 d.property.2.1 a) =
      commonInternalPair he hh k (pairEquiv (facetInternalDimension d) a) := by
  apply Subtype.ext
  exact Prod.ext (facet_internal_point he hh k d a.val.1) (facet_internal_point he hh k d a.val.2)

theorem facet_internal_table {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e + h - 1)) :
    tableTransport (facetInternalDimension d) (internalTableMap he hh k q) =
      internalPairParameter d.val.1 d.val.2 d.property.2.1 (tableTransport (facetParentDimension d) q) := by
  funext a
  rw [tableTransport_apply, internalTableMap_apply]
  change _ = pairCoupling d.val.1 (tableTransport (facetParentDimension d) q)
    (liftInternalPair d.val.1 d.val.2 d.property.2.1 (pairEnumeration _ a))
  rw [pairCoupling_tableTransport, facet_internal_pair]

theorem facet_external_point {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (a : PointIndex d.val.1) :
    pointEquiv (facetExternalDimension d) (contractPointIndex d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 a) =
      commonExternalLabel he hh k (pointEquiv (facetParentDimension d) a) := by
  apply Fin.ext
  change collapsePosition (subtreeStart d.val.1 d.val.2) (subtreeShape d.val.1 d.val.2).size a.val =
    collapsePosition k.val h a.val
  rw [d.property.2.2.2.1, d.property.2.2.2.2]

theorem facet_external_fiber_iff {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (a : ExternalPair d.val.1 d.val.2 d.property.2.1)
    (b : PairIndex (prune d.val.1 d.val.2)) :
    contractPair d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 a = b ↔
      commonExternalLabel he hh k (pairEquiv (facetParentDimension d) a.val).val.1 =
        (pairEquiv (facetExternalDimension d) b).val.1 ∧
      commonExternalLabel he hh k (pairEquiv (facetParentDimension d) a.val).val.2 =
        (pairEquiv (facetExternalDimension d) b).val.2 := by
  simp only [pairEquiv_fst, pairEquiv_snd]
  rw [← facet_external_point he hh k d a.val.val.1, ← facet_external_point he hh k d a.val.val.2]
  constructor
  · intro heq
    exact ⟨congrArg (fun c : PairIndex _ => pointEquiv (facetExternalDimension d) c.val.1) heq,
      congrArg (fun c : PairIndex _ => pointEquiv (facetExternalDimension d) c.val.2) heq⟩
  · intro heq
    apply Subtype.ext
    exact Prod.ext ((pointEquiv _).injective heq.1) ((pointEquiv _).injective heq.2)

theorem facet_external_table {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e + h - 1)) :
    tableTransport (facetExternalDimension d) (externalTableMap he hh k q) =
      externalPairParameter d.val.1 d.val.2 d.property.2.1 d.property.2.2.1
        (tableTransport (facetParentDimension d) q) := by
  classical
  funext j
  let b := pairEnumeration (prune d.val.1 d.val.2) j
  let f : PairIndex d.val.1 → ℂ := fun a =>
    if commonExternalLabel he hh k (pairEquiv (facetParentDimension d) a).val.1 =
        (pairEquiv (facetExternalDimension d) b).val.1 ∧
      commonExternalLabel he hh k (pairEquiv (facetParentDimension d) a).val.2 =
        (pairEquiv (facetExternalDimension d) b).val.2
    then q (pairEquiv (facetParentDimension d) a) else 0
  have hzero : (∑ a : InternalPair d.val.1 d.val.2 d.property.2.1, f a.val) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have ha := (contract_eq_iff d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 a.val.val.1 a.val.val.2).mpr (Or.inr a.property)
    have hne : ¬(commonExternalLabel he hh k (pairEquiv (facetParentDimension d) a.val).val.1 =
        (pairEquiv (facetExternalDimension d) b).val.1 ∧
      commonExternalLabel he hh k (pairEquiv (facetParentDimension d) a.val).val.2 =
        (pairEquiv (facetExternalDimension d) b).val.2) := by
      intro hb
      have hab : (pairEquiv (facetExternalDimension d) b).val.1 = (pairEquiv (facetExternalDimension d) b).val.2 :=
        hb.1.symm.trans ((facet_external_point he hh k d _).symm.trans
          ((congrArg (pointEquiv (facetExternalDimension d)) ha).trans
            ((facet_external_point he hh k d _).trans hb.2)))
      exact (ne_of_lt (pairEquiv (facetExternalDimension d) b).property) hab
    exact ite_eq_right hne
  have hsplit := Fintype.sum_subtype_add_sum_subtype (internalPairPredicate d.val.1 d.val.2 d.property.2.1) f
  rw [hzero, zero_add] at hsplit
  rw [tableTransport_apply, externalTableMap_apply, ← (pairEquiv (facetParentDimension d)).sum_comp]
  change (∑ a : PairIndex d.val.1, f a) =
    externalCoupling d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 (tableTransport (facetParentDimension d) q) b
  rw [← hsplit]
  unfold externalCoupling
  apply Finset.sum_congr rfl
  intro a _
  simp only [facet_external_fiber_iff he hh k d, pairCoupling_tableTransport]
  rfl

theorem tableTransport_sum {S : GapShape} {m : ℕ} (hm : S.size-1=m) (q : CommonParameter m) :
    (∑ a, tableTransport hm q a) = ∑ a, q a := by
  simpa only [tableTransport_apply, Equiv.trans_apply] using
    ((pairEnumeration S).trans (pairEquiv hm)).sum_comp q

theorem internalTableMap_smul {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (c : ℂ) (q : CommonParameter (e+h-1)) :
    internalTableMap he hh k (c • q) = c • internalTableMap he hh k q := map_smul _ _ _

theorem externalTableMap_smul {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (c : ℂ) (q : CommonParameter (e+h-1)) :
    externalTableMap he hh k (c • q) = c • externalTableMap he hh k q := map_smul _ _ _

theorem chartFacet_internal_table {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : AtlasFacetFamily e h k) (q : CommonParameter (e+h-1)) :
    tableTransport (facetInternalDimension (chartFacetToActual he hh k d)) (internalTableMap he hh k q) =
      internalPairParameter d.val.1.val (YMEYM.CartesianJacobian20261005.coordinatePath d.val.1.val d.val.2)
        (chartFacetToActual he hh k d).property.2.1 (tableTransport (YMEYM.CartesianPartition20261005.atlasDimension d.val.1) q) :=
  facet_internal_table he hh k (chartFacetToActual he hh k d) q

theorem chartFacet_external_table {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : AtlasFacetFamily e h k) (q : CommonParameter (e+h-1)) :
    tableTransport (facetExternalDimension (chartFacetToActual he hh k d)) (externalTableMap he hh k q) =
      externalPairParameter d.val.1.val (YMEYM.CartesianJacobian20261005.coordinatePath d.val.1.val d.val.2)
        (chartFacetToActual he hh k d).property.2.1 (chartFacetToActual he hh k d).property.2.2.1
        (tableTransport (YMEYM.CartesianPartition20261005.atlasDimension d.val.1) q) :=
  facet_external_table he hh k (chartFacetToActual he hh k d) q

end
end YMEYM.LowerPairTables20261008
