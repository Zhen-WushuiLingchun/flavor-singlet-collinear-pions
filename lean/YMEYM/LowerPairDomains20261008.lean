import YMEYM.LowerFacetMellin20261008

/-! Exactly the fixed face's remaining positive Mellin domain and small rays. -/
namespace YMEYM.LowerPairDomains20261008
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianPartition20261005
open YMEYM.CartesianSubtreeIncidence20261005 YMEYM.CartesianGraft20261005
open YMEYM.ActualDirectedPTCollar20261008
open YMEYM.CartesianGraftFamily20261007 YMEYM.ActualPeriodTransport20261007
open YMEYM.ActualPeriodAssembly20261007 YMEYM.LowerAtlasFamily20261008
open YMEYM.LowerAtlasOrders20261008 YMEYM.LowerPairTables20261008
open YMEYM.LowerCompatibleChannels20261008 YMEYM.LowerFacetMellin20261008
open scoped BigOperators

def spineShape : ℕ → GapShape
  | 0 => .leaf
  | n+1 => .node .leaf (spineShape n)

theorem spineShape_size (n : ℕ) : (spineShape n).size=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spineShape, GapShape.size, ih]

def canonicalAtlas (m : ℕ) : AtlasShape m :=
  ⟨spineShape (m+1), (mem_shapeFamily_iff _ _).mpr (spineShape_size _)⟩

theorem facet_lower_atlas_surjective {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (E : AtlasShape (e-1)) (T : AtlasShape (h-1)) :
    ∃ d : ActualFacetFamily e h k, facetExternalAtlas he hh k d = E ∧ facetInternalAtlas he hh k d = T := by
  obtain ⟨d,hd⟩ := (actualFacetAtlasEquiv he hh k).surjective (E,T)
  rw [facet_atlas_pair] at hd
  exact ⟨d, congrArg Prod.fst hd, congrArg Prod.snd hd⟩

def facetRemainingPositive {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e+h-1)) : Prop :=
  ∀ v : Fin (d.val.1.size-1), v ≠ radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 →
    0 < (commonChannelSum (facetParentAtlas he hh k d) q v).re

def remainingPositive {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e+h-1)) : Prop :=
  ∀ d : ActualFacetFamily e h k, facetRemainingPositive he hh k d q

def actualRemainingMellinPositive {e h : ℕ} (k : Fin (e + 1)) (q : CommonParameter (e+h-1)) : Prop :=
  ∀ d : ActualFacetFamily e h k, ∀ v : Fin (d.val.1.size-1),
    v ≠ radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 →
    0 < (YMEYM.PhysicalKNParameters20261005.mellinExponentMap d.val.1
      (shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1) (tableTransport (facetParentDimension d) q) v).re

theorem remainingPositive_actual {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e+h-1)) : remainingPositive he hh k q ↔ actualRemainingMellinPositive k q := by
  unfold remainingPositive facetRemainingPositive actualRemainingMellinPositive
  simp only [commonChannelSum_eq_mellin]

theorem facet_remaining_iff_lower {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e+h-1)) (hcut : fixedSigma he hh k q = 0) :
    facetRemainingPositive he hh k d q ↔
      (∀ j, 0 < (commonChannelSum (facetExternalAtlas he hh k d) (externalTableMap he hh k q) j).re) ∧
      (∀ j, 0 < (commonChannelSum (facetInternalAtlas he hh k d) (internalTableMap he hh k q) j).re) := by
  constructor
  · intro hp
    constructor
    · intro j
      rw [facet_external_mellin_on_cut he hh k d q hcut]
      exact hp _ (external_radial_disjoint d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 j)
    · intro j
      rw [facet_internal_mellin]
      exact hp _ (internal_radial_disjoint d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 j)
  · intro hl v hv
    rcases ratio_coordinate_partition d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 v with hr | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact (hv hr).elim
    · rw [← facet_external_mellin_on_cut he hh k d q hcut]
      exact hl.1 j
    · rw [← facet_internal_mellin]
      exact hl.2 j

/-- Quantifies exactly all fixed-cluster facets and no incompatible cut channel. -/
theorem remainingPositive_iff_lower_cones {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e+h-1)) (hcut : fixedSigma he hh k q = 0) :
    remainingPositive he hh k q ↔ externalTableMap he hh k q ∈ convergenceCone (e-1) ∧
      internalTableMap he hh k q ∈ convergenceCone (h-1) := by
  constructor
  · intro hp
    constructor
    · intro E
      obtain ⟨d,hE,_⟩ := facet_lower_atlas_surjective he hh k E (canonicalAtlas (h-1))
      have hv := ((facet_remaining_iff_lower he hh k d q hcut).mp (hp d)).1
      cases hE
      exact hv
    · intro T
      obtain ⟨d,_,hT⟩ := facet_lower_atlas_surjective he hh k (canonicalAtlas (e-1)) T
      have hv := ((facet_remaining_iff_lower he hh k d q hcut).mp (hp d)).2
      cases hT
      exact hv
  · intro hq d
    exact (facet_remaining_iff_lower he hh k d q hcut).mpr
      ⟨hq.1 (facetExternalAtlas he hh k d), hq.2 (facetInternalAtlas he hh k d)⟩

theorem actualRemainingMellin_iff_lower_cones {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e+h-1)) (hcut : fixedSigma he hh k q = 0) :
    actualRemainingMellinPositive k q ↔ externalTableMap he hh k q ∈ convergenceCone (e-1) ∧
      internalTableMap he hh k q ∈ convergenceCone (h-1) := by
  rw [← remainingPositive_actual he hh k q, remainingPositive_iff_lower_cones he hh k q hcut]

def chartRemainingPositive {e h : ℕ} (k : Fin (e + 1)) (q : CommonParameter (e+h-1)) : Prop :=
  ∀ d : AtlasFacetFamily e h k, ∀ v : Fin (d.val.1.val.size-1), v ≠ d.val.2 →
    0 < (commonChannelSum d.val.1 q v).re

theorem chartFacet_remaining_exact {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : AtlasFacetFamily e h k) (q : CommonParameter (e+h-1)) :
    facetRemainingPositive he hh k (chartFacetToActual he hh k d) q ↔
      ∀ v : Fin (d.val.1.val.size-1), v ≠ d.val.2 → 0 < (commonChannelSum d.val.1 q v).re := by
  change (∀ v, v ≠ radialCoordinate d.val.1.val (coordinatePath d.val.1.val d.val.2)
      (chartFacetToActual he hh k d).property.2.1 (chartFacetToActual he hh k d).property.2.2.1 →
    0 < (commonChannelSum d.val.1 q v).re) ↔ _
  rw [radialCoordinate_chart_coordinate]

theorem chartRemainingPositive_iff {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e+h-1)) : chartRemainingPositive k q ↔ remainingPositive he hh k q := by
  constructor
  · intro hc d
    let c := actualFacetToChart he hh k d
    have hv := (chartFacet_remaining_exact he hh k c q).mpr (hc c)
    simpa only [c, actualFacetToChart_inverse] using hv
  · intro hr d
    exact (chartFacet_remaining_exact he hh k d q).mp (hr (chartFacetToActual he hh k d))

theorem chartRemaining_iff_lower_cones {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (q : CommonParameter (e+h-1)) (hcut : fixedSigma he hh k q = 0) :
    chartRemainingPositive k q ↔ externalTableMap he hh k q ∈ convergenceCone (e-1) ∧
      internalTableMap he hh k q ∈ convergenceCone (h-1) := by
  rw [chartRemainingPositive_iff he hh k q, remainingPositive_iff_lower_cones he hh k q hcut]

theorem fixedSigma_smul {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (c : ℂ) (q : CommonParameter (e+h-1)) : fixedSigma he hh k (c • q) = c * fixedSigma he hh k q := by
  rw [← internalTable_sum, internalTableMap_smul]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, internalTable_sum]

/-- A single radius controls all true upper/lower chart absorption maps. -/
theorem exists_small_lower_ray {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (s : CommonParameter (e+h-1)) :
    ∃ ε > 0, ∀ α : ℝ, 0 < α → α < ε → smallParameters ((α : ℂ) • s) ∧
      smallParameters (externalTableMap he hh k ((α : ℂ) • s)) ∧
      smallParameters (internalTableMap he hh k ((α : ℂ) • s)) := by
  obtain ⟨εP,hP,hp⟩ := exists_small_positive_ray s
  obtain ⟨εE,hE,heps⟩ := exists_small_positive_ray (externalTableMap he hh k s)
  obtain ⟨εT,hT,ht⟩ := exists_small_positive_ray (internalTableMap he hh k s)
  refine ⟨min εP (min εE εT), lt_min hP (lt_min hE hT), fun α hα hαε => ?_⟩
  rw [externalTableMap_smul, internalTableMap_smul]
  exact ⟨hp α hα (lt_of_lt_of_le hαε (min_le_left _ _)),
    heps α hα (lt_of_lt_of_le hαε (le_trans (min_le_right _ _) (min_le_left _ _))),
    ht α hα (lt_of_lt_of_le hαε (le_trans (min_le_right _ _) (min_le_right _ _)))⟩

theorem lower_cones_positive_ray {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (s : CommonParameter (e+h-1)) (hcut : fixedSigma he hh k s = 0)
    (hs : remainingPositive he hh k s) (α : ℝ) (hα : 0 < α) :
    fixedSigma he hh k ((α : ℂ) • s) = 0 ∧ remainingPositive he hh k ((α : ℂ) • s) ∧
      externalTableMap he hh k ((α : ℂ) • s) ∈ convergenceCone (e-1) ∧
      internalTableMap he hh k ((α : ℂ) • s) ∈ convergenceCone (h-1) := by
  have hcutα : fixedSigma he hh k ((α : ℂ) • s) = 0 := by rw [fixedSigma_smul, hcut, mul_zero]
  have hc := (remainingPositive_iff_lower_cones he hh k s hcut).mp hs
  have hE := convergenceCone_positive_ray (externalTableMap he hh k s) hc.1 α hα
  have hT := convergenceCone_positive_ray (internalTableMap he hh k s) hc.2 α hα
  rw [← externalTableMap_smul] at hE
  rw [← internalTableMap_smul] at hT
  exact ⟨hcutα, (remainingPositive_iff_lower_cones he hh k _ hcutα).mpr ⟨hE,hT⟩, hE,hT⟩
end
end YMEYM.LowerPairDomains20261008
