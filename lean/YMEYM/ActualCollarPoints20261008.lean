import YMEYM.CartesianCollar20261007
import YMEYM.CartesianCoordinateSplit20261007
import YMEYM.CartesianOpenChainBridge20261005
import YMEYM.OpenPTBlockLimit20261007

/-! A literal radial family with fixed actual lower coordinates, and the
moving finite collar points. All direction factors remain signed. -/
namespace YMEYM.ActualCollarPoints20261008
set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCollar20261007
open YMEYM.CartesianCoordinateSplit20261007
open scoped Topology

/-- Inverse actual coordinate split with the radial ratio left variable. -/
def radialParameters (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ) (r : ℝ) : Fin (S.size - 1) → ℝ :=
  (parameterEquiv S p hp hne).symm (tE, (r, tT))

theorem radialParameters_split (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ) (r : ℝ) :
    externalParameters S p (radialParameters S p hp hne tE tT r) = tE ∧
      radialParameters S p hp hne tE tT r (radialCoordinate S p hp hne) = r ∧
      internalParameters S p (radialParameters S p hp hne tE tT r) = tT := by
  have h := (parameterEquiv S p hp hne).apply_symm_apply (tE, (r, tT))
  exact ⟨congrArg Prod.fst h, congrArg (fun a => a.2.1) h, congrArg (fun a => a.2.2) h⟩

theorem radialParameters_continuous (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ) :
    Continuous (radialParameters S p hp hne tE tT) := by
  apply continuous_pi
  intro i
  change Continuous (fun r => Sum.elim tE (Sum.elim (fun _ => r) tT)
    (coordinateEquiv S p hp hne i))
  rcases coordinateEquiv S p hp hne i with j | j
  · exact continuous_const
  · rcases j with j | j
    · exact continuous_id
    · exact continuous_const

theorem radialParameters_closedCube (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 ≤ tE j ∧ tE j ≤ 1) (hT : ∀ j, 0 ≤ tT j ∧ tT j ≤ 1)
    (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) :
    ∀ i, 0 ≤ radialParameters S p hp hne tE tT r i ∧
      radialParameters S p hp hne tE tT r i ≤ 1 := by
  apply (closedCube_split_iff S p hp hne _).mpr
  obtain ⟨he, hh, ht⟩ := radialParameters_split S p hp hne tE tT r
  simpa only [he, hh, ht] using And.intro hE (And.intro hr hT)

theorem radialParameters_openCube (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) :
    ∀ i, 0 < radialParameters S p hp hne tE tT r i ∧
      radialParameters S p hp hne tE tT r i < 1 := by
  apply (openCube_split_iff S p hp hne _).mpr
  obtain ⟨he, hh, ht⟩ := radialParameters_split S p hp hne tE tT r
  simpa only [he, hh, ht] using And.intro hE (And.intro hr hT)

theorem continuous_pathWeight {B : Type*} [TopologicalSpace B]
    (x : B → Path → ℝ) (hx : ∀ q, Continuous (fun b => x b q)) (p : Path) :
    Continuous (fun b => pathWeight (x b) p) := by
  induction p generalizing x with
  | nil => exact hx []
  | cons a p ih =>
    exact (hx []).mul (ih (fun b q => x b (a :: q)) (fun q => hx (a :: q)))

theorem ratioAt_continuous (S : GapShape) (p : Path) :
    Continuous (fun t : Fin (S.size - 1) → ℝ => ratioAt S t p) := by
  classical
  by_cases hp : p ∈ nonrootPaths S
  · simp only [ratioAt, dite_eq_left hp]
    exact continuous_apply _
  · simp only [ratioAt, dite_eq_right hp]
    exact continuous_const

theorem collisionLambda_radial_continuousAt_zero
    (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 ≤ tE j ∧ tE j ≤ 1) (hT : ∀ j, 0 ≤ tT j ∧ tT j ≤ 1) :
    ContinuousAt (fun r => collisionLambda S p (radialParameters S p hp hne tE tT r)) 0 := by
  let tr := radialParameters S p hp hne tE tT
  have htr := radialParameters_continuous S p hp hne tE tT
  have hc : Continuous (fun r => parentMonomial S p (tr r)) :=
    continuous_pathWeight (fun r => ratioAt S (tr r))
      (fun q => (ratioAt_continuous S q).comp htr) p.dropLast
  have hi : Continuous (fun r => normalizer (subtreeShape S p) (internalParameters S p (tr r))) := by
    have he : (fun r => normalizer (subtreeShape S p) (internalParameters S p (tr r))) =
        fun _ : ℝ => normalizer (subtreeShape S p) tT := by
      funext r
      rw [(radialParameters_split S p hp hne tE tT r).2.2]
    rw [he]
    exact continuous_const
  have hd : ContinuousAt (fun r => normalizer S (tr r)) 0 :=
    (normalizer_continuousAt S (shape_pos_of_nodePath S p hp) (tr 0)).comp htr.continuousAt
  have hd0 : normalizer S (tr 0) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (actual_normalizer_bounds S (shape_pos_of_nodePath S p hp) (tr 0)
      (radialParameters_closedCube S p hp hne tE tT hE hT 0 ⟨le_rfl, zero_le_one⟩)).1).ne'
  exact (hc.continuousAt.mul hi.continuousAt).div hd hd0

theorem collarWidth_radial_tendsto_zero
    (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 ≤ tE j ∧ tE j ≤ 1) (hT : ∀ j, 0 ≤ tT j ∧ tT j ≤ 1) :
    Filter.Tendsto (fun r => collarWidth S p hp hne (radialParameters S p hp hne tE tT r))
      (𝓝 0) (𝓝 0) := by
  have hl := (collisionLambda_radial_continuousAt_zero S p hp hne tE tT hE hT).tendsto
  have h := (show Filter.Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0) from Filter.tendsto_id).mul hl
  simpa only [collarWidth, (radialParameters_split S p hp hne tE tT _).2.1, zero_mul] using h

/-- The actual lower exterior collision node in its sorted point index. -/
def collapsedNode (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    PointIndex (prune S p) :=
  contractPointIndex S p hp hne (internalPointIndex S p hp 0)

theorem collapsedNode_val (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    (collapsedNode S p hp hne).val = subtreeStart S p := by
  change collapsePosition (subtreeStart S p) (subtreeShape S p).size (subtreeStart S p + 0) = _
  apply collapsePosition_middle <;> omega

theorem contract_eq_node_iff (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (k : PointIndex S) :
    contractPointIndex S p hp hne k = collapsedNode S p hp hne ↔
      k ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp := by
  rw [mem_subtreePointSet]
  apply Iff.trans (Fin.ext_iff)
  rw [collapsedNode_val]
  change collapsePosition (subtreeStart S p) (subtreeShape S p).size k.val = subtreeStart S p ↔ _
  dsimp only [CartesianSubtreeIncidence20261005.subtreeGapCount]
  unfold collapsePosition
  omega

theorem contract_eq_iff (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (k l : PointIndex S) :
    contractPointIndex S p hp hne k = contractPointIndex S p hp hne l ↔
      k = l ∨ (k ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ∧
        l ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp) := by
  rw [mem_subtreePointSet, mem_subtreePointSet]
  constructor
  · intro he
    have h := congrArg Fin.val he
    change collapsePosition (subtreeStart S p) (subtreeShape S p).size k.val =
      collapsePosition (subtreeStart S p) (subtreeShape S p).size l.val at h
    dsimp only [CartesianSubtreeIncidence20261005.subtreeGapCount]
    unfold collapsePosition at h
    by_cases he : k = l
    · exact Or.inl he
    · have hv : k.val ≠ l.val := fun hh => he (Fin.ext hh)
      right
      omega
  · rintro (rfl | ⟨hk, hl⟩)
    · rfl
    · dsimp only [CartesianSubtreeIncidence20261005.subtreeGapCount] at hk hl
      apply Fin.ext
      change collapsePosition (subtreeStart S p) (subtreeShape S p).size k.val =
        collapsePosition (subtreeStart S p) (subtreeShape S p).size l.val
      rw [collapsePosition_middle _ _ _ hk.1 hk.2, collapsePosition_middle _ _ _ hl.1 hl.2]

theorem localPointIndex_val_on_subtree (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (k : PointIndex S) (hk : k ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp) :
    (localPointIndex S p k).val = k.val - subtreeStart S p := by
  obtain ⟨hlo, hhi⟩ := (mem_subtreePointSet S (shape_pos_of_nodePath S p hp) p hp k).mp hk
  change min (k.val - subtreeStart S p) (subtreeShape S p).size = _
  apply Nat.min_eq_left
  dsimp only [CartesianSubtreeIncidence20261005.subtreeGapCount] at hhi
  omega

theorem localPointIndex_injective_on_subtree (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (k l : PointIndex S) (hk : k ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp)
    (hl : l ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp)
    (he : localPointIndex S p k = localPointIndex S p l) : k = l := by
  have h := congrArg Fin.val he
  rw [localPointIndex_val_on_subtree S p hp k hk, localPointIndex_val_on_subtree S p hp l hl] at h
  have hklo := ((mem_subtreePointSet S (shape_pos_of_nodePath S p hp) p hp k).mp hk).1
  have hllo := ((mem_subtreePointSet S (shape_pos_of_nodePath S p hp) p hp l).mp hl).1
  apply Fin.ext
  omega

/-- Explicit moving exterior value, with both actual lower coordinates. -/
def movingCollarPoint (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ) (r : ℝ) (k : PointIndex S) : ℂ :=
  ((1 - collarWidth S p hp hne (radialParameters S p hp hne tE tT r)) *
    fullOrderedPoint (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
      tE (contractPointIndex S p hp hne k) +
    collarWidth S p hp hne (radialParameters S p hp hne tE tT r) *
    fullOrderedPoint (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT (localPointIndex S p k) : ℝ)

def movingCollarNode (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ) (r : ℝ) : ℂ :=
  ((1 - collarWidth S p hp hne (radialParameters S p hp hne tE tT r)) *
    fullOrderedPoint (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
      tE (collapsedNode S p hp hne) : ℝ)

def internalCollarPoint (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ) (k : PointIndex S) : ℂ :=
  fullOrderedPoint (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT (localPointIndex S p k)

def externalCollarPoint (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ) (k : PointIndex S) : ℂ :=
  fullOrderedPoint (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
    tE (contractPointIndex S p hp hne k)

def externalCollarNode (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ) : ℂ :=
  fullOrderedPoint (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
    tE (collapsedNode S p hp hne)

theorem movingCollarPoint_actual (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 ≤ tE j ∧ tE j ≤ 1) (hT : ∀ j, 0 ≤ tT j ∧ tT j ≤ 1)
    (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (k : PointIndex S) :
    movingCollarPoint S p hp hne tE tT r k =
      (fullOrderedPoint S (shape_pos_of_nodePath S p hp) (radialParameters S p hp hne tE tT r) k : ℂ) := by
  rw [actual_point_collar S p hp hne _ (radialParameters_closedCube S p hp hne tE tT hE hT r hr) k,
    (radialParameters_split S p hp hne tE tT r).1, (radialParameters_split S p hp hne tE tT r).2.2]
  rfl

theorem movingCollarPoint_cluster (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ) (r : ℝ) (k : PointIndex S)
    (hk : k ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp) :
    movingCollarPoint S p hp hne tE tT r k = movingCollarNode S p hp hne tE tT r +
      (collarWidth S p hp hne (radialParameters S p hp hne tE tT r) : ℂ) *
        internalCollarPoint S p hp tT k := by
  unfold movingCollarPoint movingCollarNode internalCollarPoint
  rw [(contract_eq_node_iff S p hp hne k).mpr hk]
  push_cast
  rfl

theorem radial_filter_neBot : Filter.NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 0) :=
  left_nhdsWithin_Ioo_neBot zero_lt_one

theorem collarWidth_radial_eventually_ne_zero
    (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1) :
    ∀ᶠ r in 𝓝[Set.Ioo (0 : ℝ) 1] 0,
      (collarWidth S p hp hne (radialParameters S p hp hne tE tT r) : ℂ) ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact Complex.ofReal_ne_zero.mpr (collarWidth_pos_transverse S p hp hne _
    (radialParameters_openCube S p hp hne tE tT hE hT r hr)).ne'

theorem movingCollarPoint_tendsto
    (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 ≤ tE j ∧ tE j ≤ 1) (hT : ∀ j, 0 ≤ tT j ∧ tT j ≤ 1)
    (k : PointIndex S) :
    Filter.Tendsto (fun r => movingCollarPoint S p hp hne tE tT r k)
      (𝓝 0) (𝓝 (externalCollarPoint S p hp hne tE k)) := by
  let zE := fullOrderedPoint (prune S p)
    (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE (contractPointIndex S p hp hne k)
  let zT := fullOrderedPoint (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT (localPointIndex S p k)
  have hw := collarWidth_radial_tendsto_zero S p hp hne tE tT hE hT
  have hE' : Filter.Tendsto (fun _ : ℝ => zE) (𝓝 0) (𝓝 zE) := tendsto_const_nhds
  have hT' : Filter.Tendsto (fun _ : ℝ => zT) (𝓝 0) (𝓝 zT) := tendsto_const_nhds
  have h1 : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝 0) (𝓝 1) := tendsto_const_nhds
  have h := ((h1.sub hw).mul hE').add (hw.mul hT')
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, movingCollarPoint, externalCollarPoint, zE, zT, sub_zero, one_mul, zero_mul, add_zero] using hc

theorem movingCollarNode_tendsto
    (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 ≤ tE j ∧ tE j ≤ 1) (hT : ∀ j, 0 ≤ tT j ∧ tT j ≤ 1) :
    Filter.Tendsto (fun r => movingCollarNode S p hp hne tE tT r)
      (𝓝 0) (𝓝 (externalCollarNode S p hp hne tE)) := by
  let zE := fullOrderedPoint (prune S p)
    (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE (collapsedNode S p hp hne)
  have hw := collarWidth_radial_tendsto_zero S p hp hne tE tT hE hT
  have hE' : Filter.Tendsto (fun _ : ℝ => zE) (𝓝 0) (𝓝 zE) := tendsto_const_nhds
  have h1 : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝 0) (𝓝 1) := tendsto_const_nhds
  have h := (h1.sub hw).mul hE'
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, movingCollarNode, externalCollarNode, zE, sub_zero, one_mul] using hc
theorem actual_fullOrderedPoint_radial_tendsto
    (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 ≤ tE j ∧ tE j ≤ 1) (hT : ∀ j, 0 ≤ tT j ∧ tT j ≤ 1)
    (k : PointIndex S) :
    Filter.Tendsto (fun r => (fullOrderedPoint S (shape_pos_of_nodePath S p hp)
      (radialParameters S p hp hne tE tT r) k : ℂ))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (externalCollarPoint S p hp hne tE k)) := by
  apply ((movingCollarPoint_tendsto S p hp hne tE tT hE hT k).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact movingCollarPoint_actual S p hp hne tE tT hE hT r ⟨hr.1.le, hr.2.le⟩ k
end
end YMEYM.ActualCollarPoints20261008
