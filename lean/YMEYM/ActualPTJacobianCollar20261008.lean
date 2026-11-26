import YMEYM.ActualDirectedPTCollar20261008
import YMEYM.CartesianGraftJacobian20261007

/-! The actual positive derivative Jacobian and the signed Hamilton PT give
an exact finite collar density. No integration or physical sewing is used. -/
namespace YMEYM.ActualPTJacobianCollar20261008
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCollar20261007
open YMEYM.CartesianCoordinateSplit20261007 YMEYM.HamiltonPathDensity20261005
open YMEYM.HamiltonBlockDecomposition20261007 YMEYM.OpenPTBlockLimit20261007
open YMEYM.ActualCollarPoints20261008 YMEYM.ActualDirectedPTCollar20261008
open YMEYM.WorldsheetGaugeChain20261005 YMEYM.CartesianGraftJacobian20261007
open scoped Topology

variable {S : GapShape}

/-- The finite identity retains the complete exterior projective scaling.
The radial power becomes the actual epsilon power by polynomial algebra. -/
theorem radial_times_actualJacobian
    (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) :
    r * actualJacobian S (shape_pos_of_nodePath S p hp) (radialParameters S p hp hne tE tT r) =
      collarWidth S p hp hne (radialParameters S p hp hne tE tT r) ^ (subtreeShape S p).size *
      (1 - collarWidth S p hp hne (radialParameters S p hp hne tE tT r)) ^ (prune S p).size *
      actualJacobian (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE *
      actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT := by
  have ht := radialParameters_openCube S p hp hne tE tT hE hT r hr
  have ht' : ∀ i, 0 ≤ radialParameters S p hp hne tE tT r i ∧
      radialParameters S p hp hne tE tT r i ≤ 1 := fun i => ⟨(ht i).1.le, (ht i).2.le⟩
  obtain ⟨he, hrad, htT⟩ := radialParameters_split S p hp hne tE tT r
  have hcount := subtree_pos_of_nodePath S p hp
  have hpow : r * r ^ ((subtreeShape S p).size - 1) = r ^ (subtreeShape S p).size := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hcount]
  rw [actualJacobian_collar S p hp hne _ ht, hrad,
    external_scale_eq_one_sub_width S p hp hne _ ht', he, htT]
  have hw : collarWidth S p hp hne (radialParameters S p hp hne tE tT r) =
      r * collisionLambda S p (radialParameters S p hp hne tE tT r) := by
    simp only [collarWidth, hrad]
  rw [hw, mul_pow]
  calc
    _ = (r * r ^ ((subtreeShape S p).size - 1)) *
        collisionLambda S p (radialParameters S p hp hne tE tT r) ^ (subtreeShape S p).size *
        (1 - r * collisionLambda S p (radialParameters S p hp hne tE tT r)) ^ (prune S p).size *
        actualJacobian (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE *
        actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT := by ring
    _ = _ := by rw [hpow]

theorem actual_PT_Jacobian_collar_identity
    (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) (Q : HamiltonPath S)
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) :
    (r : ℂ) * (actualJacobian S (shape_pos_of_nodePath S p hp) (radialParameters S p hp hne tE tT r) : ℂ) *
      (actualOpenPT S (shape_pos_of_nodePath S p hp) Q (radialParameters S p hp hne tE tT r) : ℂ) =
    ((collarWidth S p hp hne (radialParameters S p hp hne tE tT r) : ℂ) ^ (subtreeShape S p).size *
      (actualOpenPT S (shape_pos_of_nodePath S p hp) Q (radialParameters S p hp hne tE tT r) : ℂ)) *
      (1 - (collarWidth S p hp hne (radialParameters S p hp hne tE tT r) : ℂ)) ^ (prune S p).size *
      (actualJacobian (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE : ℂ) *
      (actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT : ℂ) := by
  rw [← Complex.ofReal_mul, radial_times_actualJacobian p hp hne tE tT hE hT r hr]
  push_cast
  ring

/-- The radial coefficient of the actual local PT times actual Jacobian.
The plus sign and lambda cancellation come from the directed definitions,
not from an assumed lower-amplitude sewing identity. -/
theorem actual_PT_Jacobian_radial_limit
    (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1) :
    Filter.Tendsto (fun r : ℝ =>
      (r : ℂ) * (actualJacobian S (shape_pos_of_nodePath S p hp) (radialParameters S p hp hne tE tT r) : ℂ) *
      (actualOpenPT S (shape_pos_of_nodePath S p hp) Q (radialParameters S p hp hne tE tT r) : ℂ))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0)
      (𝓝 ((actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT : ℂ) *
        openPT ((intervalBlock Q lo hi hlohi).map (internalCollarPoint S p hp tT)) *
        ((actualJacobian (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE : ℂ) *
        openPT ((intervalPrefix Q lo).map (externalCollarPoint S p hp hne tE) ++
          [externalCollarNode S p hp hne tE] ++
          (intervalPostfix Q hi).map (externalCollarPoint S p hp hne tE))))) := by
  have hpt := actual_hamilton_scaled_openPT_radial p hp hne Q lo hi hlohi hmem tE tT hE hT
  have hEc : ∀ j, 0 ≤ tE j ∧ tE j ≤ 1 := fun j => ⟨(hE j).1.le, (hE j).2.le⟩
  have hTc : ∀ j, 0 ≤ tT j ∧ tT j ≤ 1 := fun j => ⟨(hT j).1.le, (hT j).2.le⟩
  have hw := (Complex.continuous_ofReal.tendsto 0).comp
    ((collarWidth_radial_tendsto_zero S p hp hne tE tT hEc hTc).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1)))
  have h0 : Filter.Tendsto (fun r : ℝ => (collarWidth S p hp hne (radialParameters S p hp hne tE tT r) : ℂ))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using hw
  have h1 : Filter.Tendsto (fun _ : ℝ => (1 : ℂ)) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) := tendsto_const_nhds
  have hEJ : Filter.Tendsto
      (fun _ : ℝ => (actualJacobian (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE : ℂ))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0)
      (𝓝 (actualJacobian (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE : ℂ)) := tendsto_const_nhds
  have hTJ : Filter.Tendsto
      (fun _ : ℝ => (actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT : ℂ))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0)
      (𝓝 (actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT : ℂ)) := tendsto_const_nhds
  have h := ((hpt.mul ((h1.sub h0).pow (prune S p).size)).mul hEJ).mul hTJ
  have hlimit :
      (openPT ((intervalBlock Q lo hi hlohi).map (internalCollarPoint S p hp tT)) *
        openPT ((intervalPrefix Q lo).map (externalCollarPoint S p hp hne tE) ++
          [externalCollarNode S p hp hne tE] ++ (intervalPostfix Q hi).map (externalCollarPoint S p hp hne tE))) *
        (1 - (0 : ℂ)) ^ (prune S p).size *
        (actualJacobian (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE : ℂ) *
        (actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT : ℂ) =
      (actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT : ℂ) *
        openPT ((intervalBlock Q lo hi hlohi).map (internalCollarPoint S p hp tT)) *
        ((actualJacobian (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE : ℂ) *
        openPT ((intervalPrefix Q lo).map (externalCollarPoint S p hp hne tE) ++
          [externalCollarNode S p hp hne tE] ++
          (intervalPostfix Q hi).map (externalCollarPoint S p hp hne tE))) := by
    simp only [sub_zero, one_pow, mul_one]
    ring
  rw [hlimit] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (actual_PT_Jacobian_collar_identity p hp hne Q tE tT hE hT r hr).symm

/-- The actual chart support predicate also supplies the local PT/J limit. -/
theorem actual_consecutive_chart_PT_Jacobian_radial_limit
    (hS : 0 < S.size) (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hconsecutive : YMEYM.SubtreeFaceSupport20261005.subtreeConsecutive S hS Q v)
    (tE : Fin ((prune S (coordinatePath S v)).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S (coordinatePath S v)).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1) :
    let p := coordinatePath S v
    let hp := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).1
    let hne := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).2
    ∃ lo hi : PointIndex S, ∃ hlohi : lo ≤ hi,
      Filter.Tendsto (fun r : ℝ =>
        (r : ℂ) * (actualJacobian S hS (radialParameters S p hp hne tE tT r) : ℂ) *
        (actualOpenPT S hS Q (radialParameters S p hp hne tE tT r) : ℂ))
        (𝓝[Set.Ioo (0 : ℝ) 1] 0)
        (𝓝 ((actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT : ℂ) *
          (actualJacobian (prune S p) (prune_pos_of_nonroot S p hS hne) tE : ℂ) *
          lowerDirectedPTProduct p hp hne Q lo hi hlohi tE tT)) := by
  let p := coordinatePath S v
  have hp := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).1
  have hne := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).2
  obtain ⟨lo, hi, hlohi, hmem⟩ := hconsecutive
  refine ⟨lo, hi, hlohi, ?_⟩
  have h := actual_PT_Jacobian_radial_limit p hp hne Q lo hi hlohi hmem tE tT hE hT
  convert h using 1
  apply congrArg (fun z : ℂ => 𝓝 z)
  unfold lowerDirectedPTProduct
  ring
end
end YMEYM.ActualPTJacobianCollar20261008
