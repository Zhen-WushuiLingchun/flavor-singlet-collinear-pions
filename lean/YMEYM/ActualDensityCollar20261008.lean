import YMEYM.ActualPTJacobianCollar20261008
import YMEYM.ActualKNCollarLimit20261008

/-! The literal actual chart density and its radial coefficient. Both lower
Jacobians and KN factors are actual; the PT factors are the frozen directed
internal/contracted words. No lower amplitude or target factorization is assumed. -/
namespace YMEYM.ActualDensityCollar20261008
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCollar20261007
open YMEYM.HamiltonPathDensity20261005 YMEYM.CartesianDensityControls20261005
open YMEYM.ActualPairKobaNielsen20261005 YMEYM.PhysicalKNParameters20261005
open YMEYM.PhysicalKNDensity20261005 YMEYM.CartesianOpenChainBridge20261005
open YMEYM.WorldsheetGaugeChain20261005
open YMEYM.OpenDenBlockContraction20261005 YMEYM.HamiltonBlockDecomposition20261007
open YMEYM.ActualCollarPoints20261008 YMEYM.ActualDirectedPTCollar20261008
open YMEYM.ActualPTJacobianCollar20261008 YMEYM.ActualKNPairTables20261008
open YMEYM.ActualKNCollarLimit20261008

/-- The same raw density as actual_density_general_table, with no absorbed input table. -/
def actualChartDensity (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (q : PairParameter S) (t : Fin (S.size - 1) → ℝ) : ℂ :=
  ((actualJacobian S hS t * actualOpenPT S hS Q t : ℝ) : ℂ) * actualFiniteKN S hS q t

/-- Literal lower internal directed word with the actual restricted finite pair table. -/
def internalWordDensity (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi) (q : PairParameter S)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ) : ℂ :=
  (actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT : ℂ) *
    openPT ((intervalBlock Q lo hi hlohi).map (internalCollarPoint S p hp tT)) *
    actualFiniteKN (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
      (internalPairParameter S p hp q) tT

/-- Literal contracted directed word with the actual hard/cluster fiber-sum pair table. -/
def externalWordDensity (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (q : PairParameter S)
    (tE : Fin ((prune S p).size - 1) → ℝ) : ℂ :=
  (actualJacobian (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE : ℂ) *
    openPT ((intervalPrefix Q lo).map (externalCollarPoint S p hp hne tE) ++
      [externalCollarNode S p hp hne tE] ++
      (intervalPostfix Q hi).map (externalCollarPoint S p hp hne tE)) *
    actualFiniteKN (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
      (externalPairParameter S p hp hne q) tE

/-- The lower factors in the order of the genuine external/internal product measure. -/
def lowerWordDensityProduct (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi) (q : PairParameter S)
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ) : ℂ :=
  externalWordDensity S p hp hne Q lo hi q tE * internalWordDensity S p hp Q lo hi hlohi q tT

/-- One right radial limit, keeping the principal Mellin peeling and lambda^sigma exact. -/
theorem tendsto_actual_density_radial_quotient (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S) (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1) :
    Tendsto (fun r : ℝ =>
      (r : ℂ) * actualChartDensity S (shape_pos_of_nodePath S p hp) Q q
        (radialParameters S p hp hne tE tT r) /
      (r : ℂ) ^ (mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne)))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0)
      (𝓝 ((collisionLambda S p (radialParameters S p hp hne tE tT 0) : ℂ) ^
        (mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne)) *
        lowerWordDensityProduct S p hp hne Q lo hi hlohi q tE tT)) := by
  have h := (actual_PT_Jacobian_radial_limit p hp hne Q lo hi hlohi hmem tE tT hE hT).mul
    (tendsto_actualFiniteKN_radial_quotient S p hp hne q tE tT hE hT)
  have heq :
      ((actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT : ℂ) *
        openPT ((intervalBlock Q lo hi hlohi).map (internalCollarPoint S p hp tT)) *
        ((actualJacobian (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE : ℂ) *
          openPT ((intervalPrefix Q lo).map (externalCollarPoint S p hp hne tE) ++
            [externalCollarNode S p hp hne tE] ++
            (intervalPostfix Q hi).map (externalCollarPoint S p hp hne tE)))) *
      ((collisionLambda S p (radialParameters S p hp hne tE tT 0) : ℂ) ^
        (mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne)) *
        actualFiniteKN (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
          (internalPairParameter S p hp q) tT *
        actualFiniteKN (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
          (externalPairParameter S p hp hne q) tE) =
      (collisionLambda S p (radialParameters S p hp hne tE tT 0) : ℂ) ^
        (mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne)) *
        lowerWordDensityProduct S p hp hne Q lo hi hlohi q tE tT := by
    unfold lowerWordDensityProduct externalWordDensity internalWordDensity
    ring
  rw [heq] at h
  apply h.congr'
  filter_upwards [] with r
  unfold actualChartDensity
  rw [Complex.ofReal_mul]
  simp only [div_eq_mul_inv]
  ring

/-- On sigma_I=0 the actual radial coefficient is the genuine two lower density product. -/
theorem tendsto_actual_density_sigma_zero (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S) (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0) :
    Tendsto (fun r : ℝ => (r : ℂ) * actualChartDensity S (shape_pos_of_nodePath S p hp) Q q
      (radialParameters S p hp hne tE tT r)) (𝓝[Set.Ioo (0 : ℝ) 1] 0)
      (𝓝 (lowerWordDensityProduct S p hp hne Q lo hi hlohi q tE tT)) := by
  simpa only [hsig, Complex.cpow_zero, div_one, one_mul] using
    tendsto_actual_density_radial_quotient S p hp hne Q lo hi hlohi hmem q tE tT hE hT

/-- The same alpha is used in the literal pair table and proper-subtree Mellin power. -/
theorem mellin_kinematicLine_exact (S : GapShape) (hS : 0 < S.size)
    (s : PairParameter S) (a : ℂ) (v : Fin (S.size - 1)) :
    mellinExponentMap S hS (kinematicLine S s a) v = a * subtreePairSum S hS s v := by
  rw [kinematicLine_apply, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mellinExponentMap_subtree]

/-- Absorption preserves every proper-channel alpha exponent, with no global pair-sum assumption. -/
theorem mellin_kinematicLine_absorption_exact (S : GapShape) (hS : 0 < S.size)
    (s : PairParameter S) (a : ℂ) (v : Fin (S.size - 1)) :
    mellinExponentMap S hS (normalizerAbsorption S (kinematicLine S s a)) v =
      a * subtreePairSum S hS s v := by
  rw [mellinExponentMap_absorption, mellin_kinematicLine_exact]
/-- Actual chart consecutivity chooses the literal lower words once, before varying lower coordinates. -/
theorem actual_consecutive_chart_density_radial_limit (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hconsecutive : YMEYM.SubtreeFaceSupport20261005.subtreeConsecutive S hS Q v)
    (q : PairParameter S) (hsig : mellinExponentMap S hS q v = 0) :
    let p := coordinatePath S v
    let hp := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).1
    let hne := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).2
    ∃ lo hi : PointIndex S, ∃ hlohi : lo ≤ hi,
      (∀ j, Q j ∈ subtreePointSet S hS p hp ↔ lo ≤ j ∧ j ≤ hi) ∧
      ∀ (tE : Fin ((prune S p).size - 1) → ℝ) (tT : Fin ((subtreeShape S p).size - 1) → ℝ),
        (∀ j, 0 < tE j ∧ tE j < 1) → (∀ j, 0 < tT j ∧ tT j < 1) →
        Tendsto (fun r : ℝ => (r : ℂ) * actualChartDensity S hS Q q
          (radialParameters S p hp hne tE tT r)) (𝓝[Set.Ioo (0 : ℝ) 1] 0)
          (𝓝 (lowerWordDensityProduct S p hp hne Q lo hi hlohi q tE tT)) := by
  let p := coordinatePath S v
  have hp := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).1
  have hne := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).2
  have hr : radialCoordinate S p hp hne = v := radialCoordinate_chart_coordinate v
  obtain ⟨lo, hi, hlohi, hmem⟩ := hconsecutive
  refine ⟨lo, hi, hlohi, hmem, ?_⟩
  intro tE tT hE hT
  apply tendsto_actual_density_sigma_zero S p hp hne Q lo hi hlohi hmem q tE tT hE hT
  simpa only [hr] using hsig
end
end YMEYM.ActualDensityCollar20261008