import YMEYM.ActualDensityFace20261008

/-! Genuine Pi face-measure sewing for a single actual consecutive chart.
Almost-everywhere strict coordinates handle the Ioc convention. The positive
remaining Mellin channels imply convergence of the face and both lower factors. -/
namespace YMEYM.ActualDensityFaceIntegral20261008
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCoordinateSplit20261007
open YMEYM.HamiltonPathDensity20261005 YMEYM.CartesianDensityControls20261005
open YMEYM.ActualPairKobaNielsen20261005 YMEYM.PhysicalKNParameters20261005
open YMEYM.WorldsheetKNCollision20261005 YMEYM.WorldsheetGaugeChain20261005
open YMEYM.ActualKNPairTables20261008 YMEYM.ActualKNCollarLimit20261008
open YMEYM.ActualCollarPoints20261008 YMEYM.ActualDirectedPTCollar20261008
open YMEYM.ActualDensityCollar20261008 YMEYM.ActualDensityFace20261008
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.FiniteCornerFace20261005 YMEYM.CartesianGraftFaceMeasure20261007
open YMEYM.CartesianGraftFaceIntegral20261007 YMEYM.CornerTransverseResidue20261005

/-- The exact Ioc product measure has mass one, including Fin 0. -/
theorem cubeMeasure_probability (k : ℕ) :
    IsProbabilityMeasure (cubeMeasure : Measure (Fin k → ℝ)) := by
  constructor
  simp only [cubeMeasure, Measure.pi_univ]
  simp [unitIntervalMeasure]

/-- The upper coordinate endpoints are genuine null hyperplanes in the finite Pi measure. -/
theorem ae_strictCube {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ᵐ t : ι → ℝ ∂cubeMeasure, ∀ i, 0 < t i ∧ t i < 1 := by
  have hn : ∀ᵐ t : ι → ℝ ∂cubeMeasure, ∀ i, t i ≠ 1 :=
    ae_all_iff.mpr (fun i => Measure.ae_eval_ne (fun _ : ι => unitIntervalMeasure) i 1)
  filter_upwards [ae_mem_openCube, hn] with t ht hnt
  intro i
  exact ⟨(mem_openCube.mp ht i).1, lt_of_le_of_ne (mem_openCube.mp ht i).2 (hnt i)⟩

/-- Both actual lower strict cubes hold almost everywhere in the proved product measure. -/
theorem ae_lower_strictCube (S : GapShape) (p : Path) :
    ∀ᵐ a : LowerFaceParameters S p ∂(cubeMeasure.prod cubeMeasure),
      (∀ j, 0 < a.1 j ∧ a.1 j < 1) ∧ (∀ j, 0 < a.2 j ∧ a.2 j < 1) := by
  have he : ∀ᵐ a : LowerFaceParameters S p ∂(cubeMeasure.prod cubeMeasure),
      ∀ j, 0 < a.1 j ∧ a.1 j < 1 := (Measure.quasiMeasurePreserving_fst
        (μ := (cubeMeasure : Measure (Fin ((prune S p).size - 1) → ℝ)))
        (ν := (cubeMeasure : Measure (Fin ((subtreeShape S p).size - 1) → ℝ)))).ae ae_strictCube
  have ht : ∀ᵐ a : LowerFaceParameters S p ∂(cubeMeasure.prod cubeMeasure),
      ∀ j, 0 < a.2 j ∧ a.2 j < 1 := (Measure.quasiMeasurePreserving_snd
        (μ := (cubeMeasure : Measure (Fin ((prune S p).size - 1) → ℝ)))
        (ν := (cubeMeasure : Measure (Fin ((subtreeShape S p).size - 1) → ℝ)))).ae ae_strictCube
  exact he.and ht

/-- Equality of the original product-face integrand and actual lower density factors, a.e. -/
theorem actualDensity_faceProduct_ae_lower (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0) :
    faceProductIntegrand S p hp hne (actualChartNumerator S (shape_pos_of_nodePath S p hp) Q q)
      (mellinExponentMap S (shape_pos_of_nodePath S p hp) q) =ᵐ[cubeMeasure.prod cubeMeasure]
      (fun a : LowerFaceParameters S p => lowerWordDensityProduct S p hp hne Q lo hi hlohi q a.1 a.2) := by
  filter_upwards [ae_lower_strictCube S p] with a ha
  exact actualDensity_faceProduct_eq_lower S p hp hne Q lo hi hlohi hmem q a.1 a.2 ha.1 ha.2 hsig

/-- Exact integral sewing; this bare equality uses the total Bochner integral convention. -/
theorem actual_face_integral_eq_lower_product_measure (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0) :
    finiteCornerIntegral
      (faceNumerator (radialCoordinate S p hp hne) (actualChartNumerator S (shape_pos_of_nodePath S p hp) Q q))
      (faceExponent (radialCoordinate S p hp hne) (mellinExponentMap S (shape_pos_of_nodePath S p hp) q)) =
      ∫ a : LowerFaceParameters S p, lowerWordDensityProduct S p hp hne Q lo hi hlohi q a.1 a.2
        ∂(cubeMeasure.prod cubeMeasure) := by
  rw [finiteCornerIntegral_face_product]
  exact integral_congr_ae (actualDensity_faceProduct_ae_lower S p hp hne Q lo hi hlohi hmem q hsig)

/-- Remaining positive real Mellin channels give actual product integrability. -/
theorem lowerWordDensityProduct_integrable (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0)
    (hσ : ∀ i : FaceIndex (radialCoordinate S p hp hne),
      0 < (mellinExponentMap S (shape_pos_of_nodePath S p hp) q i).re) :
    Integrable (fun a : LowerFaceParameters S p => lowerWordDensityProduct S p hp hne Q lo hi hlohi q a.1 a.2)
      (cubeMeasure.prod cubeMeasure) := by
  have hf := actualFaceIntegrand_integrable S p hp hne
    (actualChartNumerator_continuousOn S (shape_pos_of_nodePath S p hp) Q q) hσ
  exact ((actualFaceIntegrand_integrable_iff S p hp hne _ _).mp hf).congr
    (actualDensity_faceProduct_ae_lower S p hp hne Q lo hi hlohi hmem q hsig)

/-- Nonzero actual determinant on the strict cube follows from the frozen derivative formula. -/
theorem actualJacobian_ne_zero_strict (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    actualJacobian S hS t ≠ 0 := by
  rw [actualJacobian, actualOrderedInteriorMap_abs_det S hS t ht]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (normalizer_ne_zero_openCube S hS t ht)))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ht i).1.ne'))

/-- Actual finite KN never vanishes when all actual sorted pair distances are positive. -/
theorem actualFiniteKN_ne_zero_strict (S : GapShape) (hS : 0 < S.size)
    (q : PairParameter S) (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    actualFiniteKN S hS q t ≠ 0 := by
  rw [actualFiniteKN_distanceProduct S hS q t ht]
  apply Finset.prod_ne_zero_iff.mpr
  intro a _
  rw [distancePower, abs_of_pos (pairDistance_pos S hS t ht a)]
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (pairDistance_pos S hS t ht a).ne'))

/-- The signed internal lower factor is nonzero; this does not assume its integral is nonzero. -/
theorem internalWordDensity_ne_zero (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S) (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hT : ∀ j, 0 < tT j ∧ tT j < 1) :
    internalWordDensity S p hp Q lo hi hlohi q tT ≠ 0 := by
  unfold internalWordDensity
  exact mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (actualJacobian_ne_zero_strict _ _ tT hT))
      (inv_ne_zero (internal_word_denominator_ne_zero p hp hne Q lo hi hlohi hmem tT hT)))
    (actualFiniteKN_ne_zero_strict _ _ _ tT hT)

/-- The genuine contracted lower factor is also nonzero on its strict cube. -/
theorem externalWordDensity_ne_zero (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S) (tE : Fin ((prune S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) :
    externalWordDensity S p hp hne Q lo hi q tE ≠ 0 := by
  unfold externalWordDensity
  exact mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (actualJacobian_ne_zero_strict _ _ tE hE))
      (inv_ne_zero (external_word_denominator_ne_zero p hp hne Q lo hi hlohi hmem tE hE)))
    (actualFiniteKN_ne_zero_strict _ _ _ tE hE)

/-- Product integrability and the proved nonzero actual factors imply each lower integral converges. -/
theorem lowerWordDensities_integrable (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0)
    (hσ : ∀ i : FaceIndex (radialCoordinate S p hp hne),
      0 < (mellinExponentMap S (shape_pos_of_nodePath S p hp) q i).re) :
    Integrable (externalWordDensity S p hp hne Q lo hi q) cubeMeasure ∧
      Integrable (internalWordDensity S p hp Q lo hi hlohi q) cubeMeasure := by
  let _ := cubeMeasure_probability ((prune S p).size - 1)
  let _ := cubeMeasure_probability ((subtreeShape S p).size - 1)
  have hf := lowerWordDensityProduct_integrable S p hp hne Q lo hi hlohi hmem q hsig hσ
  have hTne : ∀ᵐ tT : Fin ((subtreeShape S p).size - 1) → ℝ ∂cubeMeasure,
      internalWordDensity S p hp Q lo hi hlohi q tT ≠ 0 :=
    ae_strictCube.mono (fun tT htT => internalWordDensity_ne_zero S p hp hne Q lo hi hlohi hmem q tT htT)
  have hEne : ∀ᵐ tE : Fin ((prune S p).size - 1) → ℝ ∂cubeMeasure,
      externalWordDensity S p hp hne Q lo hi q tE ≠ 0 :=
    ae_strictCube.mono (fun tE htE => externalWordDensity_ne_zero S p hp hne Q lo hi hlohi hmem q tE htE)
  obtain ⟨tT, hTf, htT⟩ := (hf.prod_left_ae.and hTne).exists
  obtain ⟨tE, hEf, htE⟩ := (hf.prod_right_ae.and hEne).exists
  change Integrable (fun x => externalWordDensity S p hp hne Q lo hi q x *
    internalWordDensity S p hp Q lo hi hlohi q tT) cubeMeasure at hTf
  change Integrable (fun x => externalWordDensity S p hp hne Q lo hi q tE *
    internalWordDensity S p hp Q lo hi hlohi q x) cubeMeasure at hEf
  exact ⟨(integrable_mul_const_iff (isUnit_iff_ne_zero.mpr htT) _).mp hTf,
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr htE) _).mp hEf⟩

/-- Actual single-chart sewing with convergence of the face and both lower densities proved. -/
theorem actual_single_chart_face_integral_sewing (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0)
    (hσ : ∀ i : FaceIndex (radialCoordinate S p hp hne),
      0 < (mellinExponentMap S (shape_pos_of_nodePath S p hp) q i).re) :
    Integrable (externalWordDensity S p hp hne Q lo hi q) cubeMeasure ∧
    Integrable (internalWordDensity S p hp Q lo hi hlohi q) cubeMeasure ∧
    finiteCornerIntegral
      (faceNumerator (radialCoordinate S p hp hne) (actualChartNumerator S (shape_pos_of_nodePath S p hp) Q q))
      (faceExponent (radialCoordinate S p hp hne) (mellinExponentMap S (shape_pos_of_nodePath S p hp) q)) =
      (∫ tE, externalWordDensity S p hp hne Q lo hi q tE ∂cubeMeasure) *
        (∫ tT, internalWordDensity S p hp Q lo hi hlohi q tT ∂cubeMeasure) := by
  have hh := lowerWordDensities_integrable S p hp hne Q lo hi hlohi hmem q hsig hσ
  refine ⟨hh.1, hh.2, ?_⟩
  rw [actual_face_integral_eq_lower_product_measure S p hp hne Q lo hi hlohi hmem q hsig]
  exact integral_prod_mul _ _

/-- The same proved sewing holds for the frozen named transverse-residue faceIntegral. -/
theorem actual_named_faceIntegral_sewing (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0)
    (hσ : ∀ i : FaceIndex (radialCoordinate S p hp hne),
      0 < (mellinExponentMap S (shape_pos_of_nodePath S p hp) q i).re) :
    faceIntegral (mellinExponentMap S (shape_pos_of_nodePath S p hp))
      (actualChartNumerator S (shape_pos_of_nodePath S p hp) Q) (radialCoordinate S p hp hne) q =
      (∫ tE, externalWordDensity S p hp hne Q lo hi q tE ∂cubeMeasure) *
        (∫ tT, internalWordDensity S p hp Q lo hi hlohi q tT ∂cubeMeasure) :=
  (actual_single_chart_face_integral_sewing S p hp hne Q lo hi hlohi hmem q hsig hσ).2.2
/-- The original actual subtree-consecutive chart predicate supplies the full convergent face sewing. -/
theorem actual_consecutive_chart_faceIntegral_sewing (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hconsecutive : YMEYM.SubtreeFaceSupport20261005.subtreeConsecutive S hS Q v)
    (q : PairParameter S) (hsig : mellinExponentMap S hS q v = 0)
    (hσ : ∀ i : FaceIndex v, 0 < (mellinExponentMap S hS q i).re) :
    let p := coordinatePath S v
    let hp := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).1
    let hne := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).2
    ∃ lo hi : PointIndex S, ∃ hlohi : lo ≤ hi,
      (∀ j, Q j ∈ subtreePointSet S hS p hp ↔ lo ≤ j ∧ j ≤ hi) ∧
      Integrable (externalWordDensity S p hp hne Q lo hi q) cubeMeasure ∧
      Integrable (internalWordDensity S p hp Q lo hi hlohi q) cubeMeasure ∧
      faceIntegral (mellinExponentMap S hS) (actualChartNumerator S hS Q) v q =
        (∫ tE, externalWordDensity S p hp hne Q lo hi q tE ∂cubeMeasure) *
          (∫ tT, internalWordDensity S p hp Q lo hi hlohi q tT ∂cubeMeasure) := by
  let p := coordinatePath S v
  have hp := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).1
  have hne := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).2
  have hr : radialCoordinate S p hp hne = v := radialCoordinate_chart_coordinate v
  have hsig' : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0 := by
    simpa only [hr] using hsig
  have hσ' : ∀ i : FaceIndex (radialCoordinate S p hp hne),
      0 < (mellinExponentMap S (shape_pos_of_nodePath S p hp) q i).re := by
    intro i
    exact hσ ⟨i.val, fun he => i.property (he.trans hr.symm)⟩
  obtain ⟨lo, hi, hlohi, hmem⟩ := hconsecutive
  refine ⟨lo, hi, hlohi, hmem, ?_⟩
  have h := actual_single_chart_face_integral_sewing S p hp hne Q lo hi hlohi hmem q hsig' hσ'
  refine ⟨h.1, h.2.1, ?_⟩
  calc
    _ = faceIntegral (mellinExponentMap S hS) (actualChartNumerator S hS Q)
        (radialCoordinate S p hp hne) q :=
      congrArg (fun w => faceIntegral (mellinExponentMap S hS) (actualChartNumerator S hS Q) w q) hr.symm
    _ = _ := actual_named_faceIntegral_sewing S p hp hne Q lo hi hlohi hmem q hsig' hσ'
/-- Fubini is justified by the proved actual product integrability on the remaining-channel domain. -/
theorem actual_face_density_fubini (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (q : PairParameter S)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0)
    (hσ : ∀ i : FaceIndex (radialCoordinate S p hp hne),
      0 < (mellinExponentMap S (shape_pos_of_nodePath S p hp) q i).re) :
    finiteCornerIntegral
      (faceNumerator (radialCoordinate S p hp hne) (actualChartNumerator S (shape_pos_of_nodePath S p hp) Q q))
      (faceExponent (radialCoordinate S p hp hne) (mellinExponentMap S (shape_pos_of_nodePath S p hp) q)) =
      ∫ tE, ∫ tT, lowerWordDensityProduct S p hp hne Q lo hi hlohi q tE tT ∂cubeMeasure ∂cubeMeasure := by
  rw [actual_face_integral_eq_lower_product_measure S p hp hne Q lo hi hlohi hmem q hsig]
  exact integral_prod _ (lowerWordDensityProduct_integrable S p hp hne Q lo hi hlohi hmem q hsig hσ)

/-- Deleting the radial Mellin coordinate removes exactly one normalization degree. -/
theorem actual_face_dimension_split (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    S.size - 2 = ((prune S p).size - 1) + ((subtreeShape S p).size - 1) := by
  have h := ratio_dimension_split S p hp hne
  omega

/-- Exact alpha bookkeeping for the single-chart face coefficient. This does not
assert the meromorphic residue change of variable from sigma_I to a physical s_I. -/
theorem actual_named_faceIntegral_alpha_sewing (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (s : PairParameter S) (a : ℂ)
    (hsig : a * subtreePairSum S (shape_pos_of_nodePath S p hp) s (radialCoordinate S p hp hne) = 0)
    (hσ : ∀ i : FaceIndex (radialCoordinate S p hp hne),
      0 < (a * subtreePairSum S (shape_pos_of_nodePath S p hp) s i).re) :
    a ^ (S.size - 2) * faceIntegral (mellinExponentMap S (shape_pos_of_nodePath S p hp))
      (actualChartNumerator S (shape_pos_of_nodePath S p hp) Q) (radialCoordinate S p hp hne)
        (YMEYM.PhysicalKNDensity20261005.kinematicLine S s a) =
      (a ^ ((prune S p).size - 1) *
        ∫ tE, externalWordDensity S p hp hne Q lo hi
          (YMEYM.PhysicalKNDensity20261005.kinematicLine S s a) tE ∂cubeMeasure) *
      (a ^ ((subtreeShape S p).size - 1) *
        ∫ tT, internalWordDensity S p hp Q lo hi hlohi
          (YMEYM.PhysicalKNDensity20261005.kinematicLine S s a) tT ∂cubeMeasure) := by
  have hsig' : mellinExponentMap S (shape_pos_of_nodePath S p hp)
      (YMEYM.PhysicalKNDensity20261005.kinematicLine S s a) (radialCoordinate S p hp hne) = 0 := by
    rw [mellin_kinematicLine_exact]
    exact hsig
  have hσ' : ∀ i : FaceIndex (radialCoordinate S p hp hne),
      0 < (mellinExponentMap S (shape_pos_of_nodePath S p hp)
        (YMEYM.PhysicalKNDensity20261005.kinematicLine S s a) i).re := by
    intro i
    rw [mellin_kinematicLine_exact]
    exact hσ i
  rw [actual_named_faceIntegral_sewing S p hp hne Q lo hi hlohi hmem _ hsig' hσ',
    actual_face_dimension_split S p hp hne, pow_add]
  ring
end
end YMEYM.ActualDensityFaceIntegral20261008