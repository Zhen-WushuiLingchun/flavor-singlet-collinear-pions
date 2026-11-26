import YMEYM.CartesianCoordinateSplit20261007
import YMEYM.FiniteCornerFace20261005

/-! Actual radial-face coordinates and their lower product Pi measure.
The source measure is the old lower-dimensional FaceIndex cubeMeasure. -/

namespace YMEYM.CartesianGraftFaceMeasure20261007

set_option autoImplicit false
noncomputable section
open MeasureTheory
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCoordinateSplit20261007
open YMEYM.FiniteCornerMellin20261005 YMEYM.FiniteCornerFace20261005
open scoped BigOperators

abbrev LowerFaceCoordinates (S : GapShape) (p : Path) :=
  Fin ((prune S p).size - 1) ⊕ Fin ((subtreeShape S p).size - 1)

abbrev LowerFaceParameters (S : GapShape) (p : Path) :=
  (Fin ((prune S p).size - 1) → ℝ) × (Fin ((subtreeShape S p).size - 1) → ℝ)

/-- Literal actual surviving ratio indices, carrying proof of radial deletion. -/
def faceCoordinateEmbedding (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    LowerFaceCoordinates S p → FaceIndex (radialCoordinate S p hp hne)
  | .inl j => ⟨externalCoordinate S p j, external_radial_disjoint S p hp hne j⟩
  | .inr j => ⟨internalCoordinate S p hp j, internal_radial_disjoint S p hp hne j⟩

theorem faceCoordinateEmbedding_injective (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    Function.Injective (faceCoordinateEmbedding S p hp hne) := by
  intro a b hab
  have he := congrArg Subtype.val hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (externalCoordinate_injective S p he)
    | inr b => exact False.elim (external_internal_disjoint S p hp a b he)
  | inr a =>
    cases b with
    | inl b => exact False.elim (external_internal_disjoint S p hp b a he.symm)
    | inr b => exact congrArg Sum.inr (internalCoordinate_injective S p hp he)

theorem faceCoordinateEmbedding_surjective (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    Function.Surjective (faceCoordinateEmbedding S p hp hne) := by
  intro i
  rcases ratio_coordinate_partition S p hp hne i.val with hr | ⟨j, hj⟩ | ⟨j, hj⟩
  · exact False.elim (i.property hr)
  · exact ⟨.inl j, Subtype.ext hj.symm⟩
  · exact ⟨.inr j, Subtype.ext hj.symm⟩

/-- The proved full coordinate partition with its radial Unit removed. -/
def faceCoordinateEquiv (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    FaceIndex (radialCoordinate S p hp hne) ≃ LowerFaceCoordinates S p :=
  (Equiv.ofBijective (faceCoordinateEmbedding S p hp hne)
    ⟨faceCoordinateEmbedding_injective S p hp hne, faceCoordinateEmbedding_surjective S p hp hne⟩).symm

theorem faceCoordinateEquiv_symm (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (a : LowerFaceCoordinates S p) :
    (faceCoordinateEquiv S p hp hne).symm a = faceCoordinateEmbedding S p hp hne a := rfl

/-- Reindex surviving coordinates, then split the actual finite sum index. -/
def faceParameterEquiv (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    (FaceIndex (radialCoordinate S p hp hne) → ℝ) ≃ᵐ LowerFaceParameters S p :=
  (MeasurableEquiv.piCongrLeft (fun _ : LowerFaceCoordinates S p => ℝ)
    (faceCoordinateEquiv S p hp hne)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : LowerFaceCoordinates S p => ℝ))

theorem faceParameterEquiv_external_apply (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (u : FaceIndex (radialCoordinate S p hp hne) → ℝ) (j : Fin ((prune S p).size - 1)) :
    (faceParameterEquiv S p hp hne u).1 j =
      u ⟨externalCoordinate S p j, external_radial_disjoint S p hp hne j⟩ := by
  have he : faceCoordinateEquiv S p hp hne
      ⟨externalCoordinate S p j, external_radial_disjoint S p hp hne j⟩ = .inl j :=
    (faceCoordinateEquiv S p hp hne).apply_symm_apply (.inl j)
  change MeasurableEquiv.piCongrLeft (fun _ : LowerFaceCoordinates S p => ℝ)
    (faceCoordinateEquiv S p hp hne) u (.inl j) = _
  rw [← he]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : LowerFaceCoordinates S p => ℝ)
    (faceCoordinateEquiv S p hp hne) u _

theorem faceParameterEquiv_internal_apply (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (u : FaceIndex (radialCoordinate S p hp hne) → ℝ) (j : Fin ((subtreeShape S p).size - 1)) :
    (faceParameterEquiv S p hp hne u).2 j =
      u ⟨internalCoordinate S p hp j, internal_radial_disjoint S p hp hne j⟩ := by
  have he : faceCoordinateEquiv S p hp hne
      ⟨internalCoordinate S p hp j, internal_radial_disjoint S p hp hne j⟩ = .inr j :=
    (faceCoordinateEquiv S p hp hne).apply_symm_apply (.inr j)
  change MeasurableEquiv.piCongrLeft (fun _ : LowerFaceCoordinates S p => ℝ)
    (faceCoordinateEquiv S p hp hne) u (.inr j) = _
  rw [← he]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : LowerFaceCoordinates S p => ℝ)
    (faceCoordinateEquiv S p hp hne) u _

/-- These are the actual external parameters of the original zero insertion. -/
theorem faceParameterEquiv_external (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (u : FaceIndex (radialCoordinate S p hp hne) → ℝ) :
    (faceParameterEquiv S p hp hne u).1 =
      externalParameters S p (insertZero (radialCoordinate S p hp hne) u) := by
  funext j
  rw [faceParameterEquiv_external_apply, externalParameters_literal]
  exact (insertZero_apply _ u ⟨externalCoordinate S p j, external_radial_disjoint S p hp hne j⟩).symm

theorem faceParameterEquiv_internal (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (u : FaceIndex (radialCoordinate S p hp hne) → ℝ) :
    (faceParameterEquiv S p hp hne u).2 =
      internalParameters S p (insertZero (radialCoordinate S p hp hne) u) := by
  funext j
  rw [faceParameterEquiv_internal_apply, internalParameters_literal S p hp]
  exact (insertZero_apply _ u ⟨internalCoordinate S p hp j, internal_radial_disjoint S p hp hne j⟩).symm

theorem parameterEquiv_insertZero (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (u : FaceIndex (radialCoordinate S p hp hne) → ℝ) :
    parameterEquiv S p hp hne (insertZero (radialCoordinate S p hp hne) u) =
      ((faceParameterEquiv S p hp hne u).1, (0, (faceParameterEquiv S p hp hne u).2)) := by
  apply Prod.ext
  · exact (faceParameterEquiv_external S p hp hne u).symm
  · apply Prod.ext
    · simp [parameterEquiv_radial, insertZero]
    · exact (faceParameterEquiv_internal S p hp hne u).symm

/-- Full parent ratios reconstructed from lower product coordinates on radial zero. -/
def faceReconstruct (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (a : LowerFaceParameters S p) : Fin (S.size - 1) → ℝ :=
  (parameterEquiv S p hp hne).symm (a.1, (0, a.2))

theorem insertZero_faceParameterEquiv_symm (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ []) (a : LowerFaceParameters S p) :
    insertZero (radialCoordinate S p hp hne) ((faceParameterEquiv S p hp hne).symm a) =
      faceReconstruct S p hp hne a := by
  apply (parameterEquiv S p hp hne).injective
  rw [parameterEquiv_insertZero, (faceParameterEquiv S p hp hne).apply_symm_apply]
  exact ((parameterEquiv S p hp hne).apply_symm_apply (a.1, (0, a.2))).symm

theorem faceReconstruct_faceParameterEquiv (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (u : FaceIndex (radialCoordinate S p hp hne) → ℝ) :
    faceReconstruct S p hp hne (faceParameterEquiv S p hp hne u) =
      insertZero (radialCoordinate S p hp hne) u := by
  rw [← insertZero_faceParameterEquiv_symm, (faceParameterEquiv S p hp hne).symm_apply_apply]

/-- Actual restricted Lebesgue Pi factors, not an ambient measure on a zero-measure face. -/
theorem faceParameterEquiv_measurePreserving (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    MeasurePreserving (faceParameterEquiv S p hp hne)
      (cubeMeasure : Measure (FaceIndex (radialCoordinate S p hp hne) → ℝ))
      ((cubeMeasure : Measure (Fin ((prune S p).size - 1) → ℝ)).prod
        (cubeMeasure : Measure (Fin ((subtreeShape S p).size - 1) → ℝ))) := by
  exact (measurePreserving_sumPiEquivProdPi (fun _ : LowerFaceCoordinates S p => unitIntervalMeasure)).comp
    (measurePreserving_piCongrLeft (fun _ : LowerFaceCoordinates S p => unitIntervalMeasure)
      (faceCoordinateEquiv S p hp hne))

/-- Genuine integral transport of arbitrary functions of the two actual restrictions. -/
theorem integral_actual_face_product (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (G : (Fin ((prune S p).size - 1) → ℝ) → (Fin ((subtreeShape S p).size - 1) → ℝ) → ℂ) :
    (∫ u : FaceIndex (radialCoordinate S p hp hne) → ℝ,
      G (externalParameters S p (insertZero (radialCoordinate S p hp hne) u))
        (internalParameters S p (insertZero (radialCoordinate S p hp hne) u)) ∂cubeMeasure) =
      ∫ a : LowerFaceParameters S p, G a.1 a.2 ∂(cubeMeasure.prod cubeMeasure) := by
  rw [← (faceParameterEquiv_measurePreserving S p hp hne).integral_comp' (fun a => G a.1 a.2)]
  simp_rw [faceParameterEquiv_external, faceParameterEquiv_internal]

theorem integrable_actual_face_product_iff (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (G : (Fin ((prune S p).size - 1) → ℝ) → (Fin ((subtreeShape S p).size - 1) → ℝ) → ℂ) :
    Integrable (fun u : FaceIndex (radialCoordinate S p hp hne) → ℝ =>
      G (externalParameters S p (insertZero (radialCoordinate S p hp hne) u))
        (internalParameters S p (insertZero (radialCoordinate S p hp hne) u))) cubeMeasure ↔
      Integrable (fun a : LowerFaceParameters S p => G a.1 a.2) (cubeMeasure.prod cubeMeasure) := by
  have h := (faceParameterEquiv_measurePreserving S p hp hne).integrable_comp_emb
    (faceParameterEquiv S p hp hne).measurableEmbedding (g := fun a => G a.1 a.2)
  simpa only [Function.comp_def, faceParameterEquiv_external, faceParameterEquiv_internal] using h

/-- Fubini keeps the actual integrability condition explicit. -/
theorem integral_actual_face_fubini (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (G : (Fin ((prune S p).size - 1) → ℝ) → (Fin ((subtreeShape S p).size - 1) → ℝ) → ℂ)
    (hG : Integrable (fun a : LowerFaceParameters S p => G a.1 a.2) (cubeMeasure.prod cubeMeasure)) :
    (∫ u : FaceIndex (radialCoordinate S p hp hne) → ℝ,
      G (externalParameters S p (insertZero (radialCoordinate S p hp hne) u))
        (internalParameters S p (insertZero (radialCoordinate S p hp hne) u)) ∂cubeMeasure) =
      ∫ a : Fin ((prune S p).size - 1) → ℝ,
        ∫ b : Fin ((subtreeShape S p).size - 1) → ℝ, G a b ∂cubeMeasure ∂cubeMeasure := by
  rw [integral_actual_face_product S p hp hne G]
  exact integral_prod (fun a : LowerFaceParameters S p => G a.1 a.2) hG

end
end YMEYM.CartesianGraftFaceMeasure20261007