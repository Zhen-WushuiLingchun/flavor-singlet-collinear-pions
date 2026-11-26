import YMEYM.CartesianGraftFaceMeasure20261007
import YMEYM.CornerTransverseResidue20261005

/-! The original lower-dimensional finite-corner face integral is transported
by the actual ratio equivalence. Fubini retains explicit integrability. -/

namespace YMEYM.CartesianGraftFaceIntegral20261007

set_option autoImplicit false
noncomputable section
open MeasureTheory
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCoordinateSplit20261007
open YMEYM.FiniteCornerMellin20261005 YMEYM.FiniteCornerFace20261005
open YMEYM.FiniteCornerParameters20261005 YMEYM.CornerTransverseResidue20261005
open YMEYM.CartesianGraftFaceMeasure20261007
open scoped BigOperators

/-- The parent's exponent restricted to its literal surviving external ratios. -/
def externalExponent (S : GapShape) (p : Path) (σ : Fin (S.size - 1) → ℂ) :
    Fin ((prune S p).size - 1) → ℂ := fun j => σ (externalCoordinate S p j)

def internalExponent (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (σ : Fin (S.size - 1) → ℂ) : Fin ((subtreeShape S p).size - 1) → ℂ :=
  fun j => σ (internalCoordinate S p hp j)

/-- The actual Mellin weight on the deleted radial index, including every shift by 1. -/
theorem face_powerWeight_split (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (σ : Fin (S.size - 1) → ℂ) (u : FaceIndex (radialCoordinate S p hp hne) → ℝ) :
    powerWeight (fun i : FaceIndex (radialCoordinate S p hp hne) => σ i - 1) u =
      powerWeight (fun j => externalExponent S p σ j - 1) (faceParameterEquiv S p hp hne u).1 *
      powerWeight (fun j => internalExponent S p hp σ j - 1) (faceParameterEquiv S p hp hne u).2 := by
  unfold powerWeight
  rw [← (faceCoordinateEquiv S p hp hne).symm.prod_comp
    (fun i : FaceIndex (radialCoordinate S p hp hne) => (u i : ℂ) ^ (σ i - 1))]
  simp only [faceCoordinateEquiv_symm, Fintype.prod_sum_type, faceCoordinateEmbedding,
    faceParameterEquiv_external_apply, faceParameterEquiv_internal_apply,
    externalExponent, internalExponent]

/-- The literal integrand occurring in the frozen finiteCornerIntegral of the face numerator. -/
def actualFaceIntegrand (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (f : (Fin (S.size - 1) → ℝ) → ℂ) (σ : Fin (S.size - 1) → ℂ)
    (u : FaceIndex (radialCoordinate S p hp hne) → ℝ) : ℂ :=
  powerWeight (fun i : FaceIndex (radialCoordinate S p hp hne) => σ i - 1) u *
    faceNumerator (radialCoordinate S p hp hne) f u

/-- Reconstructed parent numerator with the two exact restricted lower Mellin weights. -/
def faceProductIntegrand (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (f : (Fin (S.size - 1) → ℝ) → ℂ) (σ : Fin (S.size - 1) → ℂ)
    (a : LowerFaceParameters S p) : ℂ :=
  powerWeight (fun j => externalExponent S p σ j - 1) a.1 *
    powerWeight (fun j => internalExponent S p hp σ j - 1) a.2 *
      f (faceReconstruct S p hp hne a)

theorem actualFaceIntegrand_eq_product_pullback (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (f : (Fin (S.size - 1) → ℝ) → ℂ) (σ : Fin (S.size - 1) → ℂ)
    (u : FaceIndex (radialCoordinate S p hp hne) → ℝ) :
    actualFaceIntegrand S p hp hne f σ u =
      faceProductIntegrand S p hp hne f σ (faceParameterEquiv S p hp hne u) := by
  unfold actualFaceIntegrand faceProductIntegrand faceNumerator
  rw [face_powerWeight_split, faceReconstruct_faceParameterEquiv]

/-- Actual finite-corner face integral equality with a genuine lower product measure. -/
theorem finiteCornerIntegral_face_product (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (f : (Fin (S.size - 1) → ℝ) → ℂ) (σ : Fin (S.size - 1) → ℂ) :
    finiteCornerIntegral (faceNumerator (radialCoordinate S p hp hne) f)
      (faceExponent (radialCoordinate S p hp hne) σ) =
      ∫ a : LowerFaceParameters S p, faceProductIntegrand S p hp hne f σ a
        ∂(cubeMeasure.prod cubeMeasure) := by
  change (∫ u, actualFaceIntegrand S p hp hne f σ u ∂cubeMeasure) = _
  simp_rw [actualFaceIntegrand_eq_product_pullback]
  exact (faceParameterEquiv_measurePreserving S p hp hne).integral_comp'
    (faceProductIntegrand S p hp hne f σ)

/-- Integrability is transported in both directions, rather than discarded in Fubini. -/
theorem actualFaceIntegrand_integrable_iff (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (f : (Fin (S.size - 1) → ℝ) → ℂ) (σ : Fin (S.size - 1) → ℂ) :
    Integrable (actualFaceIntegrand S p hp hne f σ) cubeMeasure ↔
      Integrable (faceProductIntegrand S p hp hne f σ) (cubeMeasure.prod cubeMeasure) := by
  have he : actualFaceIntegrand S p hp hne f σ =
      (faceProductIntegrand S p hp hne f σ) ∘ (faceParameterEquiv S p hp hne) := by
    funext u
    exact actualFaceIntegrand_eq_product_pullback S p hp hne f σ u
  rw [he]
  exact (faceParameterEquiv_measurePreserving S p hp hne).integrable_comp_emb
    (faceParameterEquiv S p hp hne).measurableEmbedding

theorem finiteCornerIntegral_face_fubini (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (f : (Fin (S.size - 1) → ℝ) → ℂ) (σ : Fin (S.size - 1) → ℂ)
    (hf : Integrable (actualFaceIntegrand S p hp hne f σ) cubeMeasure) :
    finiteCornerIntegral (faceNumerator (radialCoordinate S p hp hne) f)
      (faceExponent (radialCoordinate S p hp hne) σ) =
      ∫ a : Fin ((prune S p).size - 1) → ℝ,
        ∫ b : Fin ((subtreeShape S p).size - 1) → ℝ,
          faceProductIntegrand S p hp hne f σ (a, b) ∂cubeMeasure ∂cubeMeasure := by
  rw [finiteCornerIntegral_face_product S p hp hne f σ]
  exact integral_prod _ ((actualFaceIntegrand_integrable_iff S p hp hne f σ).mp hf)

/-- Actual convergence from the existing continuous face numerator and positive exponents. -/
theorem actualFaceIntegrand_integrable (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    {f : (Fin (S.size - 1) → ℝ) → ℂ} {σ : Fin (S.size - 1) → ℂ}
    (hf : ContinuousOn f YMEYM.FiniteCornerDifference20261005.closedCube)
    (hσ : ∀ i : FaceIndex (radialCoordinate S p hp hne), 0 < (σ i).re) :
    Integrable (actualFaceIntegrand S p hp hne f σ) cubeMeasure := by
  have hface : ContinuousOn (faceNumerator (radialCoordinate S p hp hne) f)
      YMEYM.FiniteCornerDifference20261005.closedCube :=
    hf.comp (insertZero_continuous _).continuousOn (fun _ ht => insertZero_mem_closedCube _ ht)
  exact finiteCornerIntegrand_integrable hface hσ

/-- The original named transverse-residue faceIntegral has this actual product representation. -/
theorem faceIntegral_product {m : ℕ} (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (σ : ParameterSpace m →L[ℂ] (Fin (S.size - 1) → ℂ))
    (f : ParameterSpace m → (Fin (S.size - 1) → ℝ) → ℂ) (q : ParameterSpace m) :
    faceIntegral σ f (radialCoordinate S p hp hne) q =
      ∫ a : LowerFaceParameters S p, faceProductIntegrand S p hp hne (f q) (σ q) a
        ∂(cubeMeasure.prod cubeMeasure) :=
  finiteCornerIntegral_face_product S p hp hne (f q) (σ q)

theorem faceIntegral_fubini {m : ℕ} (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (σ : ParameterSpace m →L[ℂ] (Fin (S.size - 1) → ℂ))
    (f : ParameterSpace m → (Fin (S.size - 1) → ℝ) → ℂ) (q : ParameterSpace m)
    (hf : Integrable (actualFaceIntegrand S p hp hne (f q) (σ q)) cubeMeasure) :
    faceIntegral σ f (radialCoordinate S p hp hne) q =
      ∫ a : Fin ((prune S p).size - 1) → ℝ,
        ∫ b : Fin ((subtreeShape S p).size - 1) → ℝ,
          faceProductIntegrand S p hp hne (f q) (σ q) (a, b) ∂cubeMeasure ∂cubeMeasure :=
  finiteCornerIntegral_face_fubini S p hp hne (f q) (σ q) hf

/-- On the original positive face convergence domain the actual Fubini hypotheses are derived. -/
theorem faceIntegral_fubini_of_continuous {m : ℕ} (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (σ : ParameterSpace m →L[ℂ] (Fin (S.size - 1) → ℂ))
    (f : ParameterSpace m → (Fin (S.size - 1) → ℝ) → ℂ) (q : ParameterSpace m)
    (hf : ContinuousOn (f q) YMEYM.FiniteCornerDifference20261005.closedCube)
    (hσ : ∀ i : FaceIndex (radialCoordinate S p hp hne), 0 < (σ q i).re) :
    faceIntegral σ f (radialCoordinate S p hp hne) q =
      ∫ a : Fin ((prune S p).size - 1) → ℝ,
        ∫ b : Fin ((subtreeShape S p).size - 1) → ℝ,
          faceProductIntegrand S p hp hne (f q) (σ q) (a, b) ∂cubeMeasure ∂cubeMeasure :=
  faceIntegral_fubini S p hp hne σ f q (actualFaceIntegrand_integrable S p hp hne hf hσ)

end
end YMEYM.CartesianGraftFaceIntegral20261007