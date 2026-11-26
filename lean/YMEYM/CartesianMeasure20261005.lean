import YMEYM.CartesianPartition20261005
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Actual finite Cartesian atlas change of variables in Lebesgue measure.
The inputs are the literal frozen GapChart coordinate maps, not a
Jacobian or partition supplied as a hypothesis. No worldsheet density,
physical kinematics, analytic continuation or BG identification occurs.
-/

noncomputable section

namespace YMEYM.CartesianMeasure20261005

open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPartition20261005
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

def openCube (m : ℕ) : Set (Fin m → ℝ) := {t | ∀ i, 0 < t i ∧ t i < 1}

theorem openCube_isOpen (m : ℕ) : IsOpen (openCube m) := by
  have he : openCube m = ⋂ i : Fin m, {t : Fin m → ℝ | 0 < t i ∧ t i < 1} := by
    ext t
    simp [openCube]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)

theorem openCube_measurableSet (m : ℕ) : MeasurableSet (openCube m) :=
  (openCube_isOpen m).measurableSet

theorem insertedPoints_coordinate_continuous (m : ℕ) (i : Fin (m + 2)) :
    Continuous (fun u : Fin m → ℝ => insertedPoints u i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [insertedPoints] using (continuous_const : Continuous (fun _ : Fin m → ℝ => (0 : ℝ)))
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [insertedPoints] using (continuous_const : Continuous (fun _ : Fin m → ℝ => (1 : ℝ)))
    · simpa [insertedPoints] using (continuous_apply j : Continuous (fun u : Fin m → ℝ => u j))

theorem orderedInteriorDomain_isOpen (m : ℕ) : IsOpen (orderedInteriorDomain m) := by
  have he : orderedInteriorDomain m = ⋂ i : Fin (m + 2), ⋂ j : Fin (m + 2),
      {u : Fin m → ℝ | i < j → insertedPoints u i < insertedPoints u j} := by
    ext u
    simp [orderedInteriorDomain, StrictMono]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i < j
  · simpa only [hij, true_implies] using isOpen_lt
      (insertedPoints_coordinate_continuous m i) (insertedPoints_coordinate_continuous m j)
  · simp [hij]

theorem orderedInteriorDomain_measurableSet (m : ℕ) : MeasurableSet (orderedInteriorDomain m) :=
  (orderedInteriorDomain_isOpen m).measurableSet

theorem rawMap_contDiff (S : GapShape) : ContDiff ℝ 1 (rawMap S) := by
  rw [show rawMap S = productMap (coordinatePath S) from funext (rawMap_eq_productMap S)]
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ 1 (fun t : Fin (S.size - 1) → ℝ =>
    ∏ j ∈ ancestorSet (coordinatePath S) i, t j)
  exact contDiff_prod (fun j _ => contDiff_apply ℝ ℝ j)

theorem normalizer_contDiff (S : GapShape) (hS : 0 < S.size) :
    ContDiff ℝ 1 (normalizer S) := by
  have he : normalizer S = fun t => 1 + ∑ i, rawMap S t i := by
    funext t
    exact normalizer_eq_one_add_sum S hS t
  rw [he]
  exact contDiff_const.add (ContDiff.sum (fun i _ => (contDiff_pi.mp (rawMap_contDiff S)) i))

theorem actualNormalizedMap_contDiffAt (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (hD : normalizer S t ≠ 0) :
    ContDiffAt ℝ 1 (actualNormalizedMap S hS) t := by
  rw [actualNormalizedMap_eq_normalizedMap]
  apply contDiffAt_pi.mpr
  intro i
  exact ((contDiff_pi.mp (rawMap_contDiff S) i).contDiffAt).div
    (normalizer_contDiff S hS).contDiffAt hD

theorem restoreOne_contDiff {m : ℕ} (r : Fin (m + 1)) : ContDiff ℝ 1 (restoreOne r) := by
  apply contDiff_pi.mpr
  intro j
  rcases Fin.eq_self_or_eq_succAbove r j with rfl | ⟨k, rfl⟩
  · simpa [restoreOne] using
      (contDiff_const : ContDiff ℝ 1 (fun _ : Fin m → ℝ => (1 : ℝ))).sub
        (ContDiff.sum (fun i _ => contDiff_apply ℝ ℝ i))
  · simpa [restoreOne] using (contDiff_apply ℝ ℝ k : ContDiff ℝ 1 (fun y : Fin m → ℝ => y k))

theorem cutAffine_contDiff {m : ℕ} (r q : Fin (m + 1)) : ContDiff ℝ 1 (cutAffine r q) := by
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_pi.mp (restoreOne_contDiff r)) (q.succAbove i)

theorem actualLastGapMap_contDiffAt (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (hD : normalizer S t ≠ 0) :
    ContDiffAt ℝ 1 (actualLastGapMap S hS) t := by
  have hf := (cutAffine_contDiff (shapeRoot S hS) (Fin.last (S.size - 1))).contDiffAt.comp t
    (actualNormalizedMap_contDiffAt S hS t hD)
  apply hf.congr_of_eventuallyEq
  exact ((normalizer_continuousAt S hS t).eventually_ne hD).mono
    (fun u hu => actualLastGapMap_eq_cut S hS u hu)

theorem actualOrderedInteriorMap_contDiffAt (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (hD : normalizer S t ≠ 0) :
    ContDiffAt ℝ 1 (actualOrderedInteriorMap S hS) t := by
  rw [actualOrderedInteriorMap_eq_cumulative]
  simpa only [Function.comp_def, cumulativeCLM_apply] using
    (cumulativeCLM (S.size - 1)).contDiff.contDiffAt.comp t
      (actualLastGapMap_contDiffAt S hS t hD)

/-- Both the domain and codomain use exactly the same cardinality transport.
This definition makes the derivative determinant invariant by equality
elimination; it introduces no unidentified permutation or measure factor. -/
def coordinateTransport {n m : ℕ} (h : n = m)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin m → ℝ) : Fin m → ℝ :=
  fun i => f (parameterTransport h t) (Fin.cast h.symm i)

theorem coordinateTransport_contDiffAt {n m : ℕ} (h : n = m)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin m → ℝ)
    (hf : ContDiffAt ℝ 1 f (parameterTransport h t)) :
    ContDiffAt ℝ 1 (coordinateTransport h f) t := by
  cases h
  exact hf

theorem coordinateTransport_fderiv_det {n m : ℕ} (h : n = m)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin m → ℝ) :
    (fderiv ℝ (coordinateTransport h f) t).det =
      (fderiv ℝ f (parameterTransport h t)).det := by
  cases h
  rfl

theorem atlasInterior_eq_coordinateTransport {m : ℕ} (S : AtlasShape m) :
    atlasInterior S = coordinateTransport (atlasDimension S)
      (actualOrderedInteriorMap S.val (atlasShape_positive S)) := by
  funext t i
  exact atlasInterior_literal S t i

theorem atlasInterior_contDiffAt {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ)
    (ht : t ∈ openCube m) : ContDiffAt ℝ 1 (atlasInterior S) t := by
  rw [atlasInterior_eq_coordinateTransport]
  apply coordinateTransport_contDiffAt
  exact actualOrderedInteriorMap_contDiffAt S.val (atlasShape_positive S) _
    (normalizer_ne_zero_openCube S.val (atlasShape_positive S) _
      (parameterTransport_openCube (atlasDimension S) t ht))

def literalJacobian (S : GapShape) (t : Fin (S.size - 1) → ℝ) : ℝ :=
  ((rootChart S t).rawGaps.sum)⁻¹ ^ S.size *
    ∏ j, t j ^ ((subtreeShape S (coordinatePath S j)).size - 1)

def atlasJacobian {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ) : ℝ :=
  literalJacobian S.val (parameterTransport (atlasDimension S) t)

theorem coordinateTransport_prod_powers {n m : ℕ} (h : n = m)
    (t : Fin m → ℝ) (e : Fin n → ℕ) :
    (∏ j, parameterTransport h t j ^ e j) =
      ∏ j : Fin m, t j ^ e (Fin.cast h.symm j) := by
  cases h
  rfl

/-- The exponent is g=m+1, and the finite product has exactly m nonroot
ratios. The casts carry the predecessor's literal inorder enumeration. -/
theorem atlasJacobian_common_formula {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ) :
    atlasJacobian S t =
      ((rootChart S.val (parameterTransport (atlasDimension S) t)).rawGaps.sum)⁻¹ ^ (m + 1) *
        ∏ j : Fin m, t j ^ ((subtreeShape S.val
          (coordinatePath S.val (Fin.cast (atlasDimension S).symm j))).size - 1) := by
  unfold atlasJacobian literalJacobian
  exact congrArg₂ (· * ·)
    (congrArg (fun k : ℕ =>
      ((rootChart S.val (parameterTransport (atlasDimension S) t)).rawGaps.sum)⁻¹ ^ k)
      (atlasShape_size S))
    (coordinateTransport_prod_powers (atlasDimension S) t
      (fun j => (subtreeShape S.val (coordinatePath S.val j)).size - 1))

theorem fderiv_det_eq_matrix_det {m : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (t : Fin m → ℝ) :
    (fderiv ℝ f t).det = (matrixOfCLM (fderiv ℝ f t)).det := by
  exact (LinearMap.det_toMatrix' (fderiv ℝ f t).toLinearMap).symm

theorem atlasInterior_abs_det {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ)
    (ht : t ∈ openCube m) : |(fderiv ℝ (atlasInterior S) t).det| = atlasJacobian S t := by
  rw [atlasInterior_eq_coordinateTransport, coordinateTransport_fderiv_det,
    fderiv_det_eq_matrix_det]
  exact actualOrderedInteriorMap_abs_det S.val (atlasShape_positive S) _
    (parameterTransport_openCube (atlasDimension S) t ht)

theorem literalJacobian_pos (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) : 0 < literalJacobian S t := by
  have hD : 0 < (rootChart S t).rawGaps.sum := by
    exact lt_of_lt_of_le zero_lt_one
      (actual_normalizer_bounds S hS t (fun i => ⟨(ht i).1.le, (ht i).2.le⟩)).1
  exact mul_pos (pow_pos (inv_pos.mpr hD) _)
    (Finset.prod_pos (fun i _ => pow_pos (ht i).1 _))

theorem atlasJacobian_pos {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ)
    (ht : t ∈ openCube m) : 0 < atlasJacobian S t :=
  literalJacobian_pos S.val (atlasShape_positive S) _
    (parameterTransport_openCube (atlasDimension S) t ht)

theorem atlasInterior_hasFDerivWithinAt {m : ℕ} (S : AtlasShape m)
    (t : Fin m → ℝ) (ht : t ∈ openCube m) :
    HasFDerivWithinAt (atlasInterior S) (fderiv ℝ (atlasInterior S) t) (openCube m) t :=
  ((atlasInterior_contDiffAt S t ht).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt

theorem atlasInterior_fderiv_range {m : ℕ} (S : AtlasShape m)
    (t : Fin m → ℝ) (ht : t ∈ openCube m) :
    (fderiv ℝ (atlasInterior S) t).range = ⊤ := by
  have hd : (fderiv ℝ (atlasInterior S) t).det ≠ 0 := by
    exact abs_pos.mp ((atlasInterior_abs_det S t ht).symm ▸ atlasJacobian_pos S t ht)
  exact (LinearMap.isUnit_iff_range_eq_top _).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))

theorem chartImage_isOpen {m : ℕ} (S : AtlasShape m) : IsOpen (chartImage S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨t, ht, rfl⟩
  have hn := ((atlasInterior_contDiffAt S t ht).hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj
    (atlasInterior_fderiv_range S t ht)
  rw [← hn]
  change (atlasInterior S ⁻¹' chartImage S) ∈ 𝓝 t
  exact Filter.mem_of_superset ((openCube_isOpen m).mem_nhds ht)
    (Set.subset_preimage_image (atlasInterior S) (openCube m))

theorem chartImage_measurableSet {m : ℕ} (S : AtlasShape m) : MeasurableSet (chartImage S) :=
  (chartImage_isOpen S).measurableSet

theorem atlasUnion_isOpen (m : ℕ) : IsOpen (atlasUnion m) :=
  isOpen_iUnion (fun S => chartImage_isOpen S)

theorem atlasUnion_measurableSet (m : ℕ) : MeasurableSet (atlasUnion m) :=
  (atlasUnion_isOpen m).measurableSet

theorem chart_lintegral_change {m : ℕ} (S : AtlasShape m) (F : (Fin m → ℝ) → ℝ≥0∞) :
    ∫⁻ u in chartImage S, F u =
      ∫⁻ t in openCube m, ENNReal.ofReal (atlasJacobian S t) * F (atlasInterior S t) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Fin m → ℝ))
    (openCube_measurableSet m) (atlasInterior_hasFDerivWithinAt S)
    (atlasInterior_injOn S) F
  calc
    _ = ∫⁻ t in openCube m, ENNReal.ofReal |(fderiv ℝ (atlasInterior S) t).det| *
          F (atlasInterior S t) := h
    _ = _ := setLIntegral_congr_fun (openCube_measurableSet m)
      (fun t ht => by rw [atlasInterior_abs_det S t ht])

theorem chart_integrable_iff {m : ℕ} (S : AtlasShape m) (F : (Fin m → ℝ) → ℂ) :
    IntegrableOn F (chartImage S) ↔
      IntegrableOn (fun t => atlasJacobian S t • F (atlasInterior S t)) (openCube m) := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure (Fin m → ℝ)) (openCube_measurableSet m)
    (atlasInterior_hasFDerivWithinAt S) (atlasInterior_injOn S) F
  change IntegrableOn F (atlasInterior S '' openCube m) ↔ _
  rw [h]
  exact integrableOn_congr_fun (fun t ht => by rw [atlasInterior_abs_det S t ht])
    (openCube_measurableSet m)

theorem chart_integral_change {m : ℕ} (S : AtlasShape m) (F : (Fin m → ℝ) → ℂ) :
    ∫ u in chartImage S, F u =
      ∫ t in openCube m, atlasJacobian S t • F (atlasInterior S t) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Fin m → ℝ))
    (openCube_measurableSet m) (atlasInterior_hasFDerivWithinAt S) (atlasInterior_injOn S) F
  calc
    _ = ∫ t in openCube m, |(fderiv ℝ (atlasInterior S) t).det| •
          F (atlasInterior S t) := h
    _ = _ := setIntegral_congr_fun (openCube_measurableSet m)
      (fun t ht => by rw [atlasInterior_abs_det S t ht])

theorem atlas_chamber_ae (m : ℕ) :
    atlasUnion m =ᵐ[volume] orderedInteriorDomain m :=
  (actual_interior_atlas_cover_ae m).mono (fun _ h => propext h)

/-- A finite sum over the deduplicated frozen shape family. No integrability
or finiteness condition is required for this nonnegative integral identity. -/
theorem chamber_lintegral_change (m : ℕ) (F : (Fin m → ℝ) → ℝ≥0∞) :
    ∫⁻ u in orderedInteriorDomain m, F u =
      ∑ S : AtlasShape m, ∫⁻ t in openCube m,
        ENNReal.ofReal (atlasJacobian S t) * F (atlasInterior S t) := by
  calc
    _ = ∫⁻ u in atlasUnion m, F u := setLIntegral_congr (atlas_chamber_ae m).symm
    _ = ∑' S : AtlasShape m, ∫⁻ u in chartImage S, F u :=
      lintegral_iUnion (fun S => chartImage_measurableSet S)
        (chartImage_pairwiseDisjoint m) F
    _ = ∑ S : AtlasShape m, ∫⁻ u in chartImage S, F u := tsum_fintype _
    _ = _ := Finset.sum_congr rfl (fun S _ => chart_lintegral_change S F)

theorem chamber_integrable_iff (m : ℕ) (F : (Fin m → ℝ) → ℂ) :
    IntegrableOn F (orderedInteriorDomain m) ↔
      ∀ S : AtlasShape m, IntegrableOn
        (fun t => atlasJacobian S t • F (atlasInterior S t)) (openCube m) := by
  rw [integrableOn_congr_set_ae (atlas_chamber_ae m).symm]
  change IntegrableOn F (⋃ S : AtlasShape m, chartImage S) ↔ _
  rw [integrableOn_finite_iUnion]
  exact forall_congr' (fun S => chart_integrable_iff S F)

/-- For the sum of Bochner integrals, the actual chamber integrability
condition is retained. The preceding theorem gives its exact chartwise form. -/
theorem chamber_integral_change (m : ℕ) (F : (Fin m → ℝ) → ℂ)
    (hF : IntegrableOn F (orderedInteriorDomain m)) :
    ∫ u in orderedInteriorDomain m, F u =
      ∑ S : AtlasShape m, ∫ t in openCube m,
        atlasJacobian S t • F (atlasInterior S t) := by
  calc
    _ = ∫ u in atlasUnion m, F u := setIntegral_congr_set (atlas_chamber_ae m).symm
    _ = ∑ S : AtlasShape m, ∫ u in chartImage S, F u :=
      integral_iUnion_fintype (fun S => chartImage_measurableSet S)
        (chartImage_pairwiseDisjoint m)
        (fun S => hF.mono_set (chartImage_subset_orderedDomain S))
    _ = _ := Finset.sum_congr rfl (fun S _ => chart_integral_change S F)

theorem empty_dimension_openCube : openCube 0 = Set.univ := by
  ext t
  simp [openCube]

theorem empty_dimension_atlasInterior (S : AtlasShape 0) : atlasInterior S = id := by
  funext t i
  exact Fin.elim0 i

theorem empty_dimension_atlasJacobian (S : AtlasShape 0) (t : Fin 0 → ℝ) :
    atlasJacobian S t = 1 := by
  rw [← atlasInterior_abs_det S t (by simp [empty_dimension_openCube]),
    empty_dimension_atlasInterior]
  change |LinearMap.det ((fderiv ℝ id t).toLinearMap)| = 1
  rw [LinearMap.det_eq_one_of_subsingleton]
  exact abs_one

end YMEYM.CartesianMeasure20261005

end
