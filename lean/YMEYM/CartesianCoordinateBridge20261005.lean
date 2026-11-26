import YMEYM.CartesianJacobian20261005
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Genuine affine coordinate changes on the actual normalized-gap simplex.
Deleted-root to deleted-last orientation is an integer unit, not assumed +1.
The later Jacobian statements use literal frozen GapChart field readers. -/

namespace YMEYM.CartesianCoordinateBridge20261005

set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005
open scoped BigOperators Topology

def restoreZero {R : Type*} [CommRing R] {m : ℕ} (r : Fin (m + 1))
    (y : Fin m → R) : Fin (m + 1) → R := r.insertNth (-(∑ i, y i)) y

def deleteCoordinate {R : Type*} {m : ℕ} (r : Fin (m + 1))
    (v : Fin (m + 1) → R) : Fin m → R := r.removeNth v

theorem restoreZero_sum {R : Type*} [CommRing R] {m : ℕ} (r : Fin (m + 1))
    (y : Fin m → R) : ∑ j, restoreZero r y j = 0 := by
  simp [restoreZero]

theorem restoreZero_delete {R : Type*} [CommRing R] {m : ℕ}
    (r : Fin (m + 1)) (v : Fin (m + 1) → R) (hv : ∑ j, v j = 0) :
    restoreZero r (deleteCoordinate r v) = v := by
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · have hs := Fin.add_sum_removeNth r v
    rw [hv] at hs
    exact (eq_neg_of_add_eq_zero_left hs).symm
  · rfl

theorem delete_restoreZero {R : Type*} [CommRing R] {m : ℕ}
    (r : Fin (m + 1)) (y : Fin m → R) : deleteCoordinate r (restoreZero r y) = y := by
  simp [deleteCoordinate, restoreZero]

def restoreLinear {R : Type*} [CommRing R] {m : ℕ} (r : Fin (m + 1)) :
    (Fin m → R) →ₗ[R] (Fin (m + 1) → R) where
  toFun := restoreZero r
  map_add' := by
    intro x y
    funext j
    rcases Fin.eq_self_or_eq_succAbove r j with rfl | ⟨k, rfl⟩
    · simp [restoreZero, Finset.sum_add_distrib, add_comm]
    · simp [restoreZero]
  map_smul' := by
    intro c x
    funext j
    rcases Fin.eq_self_or_eq_succAbove r j with rfl | ⟨k, rfl⟩
    · simp [restoreZero, Finset.mul_sum]
    · simp [restoreZero]

def deleteLinear {R : Type*} [CommRing R] {m : ℕ} (r : Fin (m + 1)) :
    (Fin (m + 1) → R) →ₗ[R] (Fin m → R) where
  toFun := deleteCoordinate r
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def cutLinear {R : Type*} [CommRing R] {m : ℕ} (r q : Fin (m + 1)) :
    (Fin m → R) →ₗ[R] (Fin m → R) := (deleteLinear q).comp (restoreLinear r)

theorem cutLinear_apply {R : Type*} [CommRing R] {m : ℕ} (r q : Fin (m + 1))
    (y : Fin m → R) (i : Fin m) : cutLinear r q y i = restoreZero r y (q.succAbove i) := rfl

theorem cutLinear_inverse {R : Type*} [CommRing R] {m : ℕ} (r q : Fin (m + 1)) :
    (cutLinear (R := R) q r).comp (cutLinear r q) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  funext i
  change deleteCoordinate r
    (restoreZero q (deleteCoordinate q (restoreZero r y))) i = y i
  rw [restoreZero_delete q _ (restoreZero_sum r y), delete_restoreZero]

def cutMatrix {R : Type*} [CommRing R] {m : ℕ} (r q : Fin (m + 1)) :
    Matrix (Fin m) (Fin m) R := LinearMap.toMatrix' (cutLinear r q)

theorem cutMatrix_reverse_mul {R : Type*} [CommRing R] {m : ℕ} (r q : Fin (m + 1)) :
    cutMatrix (R := R) q r * cutMatrix r q = 1 := by
  rw [cutMatrix, cutMatrix, ← LinearMap.toMatrix'_comp, cutLinear_inverse]
  simp

theorem cutMatrix_int_det_isUnit {m : ℕ} (r q : Fin (m + 1)) :
    IsUnit (cutMatrix (R := ℤ) r q).det := by
  have h := congrArg Matrix.det (cutMatrix_reverse_mul (R := ℤ) r q)
  rw [Matrix.det_mul, Matrix.det_one] at h
  refine ⟨⟨(cutMatrix (R := ℤ) r q).det, (cutMatrix (R := ℤ) q r).det, ?_, h⟩, rfl⟩
  simpa only [mul_comm] using h

theorem cutMatrix_intCast {m : ℕ} (r q : Fin (m + 1)) :
    cutMatrix (R := ℝ) r q = (cutMatrix (R := ℤ) r q).map (fun x => (x : ℝ)) := by
  ext i j
  simp only [cutMatrix, Matrix.map_apply, LinearMap.toMatrix'_apply]
  rw [cutLinear_apply, cutLinear_apply]
  rcases Fin.eq_self_or_eq_succAbove r (q.succAbove i) with h | ⟨k, h⟩
  · simp [restoreZero, h, Pi.single_apply]
  · simp [restoreZero, h, Pi.single_apply]

theorem cutMatrix_signed_det {m : ℕ} (r q : Fin (m + 1)) :
    (cutMatrix (R := ℝ) r q).det = ((cutMatrix (R := ℤ) r q).det : ℝ) := by
  rw [cutMatrix_intCast, Int.cast_det]

theorem cutMatrix_abs_det {m : ℕ} (r q : Fin (m + 1)) :
    |(cutMatrix (R := ℝ) r q).det| = 1 := by
  rw [cutMatrix_signed_det, ← Int.cast_abs,
    Int.isUnit_iff_abs_eq.mp (cutMatrix_int_det_isUnit r q)]
  simp

theorem cutMatrix_one_swapped_det :
    (cutMatrix (R := ℝ) (0 : Fin 2) (1 : Fin 2)).det = -1 := by
  rw [Matrix.det_fin_one]
  simp only [cutMatrix, LinearMap.toMatrix'_apply, cutLinear_apply]
  norm_num [restoreZero, Pi.single_apply]

def restoreOne {m : ℕ} (r : Fin (m + 1)) (y : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  r.insertNth (1 - ∑ i, y i) y

theorem restoreOne_sum {m : ℕ} (r : Fin (m + 1)) (y : Fin m → ℝ) :
    ∑ j, restoreOne r y j = 1 := by simp [restoreOne]

theorem restoreOne_delete {m : ℕ} (r : Fin (m + 1))
    (v : Fin (m + 1) → ℝ) (hv : ∑ j, v j = 1) :
    restoreOne r (deleteCoordinate r v) = v := by
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · have hs := Fin.add_sum_removeNth r v
    rw [hv] at hs
    exact (eq_sub_of_add_eq hs).symm
  · rfl

def restoreCLM {m : ℕ} (r : Fin (m + 1)) :
    (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi
    (r.insertNth (-sumProjection) (fun i => ContinuousLinearMap.proj i))

def deleteCLM {m : ℕ} (q : Fin (m + 1)) :
    (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (q.succAbove i))

def cutCLM {m : ℕ} (r q : Fin (m + 1)) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (deleteCLM q).comp (restoreCLM r)

theorem restoreCLM_apply {m : ℕ} (r : Fin (m + 1)) (y : Fin m → ℝ) :
    restoreCLM r y = restoreZero r y := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove r j with rfl | ⟨k, rfl⟩ <;>
    simp [restoreCLM, restoreZero, sumProjection, ContinuousLinearMap.proj_apply]

theorem cutCLM_toLinearMap {m : ℕ} (r q : Fin (m + 1)) :
    (cutCLM r q).toLinearMap = cutLinear (R := ℝ) r q := by
  apply LinearMap.ext
  intro y
  funext i
  change (restoreCLM r y) (q.succAbove i) = restoreZero r y (q.succAbove i)
  rw [restoreCLM_apply]

theorem restoreOne_hasFDerivAt {m : ℕ} (r : Fin (m + 1)) (y : Fin m → ℝ) :
    HasFDerivAt (restoreOne r) (restoreCLM r) y := by
  apply hasFDerivAt_pi.mpr
  intro j
  rcases Fin.eq_self_or_eq_succAbove r j with rfl | ⟨k, rfl⟩
  · have he : (fun u : Fin m → ℝ => 1 - ∑ i, u i) =
        (fun _ : Fin m → ℝ => (1 : ℝ)) -
          (⇑(sumProjection : (Fin m → ℝ) →L[ℝ] ℝ) : (Fin m → ℝ) → ℝ) := by
      funext u
      simp [sumProjection]
    simpa [restoreOne, restoreCLM, he] using
      (hasFDerivAt_const (1 : ℝ) y).sub (sumProjection.hasFDerivAt)
  · simpa [restoreOne, restoreCLM] using hasFDerivAt_apply k y

def cutAffine {m : ℕ} (r q : Fin (m + 1)) (y : Fin m → ℝ) : Fin m → ℝ :=
  deleteCoordinate q (restoreOne r y)

theorem cutAffine_inverse {m : ℕ} (r q : Fin (m + 1)) (y : Fin m → ℝ) :
    cutAffine q r (cutAffine r q y) = y := by
  unfold cutAffine
  rw [restoreOne_delete q _ (restoreOne_sum r y)]
  simp [deleteCoordinate, restoreOne]

theorem cutAffine_hasFDerivAt {m : ℕ} (r q : Fin (m + 1)) (y : Fin m → ℝ) :
    HasFDerivAt (cutAffine r q) (cutCLM r q) y := by
  exact (deleteCLM q).hasFDerivAt.comp y (restoreOne_hasFDerivAt r y)

theorem cutAffine_fderiv_matrix {m : ℕ} (r q : Fin (m + 1)) (y : Fin m → ℝ) :
    matrixOfCLM (fderiv ℝ (cutAffine r q) y) = cutMatrix (R := ℝ) r q := by
  rw [(cutAffine_hasFDerivAt r q y).fderiv]
  simp only [matrixOfCLM, cutCLM_toLinearMap, cutMatrix]

theorem cutAffine_fderiv_abs_det {m : ℕ} (r q : Fin (m + 1)) (y : Fin m → ℝ) :
    |Matrix.det (fun (i j : Fin m) => fderiv ℝ (cutAffine r q) y (Pi.single j 1) i)| = 1 := by
  change |(matrixOfCLM (fderiv ℝ (cutAffine r q) y)).det| = 1
  rw [cutAffine_fderiv_matrix]
  exact cutMatrix_abs_det r q

def cumulative {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), x j

def cumulativeCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi (fun i =>
    ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), ContinuousLinearMap.proj j)

theorem cumulativeCLM_apply {m : ℕ} (x : Fin m → ℝ) : cumulativeCLM m x = cumulative x := by
  funext i
  simp [cumulativeCLM, cumulative, ContinuousLinearMap.proj_apply]

theorem cumulative_hasFDerivAt {m : ℕ} (x : Fin m → ℝ) :
    HasFDerivAt cumulative (cumulativeCLM m) x := by
  have he : (fun y => cumulativeCLM m y) = cumulative := funext cumulativeCLM_apply
  rw [← he]
  exact (cumulativeCLM m).hasFDerivAt

theorem cumulativeCLM_matrix (m : ℕ) (i j : Fin m) :
    matrixOfCLM (cumulativeCLM m) i j = if j ≤ i then 1 else 0 := by
  rw [matrixOfCLM_apply, cumulativeCLM_apply]
  simp [cumulative, Pi.single_apply]

theorem cumulativeCLM_det (m : ℕ) : (matrixOfCLM (cumulativeCLM m)).det = 1 := by
  have htri : (matrixOfCLM (cumulativeCLM m)).IsLowerTriangular := by
    intro i j h
    rw [cumulativeCLM_matrix]
    exact ite_eq_right (not_le_of_gt h)
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp only [cumulativeCLM_matrix, le_refl, ite_true, Finset.prod_const_one]

theorem cumulative_fderiv_det {m : ℕ} (x : Fin m → ℝ) :
    Matrix.det (fun (i j : Fin m) => fderiv ℝ cumulative x (Pi.single j 1) i) = 1 := by
  change (matrixOfCLM (fderiv ℝ cumulative x)).det = 1
  rw [(cumulative_hasFDerivAt x).fderiv]
  exact cumulativeCLM_det m

def shapeRoot (S : GapShape) (hS : 0 < S.size) : Fin (S.size - 1 + 1) :=
  Fin.cast (gapCountSucc S hS).symm (rootIndex S hS)

/-- Direct finite reader of every old normalized gap in its original inorder. -/
def fullNormalizedGap (S : GapShape) (hS : 0 < S.size) (t : Fin (S.size - 1) → ℝ)
    (j : Fin (S.size - 1 + 1)) : ℝ :=
  (rootChart S t).normalizedGaps[(Fin.cast (gapCountSucc S hS) j).val]'(by
    rw [normalizedGaps_length, rootChart_shape]
    exact (Fin.cast (gapCountSucc S hS) j).isLt)

theorem literal_fullNormalizedGap_ofFn (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) :
    List.ofFn (fullNormalizedGap S hS t) = (rootChart S t).normalizedGaps := by
  have hlen : (rootChart S t).normalizedGaps.length = S.size - 1 + 1 := by
    rw [normalizedGaps_length, rootChart_shape, gapCountSucc S hS]
  simpa [fullNormalizedGap] using
    ofFn_get_cast (rootChart S t).normalizedGaps hlen (fun x => x)

theorem fullNormalizedGap_sum (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (hD : normalizer S t ≠ 0) :
    ∑ j, fullNormalizedGap S hS t j = 1 := by
  rw [← List.sum_ofFn, literal_fullNormalizedGap_ofFn, GapChart.normalizedGaps, sum_map_div]
  exact div_self hD

theorem fullNormalizedGap_root_delete (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) :
    deleteCoordinate (shapeRoot S hS) (fullNormalizedGap S hS t) =
      actualNormalizedMap S hS t := by
  rfl

def actualLastGapMap (S : GapShape) (hS : 0 < S.size) (t : Fin (S.size - 1) → ℝ)
    (i : Fin (S.size - 1)) : ℝ := fullNormalizedGap S hS t i.castSucc

theorem actualLastGapMap_eq_cut (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (hD : normalizer S t ≠ 0) :
    actualLastGapMap S hS t =
      cutAffine (shapeRoot S hS) (Fin.last (S.size - 1)) (actualNormalizedMap S hS t) := by
  symm
  unfold cutAffine
  rw [← fullNormalizedGap_root_delete, restoreOne_delete _ _ (fullNormalizedGap_sum S hS t hD)]
  funext i
  simp [deleteCoordinate, Fin.removeNth, actualLastGapMap]

theorem normalizer_continuousAt (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) : ContinuousAt (normalizer S) t := by
  have he : normalizer S = fun u => simplexDenominator (rawMap S u) := by
    funext u
    exact normalizer_eq_one_add_sum S hS u
  rw [he]
  exact ((simplexDenominator_hasFDerivAt (rawMap S t)).comp t
    (rawMap_hasFDerivAt S t)).continuousAt

def rootNormalizedDerivative (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    (Fin (S.size - 1) → ℝ) →L[ℝ] (Fin (S.size - 1) → ℝ) :=
  (normalizationDerivative (rawMap S t)).comp (productDerivative (coordinatePath S) t)

theorem actualNormalizedMap_hasFDerivAt (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (hD : normalizer S t ≠ 0) :
    HasFDerivAt (actualNormalizedMap S hS) (rootNormalizedDerivative S t) t := by
  rw [actualNormalizedMap_eq_normalizedMap]
  exact normalizedMap_hasFDerivAt S hS t hD

def lastGapDerivative (S : GapShape) (hS : 0 < S.size) (t : Fin (S.size - 1) → ℝ) :
    (Fin (S.size - 1) → ℝ) →L[ℝ] (Fin (S.size - 1) → ℝ) :=
  (cutCLM (shapeRoot S hS) (Fin.last (S.size - 1))).comp (rootNormalizedDerivative S t)

/-- The affine equality is used only near D≠0. At D=0 the totalized old
normalized field is zero, whereas restoring a missing coordinate inserts 1. -/
theorem actualLastGapMap_hasFDerivAt (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (hD : normalizer S t ≠ 0) :
    HasFDerivAt (actualLastGapMap S hS) (lastGapDerivative S hS t) t := by
  have hf := (cutAffine_hasFDerivAt (shapeRoot S hS) (Fin.last (S.size - 1))
    (actualNormalizedMap S hS t)).comp t (actualNormalizedMap_hasFDerivAt S hS t hD)
  apply hf.congr_of_eventuallyEq
  exact ((normalizer_continuousAt S hS t).eventually_ne hD).mono
    (fun u hu => actualLastGapMap_eq_cut S hS u hu)

theorem actualLastGapMap_fderiv_matrix (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (hD : normalizer S t ≠ 0) :
    matrixOfCLM (fderiv ℝ (actualLastGapMap S hS) t) =
      cutMatrix (R := ℝ) (shapeRoot S hS) (Fin.last (S.size - 1)) *
        matrixOfCLM (fderiv ℝ (actualNormalizedMap S hS) t) := by
  rw [(actualLastGapMap_hasFDerivAt S hS t hD).fderiv,
    (actualNormalizedMap_hasFDerivAt S hS t hD).fderiv]
  rw [lastGapDerivative, matrixOfCLM_comp]
  simp only [matrixOfCLM, cutCLM_toLinearMap, cutMatrix]

theorem normalizer_ne_zero_openCube (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) : normalizer S t ≠ 0 := by
  have hd := (actual_normalizer_bounds S hS t (fun i => ⟨(ht i).1.le, (ht i).2.le⟩)).1
  exact (lt_of_lt_of_le zero_lt_one hd).ne'

theorem actualLastGapMap_abs_det (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    |Matrix.det (fun (i j : Fin (S.size - 1)) =>
      fderiv ℝ (actualLastGapMap S hS) t (Pi.single j 1) i)| =
      ((rootChart S t).rawGaps.sum)⁻¹ ^ S.size *
        ∏ j, t j ^ ((subtreeShape S (coordinatePath S j)).size - 1) := by
  change |(matrixOfCLM (fderiv ℝ (actualLastGapMap S hS) t)).det| = _
  rw [actualLastGapMap_fderiv_matrix S hS t (normalizer_ne_zero_openCube S hS t ht),
    Matrix.det_mul, abs_mul, cutMatrix_abs_det, one_mul]
  exact actualNormalizedMap_abs_det S hS t ht

/-- Literal cumulative points, using all old normalized gaps before the
given point index. Endpoints and consecutive gap identity are proved below. -/
def fullOrderedPoint (S : GapShape) (hS : 0 < S.size) (t : Fin (S.size - 1) → ℝ)
    (k : Fin (S.size - 1 + 2)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (S.size - 1 + 1) => j.val < k.val),
    fullNormalizedGap S hS t j

def actualOrderedInteriorMap (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (i : Fin (S.size - 1)) : ℝ :=
  fullOrderedPoint S hS t i.succ.castSucc

theorem fullOrderedPoint_zero (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) : fullOrderedPoint S hS t 0 = 0 := by
  simp [fullOrderedPoint]

theorem fullOrderedPoint_last (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (hD : normalizer S t ≠ 0) :
    fullOrderedPoint S hS t (Fin.last (S.size - 1 + 1)) = 1 := by
  have he : Finset.univ.filter (fun j : Fin (S.size - 1 + 1) => j.val < S.size - 1 + 1) =
      Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro j _
    exact j.isLt
  simp only [fullOrderedPoint, Fin.val_last, he]
  exact fullNormalizedGap_sum S hS t hD

theorem actualOrderedInteriorMap_eq_cumulative (S : GapShape) (hS : 0 < S.size) :
    actualOrderedInteriorMap S hS = fun t => cumulative (actualLastGapMap S hS t) := by
  funext t i
  simp only [actualOrderedInteriorMap, fullOrderedPoint, Fin.val_castSucc, Fin.val_succ,
    Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  have hi : ¬ S.size - 1 < i.val + 1 := by omega
  simp only [Fin.val_castSucc, Fin.val_last, hi, ite_false, add_zero]
  simp only [cumulative, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  have he : j.val < i.val + 1 ↔ j ≤ i := by simp only [Fin.le_def]; omega
  simp only [he, actualLastGapMap]

theorem actualOrderedInteriorMap_hasFDerivAt (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (hD : normalizer S t ≠ 0) :
    HasFDerivAt (actualOrderedInteriorMap S hS)
      ((cumulativeCLM (S.size - 1)).comp (lastGapDerivative S hS t)) t := by
  rw [actualOrderedInteriorMap_eq_cumulative]
  exact (cumulative_hasFDerivAt (actualLastGapMap S hS t)).comp t
    (actualLastGapMap_hasFDerivAt S hS t hD)

theorem actualOrderedInteriorMap_fderiv_matrix (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (hD : normalizer S t ≠ 0) :
    matrixOfCLM (fderiv ℝ (actualOrderedInteriorMap S hS) t) =
      matrixOfCLM (cumulativeCLM (S.size - 1)) *
        matrixOfCLM (fderiv ℝ (actualLastGapMap S hS) t) := by
  rw [(actualOrderedInteriorMap_hasFDerivAt S hS t hD).fderiv,
    (actualLastGapMap_hasFDerivAt S hS t hD).fderiv, matrixOfCLM_comp]

theorem actualOrderedInteriorMap_abs_det (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    |Matrix.det (fun (i j : Fin (S.size - 1)) =>
      fderiv ℝ (actualOrderedInteriorMap S hS) t (Pi.single j 1) i)| =
      ((rootChart S t).rawGaps.sum)⁻¹ ^ S.size *
        ∏ j, t j ^ ((subtreeShape S (coordinatePath S j)).size - 1) := by
  change |(matrixOfCLM (fderiv ℝ (actualOrderedInteriorMap S hS) t)).det| = _
  rw [actualOrderedInteriorMap_fderiv_matrix S hS t (normalizer_ne_zero_openCube S hS t ht),
    Matrix.det_mul, cumulativeCLM_det, one_mul]
  exact actualLastGapMap_abs_det S hS t ht

theorem actualOrderedInteriorMap_signed_det (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    Matrix.det (fun (i j : Fin (S.size - 1)) =>
      fderiv ℝ (actualOrderedInteriorMap S hS) t (Pi.single j 1) i) =
      ((cutMatrix (R := ℤ) (shapeRoot S hS) (Fin.last (S.size - 1))).det : ℝ) *
        (((rootChart S t).rawGaps.sum)⁻¹ ^ S.size *
          ∏ j, t j ^ ((subtreeShape S (coordinatePath S j)).size - 1)) := by
  change (matrixOfCLM (fderiv ℝ (actualOrderedInteriorMap S hS) t)).det = _
  have hD := normalizer_ne_zero_openCube S hS t ht
  rw [actualOrderedInteriorMap_fderiv_matrix S hS t hD, Matrix.det_mul,
    cumulativeCLM_det, one_mul, actualLastGapMap_fderiv_matrix S hS t hD,
    Matrix.det_mul, cutMatrix_signed_det]
  exact congrArg (fun x : ℝ =>
    ((cutMatrix (R := ℤ) (shapeRoot S hS) (Fin.last (S.size - 1))).det : ℝ) * x)
    (actualNormalizedMap_fderiv_det S hS t ht)

theorem fullOrderedPoint_consecutive (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (i : Fin (S.size - 1 + 1)) :
    fullOrderedPoint S hS t i.succ - fullOrderedPoint S hS t i.castSucc =
      fullNormalizedGap S hS t i := by
  have he : Finset.univ.filter (fun j : Fin (S.size - 1 + 1) => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin (S.size - 1 + 1) => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hji : j = i
      · exact Or.inl hji
      · right
        have hn : j.val ≠ i.val := by intro hh; exact hji (Fin.ext hh)
        omega
    · rintro (rfl | h) <;> omega
  have hi : i ∉ Finset.univ.filter (fun j : Fin (S.size - 1 + 1) => j.val < i.val) := by
    simp
  simp only [fullOrderedPoint, Fin.val_succ, Fin.val_castSucc, he,
    Finset.sum_insert hi]
  ring

theorem fullOrderedPoint_consecutiveGaps (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) :
    consecutiveGaps (fullOrderedPoint S hS t) = (rootChart S t).normalizedGaps := by
  simp only [consecutiveGaps, fullOrderedPoint_consecutive]
  exact literal_fullNormalizedGap_ofFn S hS t

theorem fullNormalizedGap_pos (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1)
    (j : Fin (S.size - 1 + 1)) : 0 < fullNormalizedGap S hS t j := by
  have hroot := rootChart_rootAdmissible S hS t ht
  have hpos := (rootAdmissible_normalizedGaps_unit (rootChart S t) hroot).1
  apply hpos
  exact List.getElem_mem _

theorem fullOrderedPoint_strictMono (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    StrictMono (fullOrderedPoint S hS t) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h := fullOrderedPoint_consecutive S hS t i
  exact sub_pos.mp (h.symm ▸ fullNormalizedGap_pos S hS t ht i)

theorem one_gap_positive : 0 < (GapShape.node .leaf .leaf).size := Nat.zero_lt_succ 0

theorem one_gap_ordered_abs_det
    (t : Fin ((GapShape.node .leaf .leaf).size - 1) → ℝ) :
    |Matrix.det (fun (i j : Fin ((GapShape.node .leaf .leaf).size - 1)) =>
      fderiv ℝ (actualOrderedInteriorMap (GapShape.node .leaf .leaf) one_gap_positive)
        t (Pi.single j 1) i)| = 1 := by
  change |(matrixOfCLM (fderiv ℝ
    (actualOrderedInteriorMap (GapShape.node .leaf .leaf) one_gap_positive) t)).det| = 1
  have : IsEmpty (Fin ((GapShape.node .leaf .leaf).size - 1)) := by
    change IsEmpty (Fin 0)
    infer_instance
  have hd : (matrixOfCLM (fderiv ℝ
    (actualOrderedInteriorMap (GapShape.node .leaf .leaf) one_gap_positive) t)).det = 1 :=
    Matrix.det_isEmpty
  rw [hd]
  norm_num

def normalizedNodeWeight (S : GapShape) (t : Fin (S.size - 1) → ℝ) (p : Path) : ℝ :=
  pathWeight (ratioAt S t) p / normalizer S t

theorem literal_normalizedNodeWeights (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    (rootChart S t).normalizedGaps = (nodePaths S).map (normalizedNodeWeight S t) := by
  unfold normalizedNodeWeight normalizer
  rw [GapChart.normalizedGaps, rootChart_rawGaps, List.map_map]
  rfl

theorem normalizedNodeWeight_pos (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1)
    (p : Path) (hp : p ∈ nodePaths S) : 0 < normalizedNodeWeight S t p := by
  have hroot := rootChart_rootAdmissible S hS t ht
  have hmem : pathWeight (ratioAt S t) p ∈ (rootChart S t).rawGaps := by
    rw [rootChart_rawGaps]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have hweight := ((rootAdmissible_rawGaps_bounds _ hroot).2 _ hmem).1
  have hD := (actual_normalizer_bounds S hS t (fun i => ⟨(ht i).1.le, (ht i).2.le⟩)).1
  exact div_pos hweight (lt_of_lt_of_le zero_lt_one hD)

theorem pathWeight_parent_mul (x : Path → ℝ) (p : Path) (hne : p ≠ []) :
    pathWeight x p = pathWeight x p.dropLast * x p := by
  have hsplit := List.dropLast_append_getLast hne
  calc
    pathWeight x p = pathWeight x (p.dropLast ++ [p.getLast hne]) :=
      congrArg (pathWeight x) hsplit.symm
    _ = pathWeight x p.dropLast * x (p.dropLast ++ [p.getLast hne]) := by
      rw [pathWeight_append]
      simp only [descendantWeight, mul_one]
    _ = pathWeight x p.dropLast * x p := by rw [hsplit]

theorem normalizedNodeWeight_parent_mul (S : GapShape) (t : Fin (S.size - 1) → ℝ)
    (p : Path) (hne : p ≠ []) :
    normalizedNodeWeight S t p = normalizedNodeWeight S t p.dropLast * ratioAt S t p := by
  simp only [normalizedNodeWeight, pathWeight_parent_mul _ p hne]
  ring

theorem list_map_eq_values {A B : Type*} (l : List A) (f g : A → B)
    (he : l.map f = l.map g) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hs := List.cons.inj he
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs.1
    · exact ih hs.2 x hx

/-- Actual finite ratio reconstruction from adjacent tree-node gap quotients.
This is injectivity for one fixed shape, not disjointness of different shapes. -/
theorem rootChart_normalizedGaps_injOn (S : GapShape) (hS : 0 < S.size) :
    Set.InjOn (fun t : Fin (S.size - 1) → ℝ => (rootChart S t).normalizedGaps)
      {t | ∀ i, 0 < t i ∧ t i < 1} := by
  intro t ht u hu he
  change (rootChart S t).normalizedGaps = (rootChart S u).normalizedGaps at he
  rw [literal_normalizedNodeWeights, literal_normalizedNodeWeights] at he
  have hvalues := list_map_eq_values _ _ _ he
  funext i
  let p := coordinatePath S i
  have hpinfo := (nonrootPaths_mem_iff S p).mp (coordinatePath_mem S i)
  have hparent : p.dropLast ∈ nodePaths S := nodePaths_prefix_closed S p hpinfo.1 p.dropLast
    ⟨[p.getLast hpinfo.2], (List.dropLast_append_getLast hpinfo.2).symm⟩
  have hp := hvalues p hpinfo.1
  rw [normalizedNodeWeight_parent_mul S t p hpinfo.2,
    normalizedNodeWeight_parent_mul S u p hpinfo.2,
    hvalues p.dropLast hparent] at hp
  have hpar := (normalizedNodeWeight_pos S hS u hu p.dropLast hparent).ne'
  have hr : ratioAt S t p = ratioAt S u p := mul_left_cancel₀ hpar hp
  simpa only [p, ratioAt_coordinatePath] using hr

theorem actualNormalizedMap_injOn (S : GapShape) (hS : 0 < S.size) :
    Set.InjOn (actualNormalizedMap S hS) {t | ∀ i, 0 < t i ∧ t i < 1} := by
  intro t ht u hu he
  have htf : restoreOne (shapeRoot S hS) (actualNormalizedMap S hS t) =
      fullNormalizedGap S hS t := by
    rw [← fullNormalizedGap_root_delete]
    exact restoreOne_delete _ _ (fullNormalizedGap_sum S hS t
      (normalizer_ne_zero_openCube S hS t ht))
  have huf : restoreOne (shapeRoot S hS) (actualNormalizedMap S hS u) =
      fullNormalizedGap S hS u := by
    rw [← fullNormalizedGap_root_delete]
    exact restoreOne_delete _ _ (fullNormalizedGap_sum S hS u
      (normalizer_ne_zero_openCube S hS u hu))
  have hfull : fullNormalizedGap S hS t = fullNormalizedGap S hS u :=
    htf.symm.trans ((congrArg (restoreOne (shapeRoot S hS)) he).trans huf)
  apply rootChart_normalizedGaps_injOn S hS ht hu
  calc
    (rootChart S t).normalizedGaps = List.ofFn (fullNormalizedGap S hS t) :=
      (literal_fullNormalizedGap_ofFn S hS t).symm
    _ = List.ofFn (fullNormalizedGap S hS u) := congrArg List.ofFn hfull
    _ = (rootChart S u).normalizedGaps := literal_fullNormalizedGap_ofFn S hS u

end
end YMEYM.CartesianCoordinateBridge20261005
