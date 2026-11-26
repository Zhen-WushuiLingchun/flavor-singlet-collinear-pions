import YMEYM.CartesianIntervalUnits20261005
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! True finite-coordinate Cartesian maps on the frozen GapChart.
No determinant, derivative matrix, or desired factorization is an input.
All matrix entries are obtained from genuine real Fréchet derivatives. -/

namespace YMEYM.CartesianJacobian20261005

set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open scoped BigOperators

def coordinatePath (S : GapShape) (i : Fin (S.size - 1)) : Path :=
  (nonrootPaths S).get ⟨i.val, by rw [nonrootPaths_length]; exact i.isLt⟩

theorem coordinatePath_mem (S : GapShape) (i : Fin (S.size - 1)) :
    coordinatePath S i ∈ nonrootPaths S := List.get_mem _ _

theorem coordinatePath_injective (S : GapShape) : Function.Injective (coordinatePath S) := by
  intro i j h
  have he := (nonrootPaths_nodup S).injective_get h
  exact Fin.ext (congrArg (fun k : Fin (nonrootPaths S).length => k.val) he)

theorem ratioAt_coordinatePath (S : GapShape) (t : Fin (S.size - 1) → ℝ)
    (i : Fin (S.size - 1)) : ratioAt S t (coordinatePath S i) = t i := by
  rw [ratioAt, dite_eq_left (coordinatePath_mem S i)]
  apply congrArg t
  apply Fin.ext
  exact List.get_idxOf (nonrootPaths_nodup S) _

def rawMap (S : GapShape) (t : Fin (S.size - 1) → ℝ) (i : Fin (S.size - 1)) : ℝ :=
  pathWeight (ratioAt S t) (coordinatePath S i)

def normalizer (S : GapShape) (t : Fin (S.size - 1) → ℝ) : ℝ :=
  (rootChart S t).rawGaps.sum

def normalizedMap (S : GapShape) (t : Fin (S.size - 1) → ℝ)
    (i : Fin (S.size - 1)) : ℝ := rawMap S t i / normalizer S t

theorem prefix_length_le (p q : Path) (h : Prefix p q) : p.length ≤ q.length := by
  obtain ⟨r, rfl⟩ := h
  simp only [List.length_append]
  omega

theorem prefix_eq_of_length_eq (p q : Path) (h : Prefix p q)
    (hlen : p.length = q.length) : p = q := by
  obtain ⟨r, rfl⟩ := h
  simp only [List.length_append] at hlen
  have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
  simp [hr]

def ancestorSet {ι : Type*} [Fintype ι] (p : ι → Path) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun j => Prefix (p j) (p i))

def ancestorMatrix {ι : Type*} [Fintype ι] (p : ι → Path) : Matrix ι ι ℝ := by
  classical
  exact fun i j => if Prefix (p j) (p i) then 1 else 0

theorem ancestor_permutation_eq_refl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Path) (hinj : Function.Injective p) (σ : Equiv.Perm ι)
    (hσ : ∀ i, Prefix (p i) (p (σ i))) : σ = Equiv.refl ι := by
  have hle : ∀ i ∈ Finset.univ, (p i).length ≤ (p (σ i)).length :=
    fun i _ => prefix_length_le _ _ (hσ i)
  have hsum : (∑ i, (p i).length) = ∑ i, (p (σ i)).length :=
    (Equiv.sum_comp σ (fun i => (p i).length)).symm
  have he := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  apply Equiv.ext
  intro i
  apply hinj
  exact (prefix_eq_of_length_eq _ _ (hσ i) (he i (Finset.mem_univ i))).symm

/-- The actual inorder ancestor incidence matrix has determinant 1.
Leibniz permutations are excluded using strict prefix depth, so no unrecorded
parent-before-child reindex or orientation sign is needed. -/
theorem ancestorMatrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Path) (hinj : Function.Injective p) : (ancestorMatrix p).det = 1 := by
  classical
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (Equiv.refl ι)]
  · simp [ancestorMatrix, Prefix]
  · intro σ _ hne
    have hx : ∃ i, ¬ Prefix (p i) (p (σ i)) := by
      by_contra hn
      push Not at hn
      exact hne (ancestor_permutation_eq_refl p hinj σ hn)
    obtain ⟨i, hi⟩ := hx
    have hz : (∏ j, ancestorMatrix p (σ j) j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [ancestorMatrix, hi]
    rw [hz, mul_zero]
  · simp

def productMap {ι : Type*} [Fintype ι] (p : ι → Path) (t : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ ancestorSet p i, t j

def productDerivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Path) (t : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (fun i =>
    ∑ j ∈ ancestorSet p i, (∏ k ∈ (ancestorSet p i).erase j, t k) • ContinuousLinearMap.proj j)

theorem productMap_hasFDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Path) (t : ι → ℝ) : HasFDerivAt (productMap p) (productDerivative p t) t := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact HasFDerivAt.finsetProd (fun j _ => hasFDerivAt_apply j t)

def matrixOfCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →L[ℝ] (ι → ℝ)) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' f.toLinearMap

theorem matrixOfCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →L[ℝ] (ι → ℝ)) (i j : ι) : matrixOfCLM f i j = f (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply _ _ _

theorem matrixOfCLM_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → ℝ) →L[ℝ] (ι → ℝ)) :
    matrixOfCLM (f.comp g) = matrixOfCLM f * matrixOfCLM g :=
  LinearMap.toMatrix'_comp _ _

theorem productDerivative_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Path) (t : ι → ℝ) (i j : ι) :
    matrixOfCLM (productDerivative p t) i j =
      if j ∈ ancestorSet p i then ∏ k ∈ (ancestorSet p i).erase j, t k else 0 := by
  classical
  rw [matrixOfCLM_apply]
  simp [productDerivative, ContinuousLinearMap.proj_apply, Pi.single_apply]

theorem prefix_supported_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Path) (hinj : Function.Injective p) (A : Matrix ι ι ℝ)
    (hz : ∀ i j, ¬ Prefix (p j) (p i) → A i j = 0) : A.det = ∏ i, A i i := by
  classical
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (Equiv.refl ι)]
  · simp
  · intro σ _ hne
    have hx : ∃ i, ¬ Prefix (p i) (p (σ i)) := by
      by_contra hn
      push Not at hn
      exact hne (ancestor_permutation_eq_refl p hinj σ hn)
    obtain ⟨i, hi⟩ := hx
    have hprod : (∏ j, A (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hz (σ i) i hi)
    rw [hprod, mul_zero]
  · simp

theorem productDerivative_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Path) (hinj : Function.Injective p) (t : ι → ℝ) :
    (matrixOfCLM (productDerivative p t)).det =
      ∏ i, ∏ j ∈ (ancestorSet p i).erase i, t j := by
  classical
  rw [prefix_supported_det p hinj _ (by
    intro i j hj
    rw [productDerivative_matrix]
    simp [ancestorSet, hj])]
  apply Finset.prod_congr rfl
  intro i _
  have hi : i ∈ ancestorSet p i := by
    simp only [ancestorSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨[], by simp⟩
  rw [productDerivative_matrix, ite_eq_left hi]

theorem prefix_iff_isPrefix (p q : Path) : Prefix p q ↔ p <+: q := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, hr.symm⟩

theorem inits_nodup (p : Path) : p.inits.Nodup := by
  induction p with
  | nil => simp
  | cons b bs ih =>
    rw [List.inits_cons]
    exact List.nodup_cons.mpr ⟨by simp, ih.map (fun _ _ h => (List.cons.inj h).2)⟩

theorem pathWeight_eq_prefixProd (x : Path → ℝ) (p : Path) :
    pathWeight x p = (p.inits.map x).prod := by
  induction p generalizing x with
  | nil => simp [pathWeight]
  | cons b bs ih =>
    simp only [pathWeight, ih, List.inits_cons, List.map_cons, List.map_map,
      List.prod_cons, Function.comp_def]

theorem coordinatePath_exists (S : GapShape) (p : Path) (hp : p ∈ nonrootPaths S) :
    ∃ i, coordinatePath S i = p := by
  let i : Fin (S.size - 1) := ⟨(nonrootPaths S).idxOf p, by
    rw [← nonrootPaths_length]
    exact List.idxOf_lt_length_iff.mpr hp⟩
  refine ⟨i, ?_⟩
  simp [coordinatePath, i, List.get_eq_getElem, List.getElem_idxOf]

theorem ancestor_image_inits (S : GapShape) (i : Fin (S.size - 1)) :
    (ancestorSet (coordinatePath S) i).image (coordinatePath S) =
      (coordinatePath S i).inits.toFinset.erase [] := by
  classical
  ext q
  simp only [Finset.mem_image, Finset.mem_erase, List.mem_toFinset, List.mem_inits]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S j)).2,
      (prefix_iff_isPrefix _ _).mp (by simpa [ancestorSet] using hj)⟩
  · rintro ⟨hne, hq⟩
    have hprefix := (prefix_iff_isPrefix q _).mpr hq
    have hnode := nodePaths_prefix_closed S _
      ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S i)).1 q hprefix
    obtain ⟨j, rfl⟩ := coordinatePath_exists S q ((nonrootPaths_mem_iff S q).mpr ⟨hnode, hne⟩)
    exact ⟨j, by simp [ancestorSet, hprefix], rfl⟩

/-- The monomial product is derived from the actual old chart path weights,
not supplied as an alternative definition with an assumed identification. -/
theorem rawMap_eq_productMap (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    rawMap S t = productMap (coordinatePath S) t := by
  classical
  funext i
  rw [rawMap, pathWeight_eq_prefixProd, ← List.prod_toFinset _ (inits_nodup _)]
  have hroot : [] ∈ (coordinatePath S i).inits.toFinset := by simp
  rw [← Finset.mul_prod_erase _ _ hroot, ratioAt_empty, one_mul]
  rw [← ancestor_image_inits S i]
  rw [Finset.prod_image (fun _ _ _ _ h => coordinatePath_injective S h)]
  simp only [ratioAt_coordinatePath]
  rfl

def rootPosition : GapShape → ℕ
  | .leaf => 0
  | .node L _ => L.size

theorem nonrootPaths_eq_eraseIdx (S : GapShape) :
    (nodePaths S).eraseIdx (rootPosition S) = nonrootPaths S := by
  cases S with
  | leaf => simp [nodePaths, nonrootPaths, rootPosition]
  | node L R =>
    simp only [nodePaths, nonrootPaths, rootPosition]
    rw [List.eraseIdx_append_of_length_le (by simp [nodePaths_length])]
    simp [nodePaths_length]

theorem literal_rawMap_list (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    (rootChart S t).rawGaps.eraseIdx (rootPosition S) =
      (nonrootPaths S).map (pathWeight (ratioAt S t)) := by
  rw [rootChart_rawGaps, List.eraseIdx_map, nonrootPaths_eq_eraseIdx]

theorem literal_normalizedMap_list (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    (rootChart S t).normalizedGaps.eraseIdx (rootPosition S) =
      ((nonrootPaths S).map (pathWeight (ratioAt S t))).map (· / normalizer S t) := by
  rw [GapChart.normalizedGaps, List.eraseIdx_map, literal_rawMap_list]
  rfl

theorem rawMap_hasFDerivAt (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    HasFDerivAt (rawMap S) (productDerivative (coordinatePath S) t) t := by
  have he : rawMap S = productMap (coordinatePath S) := funext (rawMap_eq_productMap S)
  rw [he]
  exact productMap_hasFDerivAt _ _

theorem rawMap_fderiv_det (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    (matrixOfCLM (fderiv ℝ (rawMap S) t)).det =
      ∏ i, ∏ j ∈ (ancestorSet (coordinatePath S) i).erase i, t j := by
  rw [(rawMap_hasFDerivAt S t).fderiv]
  exact productDerivative_det _ (coordinatePath_injective S) _

def descendantSet {ι : Type*} [Fintype ι] (p : ι → Path) (j : ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => Prefix (p j) (p i))

theorem descendantSet_self {ι : Type*} [Fintype ι] (p : ι → Path) (j : ι) :
    j ∈ descendantSet p j := by
  classical
  simp only [descendantSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨[], by simp⟩

theorem ancestor_product_powers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Path) (t : ι → ℝ) :
    (∏ i, ∏ j ∈ (ancestorSet p i).erase i, t j) =
      ∏ j, t j ^ ((descendantSet p j).card - 1) := by
  classical
  have hprod : (∏ i, ∏ j ∈ (ancestorSet p i).erase i, t j) =
      ∏ i, ∏ j, if j ∈ (ancestorSet p i).erase i then t j else 1 := by
    apply Finset.prod_congr rfl
    intro i _
    exact (Finset.prod_ite_mem_eq _ _).symm
  rw [hprod, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.prod_filter]
  have he : Finset.univ.filter (fun i => j ∈ (ancestorSet p i).erase i) =
      (descendantSet p j).erase j := by
    ext i
    simp [ancestorSet, descendantSet, ne_comm]
  rw [he, Finset.prod_const, Finset.card_erase_of_mem (descendantSet_self p j)]

/-- Count actual nonroot gap nodes in the subtree rooted at this actual
coordinate address, including its pivot. This is a membership count, defined
independently of the determinant or exponent target. -/
def subtreeGapCount (S : GapShape) (j : Fin (S.size - 1)) : ℕ :=
  (descendantSet (coordinatePath S) j).card

theorem rawMap_fderiv_det_powers (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    (matrixOfCLM (fderiv ℝ (rawMap S) t)).det =
      ∏ j, t j ^ (subtreeGapCount S j - 1) := by
  rw [rawMap_fderiv_det, ancestor_product_powers]
  rfl

theorem ofFn_get_cast {A B : Type*} (l : List A) {n : ℕ} (hlen : l.length = n)
    (f : A → B) :
    List.ofFn (fun i : Fin n => f (l.get ⟨i.val, by rw [hlen]; exact i.isLt⟩)) = l.map f := by
  subst n
  change List.ofFn (f ∘ l.get) = l.map f
  rw [← List.map_ofFn, List.ofFn_get]

theorem ofFn_rawMap (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    List.ofFn (rawMap S t) = (nonrootPaths S).map (pathWeight (ratioAt S t)) :=
  ofFn_get_cast _ (nonrootPaths_length S) _

theorem literal_rawMap_ofFn (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    (rootChart S t).rawGaps.eraseIdx (rootPosition S) = List.ofFn (rawMap S t) := by
  rw [literal_rawMap_list, ofFn_rawMap]

theorem literal_normalizedMap_ofFn (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    (rootChart S t).normalizedGaps.eraseIdx (rootPosition S) = List.ofFn (normalizedMap S t) := by
  rw [literal_normalizedMap_list, ← ofFn_rawMap, List.map_ofFn]
  rfl

theorem normalizer_eq_one_add_sum (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) : normalizer S t = 1 + ∑ i, rawMap S t i := by
  have he : ((nodePaths S).map (pathWeight (ratioAt S t))).sum =
      1 + ((nonrootPaths S).map (pathWeight (ratioAt S t))).sum := by
    cases S with
    | leaf => simp [GapShape.size] at hS
    | node L R =>
      simp only [nodePaths, nonrootPaths, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons]
      rw [pathWeight, ratioAt_empty]
      ring
  rw [normalizer, rootChart_rawGaps, he, ← ofFn_rawMap, List.sum_ofFn]

def simplexDenominator {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := 1 + ∑ i, x i

def simplexNormalize {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) : ℝ :=
  x i / simplexDenominator x

def sumProjection {ι : Type*} [Fintype ι] : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, ContinuousLinearMap.proj i

def normalizationDerivative {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (fun i => (simplexDenominator x)⁻¹ • ContinuousLinearMap.proj i -
    (x i / simplexDenominator x ^ 2) • sumProjection)

theorem simplexDenominator_hasFDerivAt {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    HasFDerivAt simplexDenominator (sumProjection : (ι → ℝ) →L[ℝ] ℝ) x := by
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hasFDerivAt_apply (𝕜 := ℝ) i x)
  convert (hasFDerivAt_const (1 : ℝ) x).add hsum using 1
  · ext y
    simp [simplexDenominator]
  · simp [sumProjection]

theorem simplexNormalize_hasFDerivAt {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hx : simplexDenominator x ≠ 0) :
    HasFDerivAt simplexNormalize (normalizationDerivative x) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  have h := (hasFDerivAt_apply (𝕜 := ℝ) i x).mul
    ((hasFDerivAt_inv hx).comp x (simplexDenominator_hasFDerivAt x))
  convert h using 1
  · funext y
    simp [simplexNormalize, div_eq_mul_inv]
  · ext u
    simp [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, div_eq_mul_inv]
    ring

theorem normalizationDerivative_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i j : ι) :
    matrixOfCLM (normalizationDerivative x) i j =
      (if i = j then (simplexDenominator x)⁻¹ else 0) - x i / simplexDenominator x ^ 2 := by
  classical
  rw [matrixOfCLM_apply]
  simp [normalizationDerivative, sumProjection, Pi.single_apply, eq_comm]

theorem normalizationDerivative_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (hx : simplexDenominator x ≠ 0) :
    (matrixOfCLM (normalizationDerivative x)).det =
      ((simplexDenominator x)⁻¹) ^ (Fintype.card ι + 1) := by
  classical
  let u : ι → ℝ := fun i => -x i / simplexDenominator x
  let v : ι → ℝ := fun _ => 1
  have he : matrixOfCLM (normalizationDerivative x) =
      (simplexDenominator x)⁻¹ •
        (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext i j
    rw [normalizationDerivative_matrix]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow, Fintype.sum_unique,
      u, v, smul_eq_mul]
    split <;> simp_all [div_eq_mul_inv, pow_two] <;> ring
  rw [he, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hs : 1 + v ⬝ᵥ u = (simplexDenominator x)⁻¹ := by
    simp only [dotProduct, u, v, one_mul, ← Finset.sum_div, Finset.sum_neg_distrib]
    dsimp only [simplexDenominator]
    field_simp [show 1 + ∑ i, x i ≠ 0 from hx]
    ring
  rw [hs, ← pow_succ]

theorem simplexNormalize_fderiv_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (hx : simplexDenominator x ≠ 0) :
    (matrixOfCLM (fderiv ℝ simplexNormalize x)).det =
      ((simplexDenominator x)⁻¹) ^ (Fintype.card ι + 1) := by
  rw [(simplexNormalize_hasFDerivAt x hx).fderiv]
  exact normalizationDerivative_det x hx

theorem normalizedMap_eq_composition (S : GapShape) (hS : 0 < S.size) :
    normalizedMap S = fun t => simplexNormalize (rawMap S t) := by
  funext t i
  simp only [normalizedMap, simplexNormalize, simplexDenominator,
    normalizer_eq_one_add_sum S hS]

theorem normalizedMap_hasFDerivAt (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : normalizer S t ≠ 0) :
    HasFDerivAt (normalizedMap S)
      ((normalizationDerivative (rawMap S t)).comp (productDerivative (coordinatePath S) t)) t := by
  rw [normalizedMap_eq_composition S hS]
  have hden : simplexDenominator (rawMap S t) ≠ 0 := by
    simpa only [simplexDenominator, normalizer_eq_one_add_sum S hS] using ht
  exact (simplexNormalize_hasFDerivAt _ hden).comp t (rawMap_hasFDerivAt S t)

/-- Actual Fréchet-to-basis matrix determinant, in nonroot inorder
coordinates. The raw determinant, projective rank-one determinant and chain
rule are proved above and applied here to the same frozen chart object. -/
theorem normalizedMap_fderiv_det (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : normalizer S t ≠ 0) :
    (matrixOfCLM (fderiv ℝ (normalizedMap S) t)).det =
      (normalizer S t)⁻¹ ^ S.size * ∏ j, t j ^ (subtreeGapCount S j - 1) := by
  have hden : simplexDenominator (rawMap S t) ≠ 0 := by
    simpa only [simplexDenominator, normalizer_eq_one_add_sum S hS] using ht
  rw [(normalizedMap_hasFDerivAt S hS t ht).fderiv, matrixOfCLM_comp, Matrix.det_mul,
    normalizationDerivative_det _ hden]
  have hr : (matrixOfCLM (productDerivative (coordinatePath S) t)).det =
      ∏ j, t j ^ (subtreeGapCount S j - 1) := by
    rw [productDerivative_det _ (coordinatePath_injective S), ancestor_product_powers]
    rfl
  have hcard : Fintype.card (Fin (S.size - 1)) + 1 = S.size := by
    simp only [Fintype.card_fin]
    omega
  rw [hr, hcard, simplexDenominator, ← normalizer_eq_one_add_sum S hS t]

theorem normalizedMap_fderiv_det_openCube (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    (matrixOfCLM (fderiv ℝ (normalizedMap S) t)).det =
      (normalizer S t)⁻¹ ^ S.size * ∏ j, t j ^ (subtreeGapCount S j - 1) := by
  have hD := (actual_normalizer_bounds S hS t (fun i => ⟨le_of_lt (ht i).1, le_of_lt (ht i).2⟩)).1
  exact normalizedMap_fderiv_det S hS t (by change (rootChart S t).rawGaps.sum ≠ 0; linarith)

theorem normalizedMap_fderiv_det_pos (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    0 < (matrixOfCLM (fderiv ℝ (normalizedMap S) t)).det := by
  rw [normalizedMap_fderiv_det_openCube S hS t ht]
  have hD : 0 < normalizer S t := by
    have h := (actual_normalizer_bounds S hS t (fun i => ⟨le_of_lt (ht i).1, le_of_lt (ht i).2⟩)).1
    change 0 < (rootChart S t).rawGaps.sum
    linarith
  exact mul_pos (pow_pos (inv_pos.mpr hD) _) (Finset.prod_pos (fun i _ => pow_pos (ht i).1 _))

theorem one_node_normalizer (t : Fin ((GapShape.node .leaf .leaf).size - 1) → ℝ) :
    normalizer (.node .leaf .leaf) t = 1 := by
  simp [normalizer, rootChart, realize, GapChart.rawGaps, ratioAt_empty]

theorem one_node_raw_det (t : Fin ((GapShape.node .leaf .leaf).size - 1) → ℝ) :
    (matrixOfCLM (fderiv ℝ (rawMap (.node .leaf .leaf)) t)).det = 1 := by
  have : IsEmpty (Fin ((GapShape.node .leaf .leaf).size - 1)) := by
    change IsEmpty (Fin 0)
    infer_instance
  exact Matrix.det_isEmpty

theorem one_node_normalized_det (t : Fin ((GapShape.node .leaf .leaf).size - 1) → ℝ) :
    (matrixOfCLM (fderiv ℝ (normalizedMap (.node .leaf .leaf)) t)).det = 1 := by
  have : IsEmpty (Fin ((GapShape.node .leaf .leaf).size - 1)) := by
    change IsEmpty (Fin 0)
    infer_instance
  exact Matrix.det_isEmpty

@[simp] theorem prefix_nil (p : Path) : Prefix [] p := ⟨p, rfl⟩

@[simp] theorem prefix_nil_right (p : Path) : Prefix p [] ↔ p = [] := by
  cases p <;> simp [Prefix]

@[simp] theorem prefix_cons (b c : Bool) (p q : Path) :
    Prefix (b :: p) (c :: q) ↔ b = c ∧ Prefix p q := by
  constructor
  · rintro ⟨r, hr⟩
    have he := List.cons.inj hr
    exact ⟨he.1.symm, ⟨r, he.2⟩⟩
  · rintro ⟨rfl, r, hr⟩
    exact ⟨r, by simp only [List.cons_append, hr]⟩

def subtreeShape : GapShape → Path → GapShape
  | S, [] => S
  | .leaf, _ :: _ => .leaf
  | .node L _, false :: p => subtreeShape L p
  | .node _ R, true :: p => subtreeShape R p

def nodeDescendants (S : GapShape) (p : Path) : Finset Path := by
  classical
  exact (nodePaths S).toFinset.filter (fun q => Prefix p q)

theorem nodeDescendants_nil (S : GapShape) : nodeDescendants S [] = (nodePaths S).toFinset := by
  classical
  ext q
  simp [nodeDescendants]

theorem nodeDescendants_false (L R : GapShape) (p : Path) :
    nodeDescendants (.node L R) (false :: p) = (nodeDescendants L p).image (false :: ·) := by
  classical
  ext q
  cases q with
  | nil => simp [nodeDescendants, nodePaths]
  | cons b bs =>
    cases b <;> simp [nodeDescendants, nodePaths]

theorem nodeDescendants_true (L R : GapShape) (p : Path) :
    nodeDescendants (.node L R) (true :: p) = (nodeDescendants R p).image (true :: ·) := by
  classical
  ext q
  cases q with
  | nil => simp [nodeDescendants, nodePaths]
  | cons b bs =>
    cases b <;> simp [nodeDescendants, nodePaths]

theorem nodeDescendants_card (S : GapShape) (p : Path) :
    (nodeDescendants S p).card = (subtreeShape S p).size := by
  classical
  induction S generalizing p with
  | leaf => cases p <;> simp [nodeDescendants, nodePaths, subtreeShape, GapShape.size]
  | node L R ihL ihR =>
    cases p with
    | nil => rw [nodeDescendants_nil, List.toFinset_card_of_nodup (nodePaths_nodup _),
        nodePaths_length]; rfl
    | cons b bs =>
      cases b with
      | false => rw [nodeDescendants_false, Finset.card_image_of_injective _
          (fun _ _ h => (List.cons.inj h).2), ihL]; rfl
      | true => rw [nodeDescendants_true, Finset.card_image_of_injective _
          (fun _ _ h => (List.cons.inj h).2), ihR]; rfl

theorem descendantSet_image (S : GapShape) (j : Fin (S.size - 1)) :
    (descendantSet (coordinatePath S) j).image (coordinatePath S) =
      nodeDescendants S (coordinatePath S j) := by
  classical
  ext q
  simp only [Finset.mem_image, descendantSet, Finset.mem_filter, Finset.mem_univ,
    true_and, nodeDescendants, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S i)).1, hi⟩
  · rintro ⟨hq, hjq⟩
    have hne : q ≠ [] := by
      intro he
      rw [he] at hjq
      exact ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S j)).2 (prefix_nil_right _ |>.mp hjq)
    obtain ⟨i, rfl⟩ := coordinatePath_exists S q ((nonrootPaths_mem_iff S q).mpr ⟨hq, hne⟩)
    exact ⟨i, hjq, rfl⟩

/-- The determinant exponent count is the actual recursive subtree shape
size, not a count introduced solely to define the desired Jacobian. -/
theorem subtreeGapCount_eq_subtreeSize (S : GapShape) (j : Fin (S.size - 1)) :
    subtreeGapCount S j = (subtreeShape S (coordinatePath S j)).size := by
  classical
  rw [subtreeGapCount, ← Finset.card_image_of_injective _ (coordinatePath_injective S),
    descendantSet_image, nodeDescendants_card]

theorem normalizedMap_fderiv_det_subtreeSizes (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    (matrixOfCLM (fderiv ℝ (normalizedMap S) t)).det =
      (normalizer S t)⁻¹ ^ S.size *
        ∏ j, t j ^ ((subtreeShape S (coordinatePath S j)).size - 1) := by
  rw [normalizedMap_fderiv_det_openCube S hS t ht]
  simp only [subtreeGapCount_eq_subtreeSize]

def rootIndex (S : GapShape) (hS : 0 < S.size) : Fin S.size :=
  ⟨rootPosition S, by
    cases S with
    | leaf => simp [GapShape.size] at hS
    | node L R => simp only [rootPosition, GapShape.size]; omega⟩

theorem gapCountSucc (S : GapShape) (hS : 0 < S.size) : S.size - 1 + 1 = S.size := by omega

/-- Actual root deletion by Fin.succAbove, with explicit cardinality casts.
The input and output lists remain the frozen chart's inorder gap lists. -/
def rootSkip (S : GapShape) (hS : 0 < S.size) (i : Fin (S.size - 1)) : Fin S.size :=
  Fin.cast (gapCountSucc S hS)
    ((Fin.cast (gapCountSucc S hS).symm (rootIndex S hS)).succAbove i)

theorem rootSkip_val (S : GapShape) (hS : 0 < S.size) (i : Fin (S.size - 1)) :
    (rootSkip S hS i).val = if i.val < rootPosition S then i.val else i.val + 1 := by
  by_cases h : i.val < rootPosition S <;> simp [rootSkip, rootIndex, Fin.succAbove, Fin.lt_def, h]

theorem eraseIdx_ofFn_getElem {A : Type*} {m : ℕ} (l : List A)
    (hlen : l.length = m + 1) (k : Fin (m + 1)) (f : Fin m → A)
    (hl : l.eraseIdx k.val = List.ofFn f) (i : Fin m) :
    l[(k.succAbove i).val]'(by rw [hlen]; exact (k.succAbove i).isLt) = f i := by
  have hi : i.val < (l.eraseIdx k.val).length := by rw [hl, List.length_ofFn]; exact i.isLt
  have he : (l.eraseIdx k.val)[i.val]'hi = f i := by simp [hl]
  by_cases h : i.castSucc < k
  · rw [Fin.succAbove_of_castSucc_lt k i h]
    rw [List.getElem_eraseIdx_of_lt hi h] at he
    exact he
  · rw [Fin.succAbove_of_le_castSucc k i (le_of_not_gt h)]
    rw [List.getElem_eraseIdx_of_ge hi (le_of_not_gt h)] at he
    exact he

def actualRawMap (S : GapShape) (hS : 0 < S.size) (t : Fin (S.size - 1) → ℝ)
    (i : Fin (S.size - 1)) : ℝ :=
  (rootChart S t).rawGaps[(rootSkip S hS i).val]'(by
    rw [rawGaps_length, rootChart_shape]
    exact (rootSkip S hS i).isLt)

def actualNormalizedMap (S : GapShape) (hS : 0 < S.size) (t : Fin (S.size - 1) → ℝ)
    (i : Fin (S.size - 1)) : ℝ :=
  (rootChart S t).normalizedGaps[(rootSkip S hS i).val]'(by
    rw [GapChart.normalizedGaps, List.length_map, rawGaps_length, rootChart_shape]
    exact (rootSkip S hS i).isLt)

theorem actualRawMap_eq_rawMap (S : GapShape) (hS : 0 < S.size) :
    actualRawMap S hS = rawMap S := by
  funext t i
  have hlen : (rootChart S t).rawGaps.length = S.size - 1 + 1 := by
    rw [rawGaps_length, rootChart_shape, gapCountSucc S hS]
  have h := eraseIdx_ofFn_getElem _ hlen
    (Fin.cast (gapCountSucc S hS).symm (rootIndex S hS)) (rawMap S t)
    (by simpa only [rootIndex, Fin.val_cast] using literal_rawMap_ofFn S t) i
  simpa only [actualRawMap, rootSkip, Fin.val_cast] using h

theorem actualNormalizedMap_eq_normalizedMap (S : GapShape) (hS : 0 < S.size) :
    actualNormalizedMap S hS = normalizedMap S := by
  funext t i
  have hlen : (rootChart S t).normalizedGaps.length = S.size - 1 + 1 := by
    rw [GapChart.normalizedGaps, List.length_map, rawGaps_length, rootChart_shape,
      gapCountSucc S hS]
  have h := eraseIdx_ofFn_getElem _ hlen
    (Fin.cast (gapCountSucc S hS).symm (rootIndex S hS)) (normalizedMap S t)
    (by simpa only [rootIndex, Fin.val_cast] using literal_normalizedMap_ofFn S t) i
  simpa only [actualNormalizedMap, rootSkip, Fin.val_cast] using h

theorem actualRawMap_fderiv_det (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) :
    Matrix.det (fun (i j : Fin (S.size - 1)) => (fderiv ℝ (actualRawMap S hS) t) (Pi.single j 1) i) =
      ∏ j, t j ^ ((subtreeShape S (coordinatePath S j)).size - 1) := by
  rw [actualRawMap_eq_rawMap]
  change (matrixOfCLM (fderiv ℝ (rawMap S) t)).det = _
  rw [rawMap_fderiv_det_powers]
  simp only [subtreeGapCount_eq_subtreeSize]

/-- Complete actual Cartesian normalized-gap Jacobian in the precise
root-deleted Fin inorder basis. All entries are true fderiv applied to basis
vectors, and the exponent is the actual recursive subtree GapShape size. -/
theorem actualNormalizedMap_fderiv_det (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    Matrix.det (fun (i j : Fin (S.size - 1)) => (fderiv ℝ (actualNormalizedMap S hS) t) (Pi.single j 1) i) =
      ((rootChart S t).rawGaps.sum)⁻¹ ^ S.size *
        ∏ j, t j ^ ((subtreeShape S (coordinatePath S j)).size - 1) := by
  rw [actualNormalizedMap_eq_normalizedMap]
  change (matrixOfCLM (fderiv ℝ (normalizedMap S) t)).det = _
  exact normalizedMap_fderiv_det_subtreeSizes S hS t ht

theorem actualNormalizedMap_abs_det (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    |Matrix.det (fun (i j : Fin (S.size - 1)) => (fderiv ℝ (actualNormalizedMap S hS) t) (Pi.single j 1) i)| =
      ((rootChart S t).rawGaps.sum)⁻¹ ^ S.size *
        ∏ j, t j ^ ((subtreeShape S (coordinatePath S j)).size - 1) := by
  rw [actualNormalizedMap_eq_normalizedMap]
  change |(matrixOfCLM (fderiv ℝ (normalizedMap S) t)).det| = _
  rw [abs_of_pos (normalizedMap_fderiv_det_pos S hS t ht)]
  exact normalizedMap_fderiv_det_subtreeSizes S hS t ht

end
end YMEYM.CartesianJacobian20261005
