import YMEYM.CartesianCoordinateSplit20261007
import YMEYM.HamiltonPathDensity20261005

/-! Actual Cartesian Jacobian sewing, from the literal node-path monomial.
The factorization is derived by tree recursion and exact finite coordinates;
no determinant or monomial factorization is an interface hypothesis. -/

namespace YMEYM.CartesianGraftJacobian20261007

set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCoordinateSplit20261007
open YMEYM.HamiltonPathDensity20261005
open scoped BigOperators

/-- The product over literal actual inorder node paths, including the root. -/
def shapeMonomial (S : GapShape) (x : Path → ℝ) : ℝ :=
  ((nodePaths S).map (fun q => x q ^ ((subtreeShape S q).size - 1))).prod

@[simp] theorem shapeMonomial_leaf (x : Path → ℝ) : shapeMonomial .leaf x = 1 := rfl

theorem shapeMonomial_node (L R : GapShape) (x : Path → ℝ) :
    shapeMonomial (.node L R) x = x [] ^ ((.node L R : GapShape).size - 1) *
      shapeMonomial L (fun q => x (false :: q)) * shapeMonomial R (fun q => x (true :: q)) := by
  simp only [shapeMonomial, nodePaths, List.map_append, List.map_map, Function.comp_def,
    List.map_cons, List.prod_append, List.prod_cons, subtreeShape]
  ring

/-- Strict ancestors only; the target ratio is not included. -/
def strictAncestorMonomial (x : Path → ℝ) : Path → ℝ
  | [] => 1
  | b :: p => x [] * strictAncestorMonomial (fun q => x (b :: q)) p

theorem strictAncestorMonomial_parent (x : Path → ℝ) (p : Path) (hne : p ≠ []) :
    strictAncestorMonomial x p = pathWeight x p.dropLast := by
  induction p generalizing x with
  | nil => exact False.elim (hne rfl)
  | cons b p ih =>
    cases p with
    | nil => simp [strictAncestorMonomial, pathWeight]
    | cons c p =>
      simpa [strictAncestorMonomial, pathWeight] using
        congrArg (x [] * ·) (ih (fun q => x (b :: q)) (by simp))

theorem resetRatios_cons (x : Path → ℝ) (b : Bool) (p : Path) :
    resetRatios x (b :: p) = resetRatios (fun q => x (b :: q)) p := by
  funext q
  cases q <;> rfl

/-- Tree recursion derives the root/pivot, ancestor, external and internal factors. -/
theorem shapeMonomial_prune_factor (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (x : Path → ℝ) :
    shapeMonomial S x = x p ^ ((subtreeShape S p).size - 1) *
      strictAncestorMonomial x p ^ (subtreeShape S p).size *
      shapeMonomial (prune S p) x *
      shapeMonomial (subtreeShape S p) (resetRatios x p) := by
  induction S generalizing p x with
  | leaf => simp [nodePaths] at hp
  | node L R ihL ihR =>
    cases p with
    | nil =>
      simp only [prune, subtreeShape, strictAncestorMonomial, one_pow, shapeMonomial_leaf,
        mul_one, shapeMonomial_node]
      simp [resetRatios, mul_assoc]
    | cons b p =>
      cases b
      · have hpL : p ∈ nodePaths L := by simpa [nodePaths] using hp
        have hs := prune_size L p
        have hexp : (.node L R : GapShape).size - 1 =
            (.node (prune L p) R : GapShape).size - 1 + (subtreeShape L p).size := by
          simp only [GapShape.size] at *
          omega
        simp only [shapeMonomial_node, prune, subtreeShape, strictAncestorMonomial,
          resetRatios_cons, hexp, pow_add, mul_pow]
        rw [ihL p hpL]
        ring
      · have hpR : p ∈ nodePaths R := by simpa [nodePaths] using hp
        have hs := prune_size R p
        have hexp : (.node L R : GapShape).size - 1 =
            (.node L (prune R p) : GapShape).size - 1 + (subtreeShape R p).size := by
          simp only [GapShape.size] at *
          omega
        simp only [shapeMonomial_node, prune, subtreeShape, strictAncestorMonomial,
          resetRatios_cons, hexp, pow_add, mul_pow]
        rw [ihR p hpR]
        ring

/-- Exact splitting of any finite coordinate product by the proved actual equivalence. -/
theorem actual_coordinate_product_split {A : Type*} [CommMonoid A]
    (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (f : Fin (S.size - 1) → A) :
    (∏ i, f i) = (∏ j, f (externalCoordinate S p j)) * f (radialCoordinate S p hp hne) *
      ∏ j, f (internalCoordinate S p hp j) := by
  calc
    (∏ i, f i) = ∏ a : SplitCoordinates S p, f ((coordinateEquiv S p hp hne).symm a) :=
      (Equiv.prod_comp (coordinateEquiv S p hp hne).symm f).symm
    _ = _ := by
      have hmap (a : SplitCoordinates S p) :
          (coordinateEquiv S p hp hne).symm a = coordinateEmbedding S p hp hne a := rfl
      simp only [hmap, Fintype.prod_sum_type]
      simp [coordinateEmbedding, mul_assoc]

/-- The root ratio is 1 in the actual chart, so its root factor disappears. -/
theorem shapeMonomial_nonroot (S : GapShape) (x : Path → ℝ) (hx : x [] = 1) :
    shapeMonomial S x = ((nonrootPaths S).map (fun q => x q ^ ((subtreeShape S q).size - 1))).prod := by
  cases S with
  | leaf => rfl
  | node L R =>
    simp [shapeMonomial, nodePaths, nonrootPaths, List.map_append, List.map_cons,
      List.prod_append, List.prod_cons, hx]

def ratioProduct (S : GapShape) (t : Fin (S.size - 1) → ℝ) : ℝ :=
  ∏ j, t j ^ ((subtreeShape S (coordinatePath S j)).size - 1)

theorem shapeMonomial_eq_ratioProduct (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    shapeMonomial S (ratioAt S t) = ratioProduct S t := by
  rw [shapeMonomial_nonroot S _ (ratioAt_empty S t)]
  have hf := ofFn_get_cast (nonrootPaths S) (nonrootPaths_length S)
    (fun q => ratioAt S t q ^ ((subtreeShape S q).size - 1))
  change List.ofFn (fun j => ratioAt S t (coordinatePath S j) ^
    ((subtreeShape S (coordinatePath S j)).size - 1)) = _ at hf
  have hprod := congrArg List.prod hf
  simpa only [List.prod_ofFn, ratioAt_coordinatePath, ratioProduct] using hprod.symm

theorem shapeMonomial_congr (S : GapShape) (x y : Path → ℝ)
    (h : ∀ q ∈ nodePaths S, x q = y q) : shapeMonomial S x = shapeMonomial S y := by
  unfold shapeMonomial
  congr 1
  exact List.map_congr_left (fun q hq => congrArg (· ^ ((subtreeShape S q).size - 1)) (h q hq))

theorem shapeMonomial_external (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ) :
    shapeMonomial (prune S p) (ratioAt S t) = ratioProduct (prune S p) (externalParameters S p t) := by
  rw [← shapeMonomial_eq_ratioProduct]
  apply shapeMonomial_congr
  intro q hq
  change ratioAt S t q = ratioAt (prune S p) (sampleParameters (prune S p) (ratioAt S t)) q
  exact (ratioAt_sampleParameters _ _ (ratioAt_empty S t) q hq).symm

theorem shapeMonomial_internal (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ) :
    shapeMonomial (subtreeShape S p) (resetRatios (ratioAt S t) p) =
      ratioProduct (subtreeShape S p) (internalParameters S p t) := by
  rw [← shapeMonomial_eq_ratioProduct]
  apply shapeMonomial_congr
  intro q hq
  rw [internalParameters_sample]
  exact (ratioAt_sampleParameters _ _ (by simp [resetRatios]) q hq).symm

/-- No factorization is assumed: this is the literal finite determinant monomial. -/
theorem actual_ratioProduct_factor (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) :
    ratioProduct S t = t (radialCoordinate S p hp hne) ^ ((subtreeShape S p).size - 1) *
      parentMonomial S p t ^ (subtreeShape S p).size *
      ratioProduct (prune S p) (externalParameters S p t) *
      ratioProduct (subtreeShape S p) (internalParameters S p t) := by
  have hf := shapeMonomial_prune_factor S p hp (ratioAt S t)
  rw [shapeMonomial_eq_ratioProduct, shapeMonomial_external, shapeMonomial_internal,
    strictAncestorMonomial_parent _ p hne] at hf
  have hratio : ratioAt S t p = t (radialCoordinate S p hp hne) :=
    ratioAt_pathCoordinate S p ((nonrootPaths_mem_iff S p).mpr ⟨hp, hne⟩) t
  rw [hratio] at hf
  exact hf

/-- Literal old Jacobian monomial, matched below to the actual derivative determinant. -/
def normalizedJacobianMonomial (S : GapShape) (t : Fin (S.size - 1) → ℝ) : ℝ :=
  (normalizer S t)⁻¹ ^ S.size * ratioProduct S t

theorem actualJacobian_eq_monomial (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    actualJacobian S hS t = normalizedJacobianMonomial S t :=
  actualOrderedInteriorMap_abs_det S hS t ht

/-- The radial factor is stripped algebraically, without dividing by a zero ratio. -/
def reducedJacobianMonomial (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ) : ℝ :=
  (normalizer S t)⁻¹ ^ S.size * parentMonomial S p t ^ (subtreeShape S p).size *
    ratioProduct (prune S p) (externalParameters S p t) *
    ratioProduct (subtreeShape S p) (internalParameters S p t)

theorem normalizedJacobianMonomial_split (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) :
    normalizedJacobianMonomial S t =
      t (radialCoordinate S p hp hne) ^ ((subtreeShape S p).size - 1) * reducedJacobianMonomial S p t := by
  unfold normalizedJacobianMonomial reducedJacobianMonomial
  rw [actual_ratioProduct_factor S p hp hne t]
  ring

/-- Cancellation of the two lower projective normalizers; the parent is never canceled. -/
theorem normalization_prefactor_cancel (P D E I : ℝ) (e h : ℕ) (hE : E ≠ 0) (hI : I ≠ 0) :
    (P * I / D) ^ h * (E / D) ^ e * (E⁻¹) ^ e * (I⁻¹) ^ h =
      (D⁻¹) ^ e * (D⁻¹) ^ h * P ^ h := by
  have he : E ^ e * (E⁻¹) ^ e = 1 := by rw [← mul_pow, mul_inv_cancel₀ hE, one_pow]
  have hi : I ^ h * (I⁻¹) ^ h = 1 := by rw [← mul_pow, mul_inv_cancel₀ hI, one_pow]
  simp only [div_eq_mul_inv, mul_pow]
  calc
    _ = (D⁻¹) ^ e * (D⁻¹) ^ h * P ^ h * (E ^ e * (E⁻¹) ^ e) * (I ^ h * (I⁻¹) ^ h) := by ring
    _ = _ := by rw [he, hi]; ring

/-- Complete collar factor, with the exact external projective rescaling retained. -/
theorem reducedJacobianMonomial_collar (S : GapShape) (p : Path) (t : Fin (S.size - 1) → ℝ)
    (hE : normalizer (prune S p) (externalParameters S p t) ≠ 0)
    (hT : normalizer (subtreeShape S p) (internalParameters S p t) ≠ 0) :
    reducedJacobianMonomial S p t = collisionLambda S p t ^ (subtreeShape S p).size *
      (normalizer (prune S p) (externalParameters S p t) / normalizer S t) ^ (prune S p).size *
      normalizedJacobianMonomial (prune S p) (externalParameters S p t) *
      normalizedJacobianMonomial (subtreeShape S p) (internalParameters S p t) := by
  have hscalar := normalization_prefactor_cancel (parentMonomial S p t) (normalizer S t)
    (normalizer (prune S p) (externalParameters S p t))
    (normalizer (subtreeShape S p) (internalParameters S p t))
    (prune S p).size (subtreeShape S p).size hE hT
  unfold reducedJacobianMonomial normalizedJacobianMonomial collisionLambda
  rw [← prune_size S p, pow_add]
  linear_combination - hscalar * ratioProduct (prune S p) (externalParameters S p t) *
    ratioProduct (subtreeShape S p) (internalParameters S p t)

theorem actualJacobian_collar (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    actualJacobian S (shape_pos_of_nodePath S p hp) t =
      t (radialCoordinate S p hp hne) ^ ((subtreeShape S p).size - 1) *
      collisionLambda S p t ^ (subtreeShape S p).size *
      (normalizer (prune S p) (externalParameters S p t) / normalizer S t) ^ (prune S p).size *
      actualJacobian (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
        (externalParameters S p t) *
      actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) (internalParameters S p t) := by
  have hE := prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne
  have hT := subtree_pos_of_nodePath S p hp
  have htE := externalParameters_openCube S p t ht
  have htT := internalParameters_openCube S p hp t ht
  have hDE := normalizer_ne_zero_openCube (prune S p) hE _ htE
  have hDT := normalizer_ne_zero_openCube (subtreeShape S p) hT _ htT
  rw [actualJacobian_eq_monomial S _ t ht, normalizedJacobianMonomial_split S p hp hne t,
    reducedJacobianMonomial_collar S p t hDE hDT,
    ← actualJacobian_eq_monomial (prune S p) hE _ htE,
    ← actualJacobian_eq_monomial (subtreeShape S p) hT _ htT]
  ring

/-- The stripped Jacobian has a literal face value, avoiding radial zero division. -/
theorem reducedJacobianMonomial_face (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) (hr : t (radialCoordinate S p hp hne) = 0)
    (htE : ∀ j, 0 < externalParameters S p t j ∧ externalParameters S p t j < 1)
    (htT : ∀ j, 0 < internalParameters S p t j ∧ internalParameters S p t j < 1) :
    reducedJacobianMonomial S p t = collisionLambda S p t ^ (subtreeShape S p).size *
      actualJacobian (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
        (externalParameters S p t) *
      actualJacobian (subtreeShape S p) (subtree_pos_of_nodePath S p hp) (internalParameters S p t) := by
  have hE := prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne
  have hT := subtree_pos_of_nodePath S p hp
  have hDE := normalizer_ne_zero_openCube (prune S p) hE _ htE
  have hDT := normalizer_ne_zero_openCube (subtreeShape S p) hT _ htT
  rw [reducedJacobianMonomial_collar S p t hDE hDT,
    ← actualJacobian_eq_monomial (prune S p) hE _ htE,
    ← actualJacobian_eq_monomial (subtreeShape S p) hT _ htT,
    normalizer_prune_face S p hp hne t hr, div_self hDE, one_pow, mul_one]

/-- On the open cube the algebraically stripped function equals the actual quotient. -/
theorem actualJacobian_radial_quotient (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    actualJacobian S (shape_pos_of_nodePath S p hp) t /
      t (radialCoordinate S p hp hne) ^ ((subtreeShape S p).size - 1) = reducedJacobianMonomial S p t := by
  have hr : t (radialCoordinate S p hp hne) ^ ((subtreeShape S p).size - 1) ≠ 0 :=
    pow_ne_zero _ (ht _).1.ne'
  rw [actualJacobian_eq_monomial S _ t ht, normalizedJacobianMonomial_split S p hp hne t]
  exact mul_div_cancel_left₀ _ hr

end
end YMEYM.CartesianGraftJacobian20261007
