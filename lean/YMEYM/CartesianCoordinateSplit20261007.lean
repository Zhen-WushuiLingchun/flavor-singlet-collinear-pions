import YMEYM.CartesianGraft20261005

/-! Literal external/radial/internal coordinate equivalences constructed
from the proved injections, disjointness, and coverage of actual paths. -/

namespace YMEYM.CartesianCoordinateSplit20261007

set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005

abbrev SplitCoordinates (S : GapShape) (p : Path) :=
  Fin ((prune S p).size - 1) ⊕ (Unit ⊕ Fin ((subtreeShape S p).size - 1))

def coordinateEmbedding (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    SplitCoordinates S p → Fin (S.size - 1)
  | .inl j => externalCoordinate S p j
  | .inr (.inl _) => radialCoordinate S p hp hne
  | .inr (.inr j) => internalCoordinate S p hp j

theorem coordinateEmbedding_injective (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ []) : Function.Injective (coordinateEmbedding S p hp hne) := by
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (externalCoordinate_injective S p hab)
    | inr b =>
      cases b with
      | inl b => exact False.elim (external_radial_disjoint S p hp hne a hab)
      | inr b => exact False.elim (external_internal_disjoint S p hp a b hab)
  | inr a =>
    cases a with
    | inl a =>
      cases b with
      | inl b => exact False.elim (external_radial_disjoint S p hp hne b hab.symm)
      | inr b =>
        cases b with
        | inl b => cases a; cases b; rfl
        | inr b => exact False.elim (internal_radial_disjoint S p hp hne b hab.symm)
    | inr a =>
      cases b with
      | inl b => exact False.elim (external_internal_disjoint S p hp b a hab.symm)
      | inr b =>
        cases b with
        | inl b => exact False.elim (internal_radial_disjoint S p hp hne a hab)
        | inr b => exact congrArg (fun j => Sum.inr (Sum.inr j)) (internalCoordinate_injective S p hp hab)

theorem coordinateEmbedding_surjective (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (hne : p ≠ []) : Function.Surjective (coordinateEmbedding S p hp hne) := by
  intro i
  rcases ratio_coordinate_partition S p hp hne i with hr | ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ⟨.inr (.inl ()), hr.symm⟩
  · exact ⟨.inl j, hj.symm⟩
  · exact ⟨.inr (.inr j), hj.symm⟩

/-- The domain and its injections are literal frozen finite ratio indices. -/
def coordinateEquiv (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    Fin (S.size - 1) ≃ SplitCoordinates S p :=
  (Equiv.ofBijective (coordinateEmbedding S p hp hne)
    ⟨coordinateEmbedding_injective S p hp hne, coordinateEmbedding_surjective S p hp hne⟩).symm

theorem coordinateEquiv_external (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (j : Fin ((prune S p).size - 1)) :
    coordinateEquiv S p hp hne (externalCoordinate S p j) = .inl j :=
  (coordinateEquiv S p hp hne).apply_symm_apply (.inl j)

theorem coordinateEquiv_radial (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    coordinateEquiv S p hp hne (radialCoordinate S p hp hne) = .inr (.inl ()) :=
  (coordinateEquiv S p hp hne).apply_symm_apply (.inr (.inl ()))

theorem coordinateEquiv_internal (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (j : Fin ((subtreeShape S p).size - 1)) :
    coordinateEquiv S p hp hne (internalCoordinate S p hp j) = .inr (.inr j) :=
  (coordinateEquiv S p hp hne).apply_symm_apply (.inr (.inr j))

abbrev SplitParameters (S : GapShape) (p : Path) :=
  (Fin ((prune S p).size - 1) → ℝ) × (ℝ × (Fin ((subtreeShape S p).size - 1) → ℝ))

/-- The coordinate inverse creates every original ratio, not only a restriction. -/
def parameterEquiv (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    (Fin (S.size - 1) → ℝ) ≃ SplitParameters S p where
  toFun t := (externalParameters S p t, (t (radialCoordinate S p hp hne), internalParameters S p t))
  invFun a i := Sum.elim a.1 (Sum.elim (fun _ => a.2.1) a.2.2) (coordinateEquiv S p hp hne i)
  left_inv := by
    intro t
    funext i
    rcases ratio_coordinate_partition S p hp hne i with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [coordinateEquiv_radial]
    · simp [coordinateEquiv_external, externalParameters_literal]
    · simp [coordinateEquiv_internal, internalParameters_literal S p hp]
  right_inv := by
    intro a
    apply Prod.ext
    · funext j
      simp [externalParameters_literal, coordinateEquiv_external]
    · apply Prod.ext
      · simp [coordinateEquiv_radial]
      · funext j
        simp [internalParameters_literal S p hp, coordinateEquiv_internal]

theorem parameterEquiv_external (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) : (parameterEquiv S p hp hne t).1 = externalParameters S p t := rfl

theorem parameterEquiv_radial (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) : (parameterEquiv S p hp hne t).2.1 = t (radialCoordinate S p hp hne) := rfl

theorem parameterEquiv_internal (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) : (parameterEquiv S p hp hne t).2.2 = internalParameters S p t := rfl

/-- The actual radial face has exactly the product of external/internal coordinates. -/
def actualFaceEquiv (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) :
    {t : Fin (S.size - 1) → ℝ // t (radialCoordinate S p hp hne) = 0} ≃
      ((Fin ((prune S p).size - 1) → ℝ) × (Fin ((subtreeShape S p).size - 1) → ℝ)) where
  toFun t := (externalParameters S p t.val, internalParameters S p t.val)
  invFun a := ⟨(parameterEquiv S p hp hne).symm (a.1, (0, a.2)),
    congrArg (fun b : SplitParameters S p => b.2.1)
      ((parameterEquiv S p hp hne).apply_symm_apply (a.1, (0, a.2)))⟩
  left_inv := by
    intro t
    apply Subtype.ext
    have h := (parameterEquiv S p hp hne).symm_apply_apply t.val
    change (parameterEquiv S p hp hne).symm
      (externalParameters S p t.val, (t.val (radialCoordinate S p hp hne), internalParameters S p t.val)) = t.val at h
    rw [t.property] at h
    exact h
  right_inv := by
    intro a
    exact congrArg (fun b : SplitParameters S p => (b.1, b.2.2))
      ((parameterEquiv S p hp hne).apply_symm_apply (a.1, (0, a.2)))

theorem closedCube_split_iff (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) :
    (∀ i, 0 ≤ t i ∧ t i ≤ 1) ↔
      (∀ j, 0 ≤ externalParameters S p t j ∧ externalParameters S p t j ≤ 1) ∧
      (0 ≤ t (radialCoordinate S p hp hne) ∧ t (radialCoordinate S p hp hne) ≤ 1) ∧
      (∀ j, 0 ≤ internalParameters S p t j ∧ internalParameters S p t j ≤ 1) := by
  constructor
  · intro ht
    exact ⟨externalParameters_bounds S p t ht, ht _, internalParameters_bounds S p hp t ht⟩
  · rintro ⟨hE, hr, hT⟩ i
    rcases ratio_coordinate_partition S p hp hne i with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hr
    · simpa only [externalParameters_literal] using hE j
    · simpa only [internalParameters_literal S p hp] using hT j

theorem openCube_split_iff (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) :
    (∀ i, 0 < t i ∧ t i < 1) ↔
      (∀ j, 0 < externalParameters S p t j ∧ externalParameters S p t j < 1) ∧
      (0 < t (radialCoordinate S p hp hne) ∧ t (radialCoordinate S p hp hne) < 1) ∧
      (∀ j, 0 < internalParameters S p t j ∧ internalParameters S p t j < 1) := by
  constructor
  · intro ht
    exact ⟨externalParameters_openCube S p t ht, ht _, internalParameters_openCube S p hp t ht⟩
  · rintro ⟨hE, hr, hT⟩ i
    rcases ratio_coordinate_partition S p hp hne i with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hr
    · simpa only [externalParameters_literal] using hE j
    · simpa only [internalParameters_literal S p hp] using hT j

/-- Positive tangential ratios on the actual face are precisely both lower cubes. -/
theorem transverseFace_split_iff (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) :
    (∀ i, i ≠ radialCoordinate S p hp hne → 0 < t i ∧ t i < 1) ↔
      (∀ j, 0 < externalParameters S p t j ∧ externalParameters S p t j < 1) ∧
      (∀ j, 0 < internalParameters S p t j ∧ internalParameters S p t j < 1) := by
  constructor
  · intro ht
    constructor
    · intro j
      simpa only [externalParameters_literal] using ht _ (external_radial_disjoint S p hp hne j)
    · intro j
      simpa only [internalParameters_literal S p hp] using ht _ (internal_radial_disjoint S p hp hne j)
  · rintro ⟨hE, hT⟩ i hi
    rcases ratio_coordinate_partition S p hp hne i with hr | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact False.elim (hi hr)
    · simpa only [externalParameters_literal] using hE j
    · simpa only [internalParameters_literal S p hp] using hT j

/-- The proved positive scale applies on every lower-chart product interior. -/
theorem collisionLambda_pos_lower_product (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (t : Fin (S.size - 1) → ℝ) (hr : t (radialCoordinate S p hp hne) = 0)
    (hE : ∀ j, 0 < externalParameters S p t j ∧ externalParameters S p t j < 1)
    (hT : ∀ j, 0 < internalParameters S p t j ∧ internalParameters S p t j < 1) :
    0 < collisionLambda S p t := by
  have ht := (transverseFace_split_iff S p hp hne t).mpr ⟨hE, hT⟩
  apply collisionLambda_pos_transverse S p hp hne t
  · intro i
    by_cases hi : i = radialCoordinate S p hp hne
    · subst i
      simp [hr]
    · exact ⟨(ht i hi).1.le, (ht i hi).2.le⟩
  · intro i hi
    exact (ht i hi).1

end
end YMEYM.CartesianCoordinateSplit20261007
