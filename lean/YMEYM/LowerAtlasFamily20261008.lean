import YMEYM.LowerHamiltonPaths20261008
import YMEYM.CartesianGraftFamily20261007
import YMEYM.ActualPeriodTransport20261007

/-! Exact shape, chart-facet and lower atlas indices for a fixed actual
contiguous geometric cluster. Positive e,h include zero-dimensional lower cubes. -/
namespace YMEYM.LowerAtlasFamily20261008
set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianPartition20261005
open YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCoordinateSplit20261007
open YMEYM.CartesianGraftFamily20261007 YMEYM.ActualDirectedPTCollar20261008
open scoped BigOperators

/-- Equality of actual tree predicates, not an enumeration by a surrogate Fin. -/
def shapeAtlasEquiv {g : ℕ} (hg : 0 < g) : ShapeFamily g ≃ AtlasShape (g - 1) where
  toFun S := ⟨S.val, (mem_shapeFamily_iff (g - 1) S.val).mpr (by rw [S.property]; omega)⟩
  invFun S := ⟨S.val, by have hs := atlasShape_size S; omega⟩
  left_inv S := Subtype.ext rfl
  right_inv S := Subtype.ext rfl

theorem shapeAtlasEquiv_val {g : ℕ} (hg : 0 < g) (S : ShapeFamily g) :
    (shapeAtlasEquiv hg S).val = S.val := rfl

theorem shapeAtlasEquiv_symm_val {g : ℕ} (hg : 0 < g) (S : AtlasShape (g - 1)) :
    ((shapeAtlasEquiv hg).symm S).val = S.val := rfl

/-- A fixed cluster's actual pruned/subtree pair, now in the integral atlas indices. -/
def actualFacetAtlasEquiv {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    ActualFacetFamily e h k ≃ AtlasShape (e - 1) × AtlasShape (h - 1) :=
  (actualFacetEquiv he hh k).trans (Equiv.prodCongr (shapeAtlasEquiv he) (shapeAtlasEquiv hh))

theorem actualFacetAtlasEquiv_external_val {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (d : ActualFacetFamily e h k) :
    ((actualFacetAtlasEquiv he hh k d).1).val = prune d.val.1 d.val.2 := rfl

theorem actualFacetAtlasEquiv_internal_val {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (d : ActualFacetFamily e h k) :
    ((actualFacetAtlasEquiv he hh k d).2).val = subtreeShape d.val.1 d.val.2 := rfl

/-- The original parent integral atlas plus its literal radial chart coordinate. -/
abbrev AtlasFacetFamily (e h : ℕ) (k : Fin (e + 1)) :=
  {d : (S : AtlasShape (e + h - 1)) × Fin (S.val.size - 1) //
    (subtreeShape d.1.val (coordinatePath d.1.val d.2)).size = h ∧
      subtreeStart d.1.val (coordinatePath d.1.val d.2) = k.val}

def chartFacetToActual {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : AtlasFacetFamily e h k) : ActualFacetFamily e h k := by
  let S := d.val.1.val
  let p := coordinatePath S d.val.2
  have hp := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S d.val.2)).1
  have hne := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S d.val.2)).2
  refine ⟨(S, p), ?_, hp, hne, d.property.1, d.property.2⟩
  have hs := atlasShape_size d.val.1
  change S.size = e + h
  change S.size = e + h - 1 + 1 at hs
  omega

def actualFacetToChart {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) : AtlasFacetFamily e h k := by
  let S : AtlasShape (e + h - 1) := shapeAtlasEquiv (by omega : 0 < e + h) ⟨d.val.1, d.property.1⟩
  let v : Fin (S.val.size - 1) := radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1
  refine ⟨⟨S, v⟩, ?_⟩
  change (subtreeShape d.val.1 (coordinatePath d.val.1
    (radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1))).size = h ∧
    subtreeStart d.val.1 (coordinatePath d.val.1
      (radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1)) = k.val
  rw [radialCoordinate_path]
  exact ⟨d.property.2.2.2.1, d.property.2.2.2.2⟩

theorem chartFacetToActual_inverse {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (d : AtlasFacetFamily e h k) :
    actualFacetToChart he hh k (chartFacetToActual he hh k d) = d := by
  apply Subtype.ext
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (radialCoordinate_chart_coordinate d.val.2)

theorem actualFacetToChart_inverse {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (d : ActualFacetFamily e h k) :
    chartFacetToActual he hh k (actualFacetToChart he hh k d) = d := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact radialCoordinate_path d.val.1 d.val.2 d.property.2.1 d.property.2.2.1

def chartFacetEquiv {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    AtlasFacetFamily e h k ≃ ActualFacetFamily e h k where
  toFun := chartFacetToActual he hh k
  invFun := actualFacetToChart he hh k
  left_inv := chartFacetToActual_inverse he hh k
  right_inv := actualFacetToChart_inverse he hh k

def chartFacetAtlasEquiv {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    AtlasFacetFamily e h k ≃ AtlasShape (e - 1) × AtlasShape (h - 1) :=
  (chartFacetEquiv he hh k).trans (actualFacetAtlasEquiv he hh k)

instance atlasFacetFamilyFintype (e h : ℕ) (k : Fin (e + 1)) : Fintype (AtlasFacetFamily e h k) :=
  inferInstance

theorem actualFacetAtlas_card {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    Fintype.card (ActualFacetFamily e h k) =
      Fintype.card (AtlasShape (e - 1)) * Fintype.card (AtlasShape (h - 1)) := by
  rw [Fintype.card_congr (actualFacetAtlasEquiv he hh k), Fintype.card_prod]

theorem chartFacetAtlas_card {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    Fintype.card (AtlasFacetFamily e h k) =
      Fintype.card (AtlasShape (e - 1)) * Fintype.card (AtlasShape (h - 1)) := by
  rw [Fintype.card_congr (chartFacetAtlasEquiv he hh k), Fintype.card_prod]

/-- An exact finite face-index reordering; no integral exchange is asserted. -/
theorem sum_actualFacetAtlas {A : Type*} [AddCommMonoid A] {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) (f : ActualFacetFamily e h k → A) :
    (∑ d, f d) = ∑ E : AtlasShape (e - 1), ∑ T : AtlasShape (h - 1),
      f ((actualFacetAtlasEquiv he hh k).symm (E, T)) := by
  calc
    (∑ d, f d) = ∑ a : AtlasShape (e - 1) × AtlasShape (h - 1),
        f ((actualFacetAtlasEquiv he hh k).symm a) :=
      (Equiv.sum_comp (actualFacetAtlasEquiv he hh k).symm f).symm
    _ = _ := Fintype.sum_prod_type _

theorem sum_chartFacetAtlas {A : Type*} [AddCommMonoid A] {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) (f : AtlasFacetFamily e h k → A) :
    (∑ d, f d) = ∑ E : AtlasShape (e - 1), ∑ T : AtlasShape (h - 1),
      f ((chartFacetAtlasEquiv he hh k).symm (E, T)) := by
  calc
    (∑ d, f d) = ∑ a : AtlasShape (e - 1) × AtlasShape (h - 1),
        f ((chartFacetAtlasEquiv he hh k).symm a) :=
      (Equiv.sum_comp (chartFacetAtlasEquiv he hh k).symm f).symm
    _ = _ := Fintype.sum_prod_type _

theorem sum_actualFacetAtlas_product {A : Type*} [CommSemiring A] {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (fE : AtlasShape (e - 1) → A) (fT : AtlasShape (h - 1) → A) :
    (∑ d : ActualFacetFamily e h k,
      fE (actualFacetAtlasEquiv he hh k d).1 * fT (actualFacetAtlasEquiv he hh k d).2) =
      (∑ E, fE E) * (∑ T, fT T) := by
  rw [sum_actualFacetAtlas he hh k]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro E _
  exact (Finset.mul_sum _ _ _).symm

theorem sum_chartFacetAtlas_product {A : Type*} [CommSemiring A] {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (fE : AtlasShape (e - 1) → A) (fT : AtlasShape (h - 1) → A) :
    (∑ d : AtlasFacetFamily e h k,
      fE (chartFacetAtlasEquiv he hh k d).1 * fT (chartFacetAtlasEquiv he hh k d).2) =
      (∑ E, fE E) * (∑ T, fT T) := by
  rw [sum_chartFacetAtlas he hh k]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro E _
  exact (Finset.mul_sum _ _ _).symm

theorem actual_lower_dimension_balance {e h : ℕ} (he : 0 < e) (hh : 0 < h) :
    (e - 1) + (h - 1) + 1 = e + h - 1 := by omega

theorem actual_lower_point_count_balance {e h : ℕ} (he : 0 < e) (hh : 0 < h) :
    (e - 1 + 2) + (h - 1 + 2) = (e + h - 1 + 2) + 1 := by omega

end
end YMEYM.LowerAtlasFamily20261008