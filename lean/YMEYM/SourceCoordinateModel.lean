import YMEYM.SourceDenominator
import YMEYM.CayleyFunctorial
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The coordinate model: polynomial numerators of the actual source tree sum and Cayley amplitude

`R = MvPolynomial τ K₀` (coordinate variables `τ`, `[CharZero K₀]`), `K = FractionRing R`,
`ρ = algebraMap R K`. Momenta are coordinate vectors `kvar f = fun i => ρ (X (f i))` for labellings
`f : ι → τ`; the metric is a constant matrix `Gk = G₀.map (algebraMap K₀ K)`.

* `pairing_mem`: every pairing `toBilin' Gk (kvar f) (kvar g)` lies in `ρ.range`;
* `natInv_mem`: `(n : K)⁻¹ ∈ ρ.range` (characteristic zero);
* `srcNumer_exists`, `ampNumer_exists`: the frozen `SourceDenominator.treeSum_numer_poly` /
  `amplitude_numer_poly` instantiated: `∃ p : R, ρ p = treeSum · cden` and `∃ p : R, ρ p = amplitude · pden`;
  `srcNumer_unique` / `ampNumer_unique`: `p` is unique (`ρ` is injective).
-/

set_option autoImplicit false

namespace YMEYM.SourceCoordinateModel

open CayleyTrees ChiralAction CayleyDenominator SourceDenominator

section Model

variable (K₀ : Type*) [Field K₀] (τ : Type*)

/-- The fraction field of the coordinate polynomial ring. -/
abbrev Frac : Type _ := FractionRing (MvPolynomial τ K₀)

/-- The inclusion of the polynomial ring into its fraction field. -/
noncomputable abbrev ρ : MvPolynomial τ K₀ →+* Frac K₀ τ :=
  algebraMap (MvPolynomial τ K₀) (Frac K₀ τ)

variable {ι : Type*}

/-- Coordinate momentum for a labelling `f : ι → τ`. -/
noncomputable def kvar (f : ι → τ) : ι → Frac K₀ τ := fun i => ρ K₀ τ (MvPolynomial.X (f i))

/-- Coordinate word for a list of labellings. -/
noncomputable def kword (lab : List (ι → τ)) : List (ι → Frac K₀ τ) := lab.map (kvar K₀ τ)

variable [Fintype ι] [DecidableEq ι]

/-- The constant metric in the fraction field. -/
noncomputable def Gk (G₀ : Matrix ι ι K₀) : Matrix ι ι (Frac K₀ τ) := G₀.map (algebraMap K₀ (Frac K₀ τ))

omit [Fintype ι] [DecidableEq ι] in
theorem Gk_apply (G₀ : Matrix ι ι K₀) (a b : ι) :
    Gk K₀ τ G₀ a b = ρ K₀ τ (MvPolynomial.C (G₀ a b)) := by
  rw [Gk, Matrix.map_apply, IsScalarTower.algebraMap_apply K₀ (MvPolynomial τ K₀) (Frac K₀ τ),
    MvPolynomial.algebraMap_eq]

theorem ρ_injective : Function.Injective (ρ K₀ τ) :=
  IsFractionRing.injective (MvPolynomial τ K₀) (Frac K₀ τ)

/-- **Every pairing of coordinate momenta is a polynomial.** -/
theorem pairing_mem (G₀ : Matrix ι ι K₀) (f g : ι → τ) :
    Matrix.toBilin' (Gk K₀ τ G₀) (kvar K₀ τ f) (kvar K₀ τ g) ∈ (ρ K₀ τ).range := by
  rw [Matrix.toBilin'_apply]
  refine (ρ K₀ τ).range.sum_mem fun a _ => (ρ K₀ τ).range.sum_mem fun b _ => ?_
  rw [Gk_apply]
  exact (ρ K₀ τ).range.mul_mem ((ρ K₀ τ).range.mul_mem (RingHom.mem_range_self _ _)
    (RingHom.mem_range_self _ _)) (RingHom.mem_range_self _ _)

/-- **Inverses of natural numbers are (constant) polynomials in characteristic zero.** -/
theorem natInv_mem [CharZero K₀] (n : ℕ) : ((n : Frac K₀ τ))⁻¹ ∈ (ρ K₀ τ).range := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : K₀) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    refine ⟨MvPolynomial.C ((n : K₀)⁻¹), ?_⟩
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_natCast (ρ K₀ τ) n, ← map_natCast (MvPolynomial.C (σ := τ)) n, ← map_mul, ← map_mul,
      inv_mul_cancel₀ hn0, map_one, map_one]

variable {K₀ τ}

omit [Fintype ι] [DecidableEq ι] in
theorem kword_mem_iff {lab : List (ι → τ)} {u : ι → Frac K₀ τ} :
    u ∈ kword K₀ τ lab ↔ ∃ f ∈ lab, kvar K₀ τ f = u := List.mem_map

theorem word_pairing_mem (G₀ : Matrix ι ι K₀) (lab : List (ι → τ)) :
    ∀ u ∈ kword K₀ τ lab, ∀ v ∈ kword K₀ τ lab,
      Matrix.toBilin' (Gk K₀ τ G₀) u v ∈ (ρ K₀ τ).range := by
  intro u hu v hv
  obtain ⟨f, -, rfl⟩ := kword_mem_iff.mp hu
  obtain ⟨g, -, rfl⟩ := kword_mem_iff.mp hv
  exact pairing_mem K₀ τ G₀ f g

theorem source_pairing_mem (G₀ : Matrix ι ι K₀) (lab : List (ι → τ)) (labP : ι → τ) :
    ∀ u ∈ kword K₀ τ lab, Matrix.toBilin' (Gk K₀ τ G₀) u (kvar K₀ τ labP) ∈ (ρ K₀ τ).range := by
  intro u hu
  obtain ⟨f, -, rfl⟩ := kword_mem_iff.mp hu
  exact pairing_mem K₀ τ G₀ f labP

variable [CharZero K₀]

/-- **The actual source tree sum of coordinate momenta times the cyclic channel product is a
polynomial.** -/
theorem srcNumer_exists (G₀ : Matrix ι ι K₀) (lab : List (ι → τ)) (labP : ι → τ) :
    ∃ p : MvPolynomial τ K₀, ρ K₀ τ p =
      treeSum (Matrix.toBilin' (Gk K₀ τ G₀)) (kvar K₀ τ labP) (kword K₀ τ lab) *
        cden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ lab) :=
  treeSum_numer_poly (Matrix.toBilin' (Gk K₀ τ G₀)) (MvPolynomial τ K₀) (kvar K₀ τ labP)
    (kword K₀ τ lab) (word_pairing_mem G₀ lab) (source_pairing_mem G₀ lab labP) (natInv_mem K₀ τ)

omit [CharZero K₀] in
/-- **The actual Cayley amplitude of coordinate momenta times the proper channel product is a
polynomial.** -/
theorem ampNumer_exists (G₀ : Matrix ι ι K₀) (ks : List (ι → τ)) :
    ∃ p : MvPolynomial τ K₀, ρ K₀ τ p =
      amplitude (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks) *
        pden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks).dropLast :=
  amplitude_numer_poly (Matrix.toBilin' (Gk K₀ τ G₀)) (MvPolynomial τ K₀) (kword K₀ τ ks)
    (word_pairing_mem G₀ ks)

omit [CharZero K₀] in
theorem srcNumer_unique (G₀ : Matrix ι ι K₀) (lab : List (ι → τ)) (labP : ι → τ)
    (p p' : MvPolynomial τ K₀)
    (hp : ρ K₀ τ p = treeSum (Matrix.toBilin' (Gk K₀ τ G₀)) (kvar K₀ τ labP) (kword K₀ τ lab) *
      cden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ lab))
    (hp' : ρ K₀ τ p' = treeSum (Matrix.toBilin' (Gk K₀ τ G₀)) (kvar K₀ τ labP) (kword K₀ τ lab) *
      cden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ lab)) : p = p' :=
  ρ_injective K₀ τ (hp.trans hp'.symm)

omit [CharZero K₀] in
theorem ampNumer_unique (G₀ : Matrix ι ι K₀) (ks : List (ι → τ)) (p p' : MvPolynomial τ K₀)
    (hp : ρ K₀ τ p = amplitude (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks) *
      pden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks).dropLast)
    (hp' : ρ K₀ τ p' = amplitude (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks) *
      pden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks).dropLast) : p = p' :=
  ρ_injective K₀ τ (hp.trans hp'.symm)

end Model

end YMEYM.SourceCoordinateModel
