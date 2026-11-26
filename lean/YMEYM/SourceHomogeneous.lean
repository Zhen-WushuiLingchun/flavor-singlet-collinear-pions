import YMEYM.SourceCoordinateModel
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneity of the polynomial numerators of the actual source tree sum and Cayley amplitude

In the coordinate model of `SourceCoordinateModel` (`R = MvPolynomial τ K₀`, `K = Frac R`, `ρ`),
any `p : R` with `ρ p = treeSum · cden` is homogeneous of degree `8 + 2·|civs |lab||`
(`srcNumer_isHomogeneous`), and any `p` with `ρ p = amplitude · pden` is homogeneous of degree
`2 + 2·|pivs |ks.dropLast||` (`ampNumer_isHomogeneous`).

Route: a scaling variable `t` adjoined polynomially, `S = Polynomial R`, `L = Frac S`. The two
`K₀`-algebra maps `scl = aeval (fun s => C (X s) * X_t)` and `cst = Polynomial.C` from `R` to `S`
lift to field homomorphisms `φscl, φcst : K → L` (`IsFractionRing.lift`); on coordinate momenta
`φscl = t · φcst`, on the constant metric they agree. The frozen functoriality
(`CayleyFunctorial.treeSum_map`, `amplitude_map`) and scaling (`ChiralAction.treeSum_scale`,
`CayleyTrees.numer_scale`) give `ρ' (scl p) = ρ' (X_t ^ D * C p)`, hence `scl p = X_t ^ D * C p`, and the
coefficient formula `coeff_scl : (scl q).coeff d = homogeneousComponent d q` closes.
-/

set_option autoImplicit false

namespace YMEYM.SourceHomogeneous

open CayleyTrees ChiralAction CayleyDenominator SourceDenominator CayleyFunctorial
  SourceCoordinateModel

/-! ### A. The scaling substitution on the polynomial ring -/

section Scaling

variable (K₀ : Type*) [Field K₀] (τ : Type*)

/-- `S = R[t]`. -/
abbrev PolyT : Type _ := Polynomial (MvPolynomial τ K₀)

/-- The scaling substitution `X s ↦ X s · t`. -/
noncomputable def scl : MvPolynomial τ K₀ →ₐ[K₀] PolyT K₀ τ :=
  MvPolynomial.aeval (fun s : τ => Polynomial.C (MvPolynomial.X s) * Polynomial.X)

theorem scl_X (s : τ) : scl K₀ τ (MvPolynomial.X s) = Polynomial.C (MvPolynomial.X s) * Polynomial.X :=
  MvPolynomial.aeval_X _ _

theorem scl_C (c : K₀) : scl K₀ τ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  rw [scl, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem scl_monomial (m : τ →₀ ℕ) (c : K₀) :
    scl K₀ τ (MvPolynomial.monomial m c) =
      Polynomial.C (MvPolynomial.monomial m c) * Polynomial.X ^ m.degree := by
  rw [scl, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod,
    Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_pow,
    ← map_prod]
  rw [map_mul, mul_assoc]
  rfl

/-- **The coefficient of `t^d` in the scaled polynomial is the degree-`d` homogeneous component.** -/
theorem coeff_scl (q : MvPolynomial τ K₀) (d : ℕ) :
    (scl K₀ τ q).coeff d = MvPolynomial.homogeneousComponent d q := by
  induction q using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [scl_monomial, Polynomial.coeff_C_mul_X_pow,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, map_add, hp, hq]

theorem scl_injective : Function.Injective (scl K₀ τ) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  rw [← MvPolynomial.sum_homogeneousComponent q]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [← coeff_scl, hq, Polynomial.coeff_zero]

/-- **Homogeneity from the scaling identity.** -/
theorem isHomogeneous_of_scl (q : MvPolynomial τ K₀) (D : ℕ)
    (h : scl K₀ τ q = Polynomial.X ^ D * Polynomial.C q) : q.IsHomogeneous D := by
  have : MvPolynomial.homogeneousComponent D q = q := by
    rw [← coeff_scl, h, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      Polynomial.coeff_C_zero]
  rw [← this]
  exact MvPolynomial.homogeneousComponent_isHomogeneous D q

end Scaling

/-! ### B. Scaling and functoriality of the channel products -/

section Products

variable {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') {ι : Type*} [Fintype ι] [DecidableEq ι]
  (G : Matrix ι ι K)

theorem cseg_map {α β : Type*} (g : α → β) (w : List α) (q : ℕ × ℕ) :
    cseg (w.map g) q = (cseg w q).map g := by
  simp only [cseg, List.map_rotate, List.map_take]

theorem seg_map {α β : Type*} (g : α → β) (w : List α) (q : ℕ × ℕ) :
    seg (w.map g) q = (seg w q).map g := by
  simp only [seg, List.map_drop, List.map_take]

theorem cden_map (w : List (ι → K)) :
    cden (Matrix.toBilin' (G.map φ)) (w.map (mapVec φ)) = φ (cden (Matrix.toBilin' G) w) := by
  unfold cden
  rw [List.length_map, map_prod]
  exact Finset.prod_congr rfl fun q _ => by rw [cseg_map, prop_map]

theorem pden_map (w : List (ι → K)) :
    pden (Matrix.toBilin' (G.map φ)) (w.map (mapVec φ)) = φ (pden (Matrix.toBilin' G) w) := by
  rw [pden_eq, pden_eq, List.length_map, map_prod]
  exact Finset.prod_congr rfl fun q _ => by rw [seg_map, prop_map]

variable {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

theorem cden_scale (a : K) (w : List V) :
    cden B (scale a w) = a ^ (2 * (civs w.length).card) * cden B w := by
  unfold cden
  rw [length_scale, pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ => by rw [scale, cseg_map, ← scale, prop_scale]

theorem pden_scale (a : K) (w : List V) :
    pden B (scale a w) = a ^ (2 * (pivs w.length).card) * pden B w := by
  rw [pden_eq, pden_eq, length_scale, pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ => by rw [scale, seg_map, ← scale, prop_scale]

theorem scale_dropLast (a : K) (w : List V) : (scale a w).dropLast = scale a w.dropLast :=
  List.map_dropLast.symm

theorem amplitude_scale {a : K} (ha : a ≠ 0) (w : List V) :
    amplitude B (scale a w) = a ^ 2 * amplitude B w := by
  unfold amplitude
  rw [scale, ← List.map_dropLast, ← scale, numer_scale B ha]

end Products

/-! ### C. The two field homomorphisms `K → L` -/

section Lift

variable (K₀ : Type*) [Field K₀] (τ : Type*)

/-- `L = Frac (R[t])`. -/
abbrev FracT : Type _ := FractionRing (PolyT K₀ τ)

/-- The inclusion `S → L`. -/
noncomputable abbrev ρ' : PolyT K₀ τ →+* FracT K₀ τ := algebraMap (PolyT K₀ τ) (FracT K₀ τ)

theorem ρ'_injective : Function.Injective (ρ' K₀ τ) :=
  IsFractionRing.injective (PolyT K₀ τ) (FracT K₀ τ)

theorem scl_comp_injective : Function.Injective ((ρ' K₀ τ).comp (scl K₀ τ).toRingHom) :=
  (ρ'_injective K₀ τ).comp (scl_injective K₀ τ)

theorem cst_comp_injective :
    Function.Injective ((ρ' K₀ τ).comp (Polynomial.C : MvPolynomial τ K₀ →+* PolyT K₀ τ)) :=
  (ρ'_injective K₀ τ).comp Polynomial.C_injective

/-- The scaling field homomorphism `K → L`. -/
noncomputable def φscl : Frac K₀ τ →+* FracT K₀ τ := IsFractionRing.lift (scl_comp_injective K₀ τ)

/-- The constant field homomorphism `K → L`. -/
noncomputable def φcst : Frac K₀ τ →+* FracT K₀ τ := IsFractionRing.lift (cst_comp_injective K₀ τ)

theorem φscl_ρ (q : MvPolynomial τ K₀) : φscl K₀ τ (ρ K₀ τ q) = ρ' K₀ τ (scl K₀ τ q) := by
  rw [φscl, IsFractionRing.lift_algebraMap]
  rfl

theorem φcst_ρ (q : MvPolynomial τ K₀) : φcst K₀ τ (ρ K₀ τ q) = ρ' K₀ τ (Polynomial.C q) := by
  rw [φcst, IsFractionRing.lift_algebraMap]
  rfl

/-- The scaling parameter `t ∈ L`. -/
noncomputable def tL : FracT K₀ τ := ρ' K₀ τ Polynomial.X

theorem tL_ne_zero : tL K₀ τ ≠ 0 :=
  (map_ne_zero_iff _ (ρ'_injective K₀ τ)).mpr Polynomial.X_ne_zero

variable {ι : Type*}

theorem mapVec_φscl_kvar (f : ι → τ) :
    mapVec (φscl K₀ τ) (kvar K₀ τ f) = tL K₀ τ • mapVec (φcst K₀ τ) (kvar K₀ τ f) := by
  funext i
  simp only [mapVec, kvar, Pi.smul_apply, smul_eq_mul, φscl_ρ, φcst_ρ, scl_X, map_mul, tL]
  ring

theorem map_φscl_kword (lab : List (ι → τ)) :
    (kword K₀ τ lab).map (mapVec (φscl K₀ τ)) =
      scale (tL K₀ τ) ((kword K₀ τ lab).map (mapVec (φcst K₀ τ))) := by
  simp only [kword, scale, List.map_map]
  refine List.map_congr_left fun f _ => ?_
  simp only [Function.comp_apply, mapVec_φscl_kvar]

theorem Gk_map_φscl (G₀ : Matrix ι ι K₀) :
    (Gk K₀ τ G₀).map (φscl K₀ τ) = (Gk K₀ τ G₀).map (φcst K₀ τ) := by
  ext a b
  rw [Matrix.map_apply, Matrix.map_apply, Gk_apply, φscl_ρ, φcst_ρ, scl_C]

end Lift

/-! ### D. Homogeneity -/

section Main

variable {K₀ : Type*} [Field K₀] {τ : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The polynomial numerator of the actual source tree sum is homogeneous of degree
`8 + 2·|civs |lab||`.** -/
theorem srcNumer_isHomogeneous [CharZero K₀] (G₀ : Matrix ι ι K₀) (lab : List (ι → τ)) (labP : ι → τ)
    (p : MvPolynomial τ K₀)
    (hp : ρ K₀ τ p = treeSum (Matrix.toBilin' (Gk K₀ τ G₀)) (kvar K₀ τ labP) (kword K₀ τ lab) *
      cden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ lab)) :
    p.IsHomogeneous (8 + 2 * (civs lab.length).card) := by
  set w' : List (ι → FracT K₀ τ) := (kword K₀ τ lab).map (mapVec (φcst K₀ τ)) with hw'
  have hlen : w'.length = lab.length := by simp [hw', kword]
  have key : φscl K₀ τ (ρ K₀ τ p) =
      tL K₀ τ ^ (8 + 2 * (civs lab.length).card) * φcst K₀ τ (ρ K₀ τ p) := by
    calc φscl K₀ τ (ρ K₀ τ p)
        = φscl K₀ τ (treeSum (Matrix.toBilin' (Gk K₀ τ G₀)) (kvar K₀ τ labP) (kword K₀ τ lab)) *
          φscl K₀ τ (cden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ lab)) := by
          rw [hp, map_mul]
      _ = treeSum (Matrix.toBilin' ((Gk K₀ τ G₀).map (φscl K₀ τ)))
            (mapVec (φscl K₀ τ) (kvar K₀ τ labP)) ((kword K₀ τ lab).map (mapVec (φscl K₀ τ))) *
          cden (Matrix.toBilin' ((Gk K₀ τ G₀).map (φscl K₀ τ)))
            ((kword K₀ τ lab).map (mapVec (φscl K₀ τ))) := by
          rw [treeSum_map, cden_map]
      _ = treeSum (Matrix.toBilin' ((Gk K₀ τ G₀).map (φcst K₀ τ)))
            (tL K₀ τ • mapVec (φcst K₀ τ) (kvar K₀ τ labP)) (scale (tL K₀ τ) w') *
          cden (Matrix.toBilin' ((Gk K₀ τ G₀).map (φcst K₀ τ))) (scale (tL K₀ τ) w') := by
          rw [Gk_map_φscl, mapVec_φscl_kvar, map_φscl_kword]
      _ = tL K₀ τ ^ 8 * treeSum (Matrix.toBilin' ((Gk K₀ τ G₀).map (φcst K₀ τ)))
            (mapVec (φcst K₀ τ) (kvar K₀ τ labP)) w' *
          (tL K₀ τ ^ (2 * (civs w'.length).card) *
            cden (Matrix.toBilin' ((Gk K₀ τ G₀).map (φcst K₀ τ))) w') := by
          rw [treeSum_scale _ (tL_ne_zero K₀ τ), cden_scale]
      _ = tL K₀ τ ^ (8 + 2 * (civs lab.length).card) *
          φcst K₀ τ (treeSum (Matrix.toBilin' (Gk K₀ τ G₀)) (kvar K₀ τ labP) (kword K₀ τ lab) *
            cden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ lab)) := by
          rw [hw', treeSum_map, cden_map, map_mul, hlen, pow_add]
          ring
      _ = tL K₀ τ ^ (8 + 2 * (civs lab.length).card) * φcst K₀ τ (ρ K₀ τ p) := by rw [hp]
  rw [φscl_ρ, φcst_ρ, tL, ← map_pow, ← map_mul] at key
  exact isHomogeneous_of_scl K₀ τ p _ (ρ'_injective K₀ τ key)

/-- **The polynomial numerator of the actual Cayley amplitude is homogeneous of degree
`2 + 2·|pivs |ks.dropLast||`.** -/
theorem ampNumer_isHomogeneous (G₀ : Matrix ι ι K₀) (ks : List (ι → τ)) (p : MvPolynomial τ K₀)
    (hp : ρ K₀ τ p = amplitude (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks) *
      pden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks).dropLast) :
    p.IsHomogeneous (2 + 2 * (pivs (kword K₀ τ ks).dropLast.length).card) := by
  set w' : List (ι → FracT K₀ τ) := (kword K₀ τ ks).map (mapVec (φcst K₀ τ)) with hw'
  have hlen : w'.dropLast.length = (kword K₀ τ ks).dropLast.length := by
    simp [hw', List.length_dropLast]
  have key : φscl K₀ τ (ρ K₀ τ p) =
      tL K₀ τ ^ (2 + 2 * (pivs (kword K₀ τ ks).dropLast.length).card) * φcst K₀ τ (ρ K₀ τ p) := by
    calc φscl K₀ τ (ρ K₀ τ p)
        = φscl K₀ τ (amplitude (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks)) *
          φscl K₀ τ (pden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks).dropLast) := by
          rw [hp, map_mul]
      _ = amplitude (Matrix.toBilin' ((Gk K₀ τ G₀).map (φscl K₀ τ)))
            ((kword K₀ τ ks).map (mapVec (φscl K₀ τ))) *
          pden (Matrix.toBilin' ((Gk K₀ τ G₀).map (φscl K₀ τ)))
            ((kword K₀ τ ks).map (mapVec (φscl K₀ τ))).dropLast := by
          rw [amplitude_map, ← List.map_dropLast, pden_map]
      _ = amplitude (Matrix.toBilin' ((Gk K₀ τ G₀).map (φcst K₀ τ))) (scale (tL K₀ τ) w') *
          pden (Matrix.toBilin' ((Gk K₀ τ G₀).map (φcst K₀ τ))) (scale (tL K₀ τ) w'.dropLast) := by
          rw [Gk_map_φscl, map_φscl_kword, scale_dropLast]
      _ = tL K₀ τ ^ 2 * amplitude (Matrix.toBilin' ((Gk K₀ τ G₀).map (φcst K₀ τ))) w' *
          (tL K₀ τ ^ (2 * (pivs w'.dropLast.length).card) *
            pden (Matrix.toBilin' ((Gk K₀ τ G₀).map (φcst K₀ τ))) w'.dropLast) := by
          rw [amplitude_scale _ (tL_ne_zero K₀ τ), pden_scale]
      _ = tL K₀ τ ^ (2 + 2 * (pivs (kword K₀ τ ks).dropLast.length).card) *
          φcst K₀ τ (amplitude (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks) *
            pden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks).dropLast) := by
          rw [hlen, hw', amplitude_map, ← List.map_dropLast, pden_map, map_mul, pow_add]
          ring
      _ = tL K₀ τ ^ (2 + 2 * (pivs (kword K₀ τ ks).dropLast.length).card) *
          φcst K₀ τ (ρ K₀ τ p) := by rw [hp]
  rw [φscl_ρ, φcst_ρ, tL, ← map_pow, ← map_mul] at key
  exact isHomogeneous_of_scl K₀ τ p _ (ρ'_injective K₀ τ key)

/-- Existence and homogeneity of the source numerator. -/
theorem srcNumer_exists_isHomogeneous [CharZero K₀] (G₀ : Matrix ι ι K₀) (lab : List (ι → τ))
    (labP : ι → τ) :
    ∃ p : MvPolynomial τ K₀, ρ K₀ τ p =
      treeSum (Matrix.toBilin' (Gk K₀ τ G₀)) (kvar K₀ τ labP) (kword K₀ τ lab) *
        cden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ lab) ∧
      p.IsHomogeneous (8 + 2 * (civs lab.length).card) := by
  obtain ⟨p, hp⟩ := srcNumer_exists G₀ lab labP
  exact ⟨p, hp, srcNumer_isHomogeneous G₀ lab labP p hp⟩

/-- Existence and homogeneity of the amplitude numerator. -/
theorem ampNumer_exists_isHomogeneous (G₀ : Matrix ι ι K₀) (ks : List (ι → τ)) :
    ∃ p : MvPolynomial τ K₀, ρ K₀ τ p =
      amplitude (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks) *
        pden (Matrix.toBilin' (Gk K₀ τ G₀)) (kword K₀ τ ks).dropLast ∧
      p.IsHomogeneous (2 + 2 * (pivs (kword K₀ τ ks).dropLast.length).card) := by
  obtain ⟨p, hp⟩ := ampNumer_exists G₀ ks
  exact ⟨p, hp, ampNumer_isHomogeneous G₀ ks p hp⟩

end Main

end YMEYM.SourceHomogeneous
