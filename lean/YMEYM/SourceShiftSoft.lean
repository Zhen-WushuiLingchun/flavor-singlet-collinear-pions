import YMEYM.ChiralShift
import YMEYM.SourceSoftSeries
import YMEYM.SourceHomogeneous
import YMEYM.CayleyFunctorial
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Adler roots of the polynomial numerator of the conserved-shift source tree sum

The conserved affine shift of `ChiralShift` replaces the `i`-th hard momentum by
`(1 - z * a i) • p i` (`ChiralShift.shifted`, a vector of rational functions of the shift
parameter `z`). `SourceDenominator.treeSum_numer_poly` presents the shifted tree sum as a
polynomial `num` in `z` divided by the cyclic channel product `cden`. This file locates two
zeroes of that polynomial numerator.

The tool is the formal expansion at a finite point `z = r + X`: the ring homomorphism

  `εr r : RatFunc K₀ →+* LaurentSeries K₀`

obtained by `IsFractionRing.lift` from `q ↦ ((q.comp (X + C r) : K₀[X]) : K₀⟦X⟧) ↪ LaurentSeries`.
Under `εr r` the shifted momentum of letter `i` becomes the power-series momentum

  `shiftSeries p a r i = C ((1 - r * a i) * p i) - X * C (a i * p i)`,

whose value at `X = 0` is `(1 - r * a i) • p i`. Choosing `r = (a i₀)⁻¹` therefore sends the
`i₀`-th hard momentum to zero at `X = 0`, and the frozen soft theorems of `SourceSoftSeries`
and `ChiralSoftRegular` apply:

* `shiftNumer_pion_root`: at `r = (a i₀)⁻¹` with `i₀` a letter of the word, all hard momenta
  null and the soft-point cyclic channels regular, `X - C (a i₀)⁻¹ ∣ num` (Adler zero).
* `shiftNumer_singlet_root`: at `r = (a singlet)⁻¹` the source momentum becomes `X` times a
  power series, and `(X - C (a singlet)⁻¹) ^ 4 ∣ num`.

Both statements use only the shift data (`a i ≠ 0`, nullness of the original hard momenta,
cyclic channel regularity at the soft point) and the defining equation of `num`. Nothing about
values, degrees, regularity or residues of the tree sum or of `num` is assumed.

Not covered here: the existence of a `num` (that is `SourceDenominator.treeSum_numer_poly` in a
coordinate model), the genericity of the regularity hypothesis `hr`, and any statement about the
multiplicity of these roots beyond the displayed divisibility.
-/

set_option autoImplicit false

namespace YMEYM.SourceShiftSoft

noncomputable section

open CayleyTrees ChiralAction ChiralSoftRegular SourceDenominator CayleyFunctorial

variable {K₀ : Type*} [Field K₀]

/-! ### A. The embedding at `z = r + X` -/

theorem inclusion_injective : Function.Injective (inclusion (K := K₀)) :=
  HahnSeries.ofPowerSeries_injective

/-- Recentring is involutive: `(q ∘ (X + C r)) ∘ (X - C r) = q`. -/
theorem comp_add_comp_sub (r : K₀) (q : Polynomial K₀) :
    (q.comp (Polynomial.X + Polynomial.C r)).comp (Polynomial.X - Polynomial.C r) = q := by
  have h : (Polynomial.X + Polynomial.C r).comp (Polynomial.X - Polynomial.C r)
      = (Polynomial.X : Polynomial K₀) := by
    simp [Polynomial.add_comp]
  rw [Polynomial.comp_assoc, h, Polynomial.comp_X]

theorem comp_add_injective (r : K₀) :
    Function.Injective fun q : Polynomial K₀ => q.comp (Polynomial.X + Polynomial.C r) :=
  Function.LeftInverse.injective
    (g := fun q : Polynomial K₀ => q.comp (Polynomial.X - Polynomial.C r))
    (fun q => comp_add_comp_sub r q)

/-- The polynomial expansion at `z = r + X`, landing in Laurent series. -/
def shiftHom (r : K₀) : Polynomial K₀ →+* LaurentSeries K₀ :=
  (inclusion (K := K₀)).comp
    (Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.compRingHom (Polynomial.X + Polynomial.C r)))

theorem shiftHom_apply (r : K₀) (q : Polynomial K₀) :
    shiftHom r q =
      inclusion ((q.comp (Polynomial.X + Polynomial.C r) : Polynomial K₀) : PowerSeries K₀) :=
  rfl

theorem shiftHom_injective (r : K₀) : Function.Injective (shiftHom r) := by
  intro x y h
  rw [shiftHom_apply, shiftHom_apply] at h
  exact comp_add_injective r (Polynomial.coe_injective K₀ (inclusion_injective h))

/-- **The embedding `z = r + X`** of the rational functions of the shift parameter into the
formal Laurent series of the soft parameter `X`. -/
def εr (r : K₀) : RatFunc K₀ →+* LaurentSeries K₀ := IsFractionRing.lift (shiftHom_injective r)

theorem εr_algebraMap (r : K₀) (q : Polynomial K₀) :
    εr r (algebraMap (Polynomial K₀) (RatFunc K₀) q) =
      inclusion ((q.comp (Polynomial.X + Polynomial.C r) : Polynomial K₀) : PowerSeries K₀) := by
  rw [εr, IsFractionRing.lift_algebraMap]
  rfl

theorem εr_C (r c : K₀) : εr r (RatFunc.C c) = inclusion (PowerSeries.C c) := by
  rw [← RatFunc.algebraMap_C, εr_algebraMap]
  congr 1
  rw [Polynomial.C_comp, Polynomial.coe_C]

theorem εr_X (r : K₀) : εr r (RatFunc.X : RatFunc K₀)
    = inclusion (PowerSeries.C r + PowerSeries.X) := by
  rw [← RatFunc.algebraMap_X, εr_algebraMap]
  congr 1
  rw [Polynomial.X_comp, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]

theorem εr_injective (r : K₀) : Function.Injective (εr r) := (εr r).injective

/-! ### B. The momentum dictionary -/

variable {I ι : Type*}

/-- The image of the conserved-shift momentum of letter `i` under `z = r + X`. -/
def shiftSeries (p : I → ι → K₀) (a : I → K₀) (r : K₀) (i : I) : ι → PowerSeries K₀ :=
  fun j => PowerSeries.C ((1 - r * a i) * p i j) - PowerSeries.X * PowerSeries.C (a i * p i j)

theorem mapVec_εr_shifted (p : I → ι → K₀) (a : I → K₀) (r : K₀) (i : I) :
    mapVec (εr r) (ChiralShift.shifted p a i) = lift (shiftSeries p a r i) := by
  funext j
  have hs : ChiralShift.shifted p a i j
      = RatFunc.C (p i j) + RatFunc.X * RatFunc.C (-(a i * p i j)) := by
    simp [ChiralShift.shifted, AffineChannel.momentum, AffineChannel.constant]
  show εr r (ChiralShift.shifted p a i j) = inclusion (shiftSeries p a r i j)
  rw [hs, map_add, map_mul, εr_C, εr_X, εr_C, ← map_mul, ← map_add]
  congr 1
  simp only [shiftSeries, map_neg, map_mul, map_sub, map_one]
  ring

theorem atZero_shiftSeries (p : I → ι → K₀) (a : I → K₀) (r : K₀) (i : I) :
    atZero (shiftSeries p a r i) = (1 - r * a i) • p i := by
  funext j
  simp [atZero, shiftSeries]

theorem word_map_εr (p : I → ι → K₀) (a : I → K₀) (r : K₀) (w : List I) :
    (w.map (ChiralShift.shifted p a)).map (mapVec (εr r))
      = (w.map (shiftSeries p a r)).map lift := by
  simp only [List.map_map, Function.comp_def, mapVec_εr_shifted]

variable [Fintype ι] [DecidableEq ι]

theorem cayleyMetric_eq (G : Matrix ι ι K₀) :
    CayleyDegree.metric G = Matrix.toBilin' (G.map ⇑(RatFunc.C : K₀ →+* RatFunc K₀)) := rfl

theorem toBilin'_map_εr (r : K₀) (G : Matrix ι ι K₀) :
    Matrix.toBilin' ((G.map ⇑(RatFunc.C : K₀ →+* RatFunc K₀)).map ⇑(εr r)) = metric G := by
  have h : (G.map ⇑(RatFunc.C : K₀ →+* RatFunc K₀)).map ⇑(εr r)
      = G.map (fun x => inclusion (PowerSeries.C x)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, εr_C]
  rw [h]
  rfl

/-- **The tree sum of the conserved shift, expanded at `z = r + X`.** -/
theorem εr_Az (r : K₀) (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (singlet : I)
    (w : List I) :
    εr r (treeSum (CayleyDegree.metric G) (ChiralShift.shifted p a singlet)
        (w.map (ChiralShift.shifted p a)))
      = treeSum (metric G) (lift (shiftSeries p a r singlet))
          ((w.map (shiftSeries p a r)).map lift) := by
  have h := treeSum_map (εr r) (G.map ⇑(RatFunc.C : K₀ →+* RatFunc K₀))
    (ChiralShift.shifted p a singlet) (w.map (ChiralShift.shifted p a))
  rw [toBilin'_map_εr, mapVec_εr_shifted, word_map_εr] at h
  rw [cayleyMetric_eq, ← h]

/-- The image of the cyclic channel product under `z = r + X`. -/
def shiftDen (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (r : K₀) (w : List I) :
    PowerSeries K₀ :=
  ∏ q ∈ civs w.length,
    seriesMetric G (cseg (w.map (shiftSeries p a r)) q).sum (cseg (w.map (shiftSeries p a r)) q).sum

/-- **The cyclic channel product, expanded at `z = r + X`.** -/
theorem εr_cden (r : K₀) (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (w : List I) :
    εr r (cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
      = inclusion (shiftDen G p a r w) := by
  have h := SourceHomogeneous.cden_map (εr r) (G.map ⇑(RatFunc.C : K₀ →+* RatFunc K₀))
    (w.map (ChiralShift.shifted p a))
  rw [toBilin'_map_εr, word_map_εr] at h
  rw [cayleyMetric_eq, ← h]
  simp only [cden, shiftDen, List.length_map, map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [SourceHomogeneous.cseg_map, prop_lift]

/-! ### C. The numerator at `z = r + X` -/

/-- If the expanded tree sum is `inclusion S`, the recentred numerator is `S · D_r`. -/
theorem comp_eq_of_treeSum (r : K₀) (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀)
    (singlet : I) (w : List I) (num : Polynomial K₀)
    (hnum : algebraMap (Polynomial K₀) (RatFunc K₀) num =
      treeSum (CayleyDegree.metric G) (ChiralShift.shifted p a singlet)
          (w.map (ChiralShift.shifted p a)) *
        cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (S : PowerSeries K₀)
    (hS : treeSum (metric G) (lift (shiftSeries p a r singlet))
      ((w.map (shiftSeries p a r)).map lift) = inclusion S) :
    ((num.comp (Polynomial.X + Polynomial.C r) : Polynomial K₀) : PowerSeries K₀)
      = S * shiftDen G p a r w := by
  have h1 : εr r (algebraMap (Polynomial K₀) (RatFunc K₀) num)
      = inclusion (S * shiftDen G p a r w) := by
    rw [hnum, map_mul, εr_Az, hS, εr_cden, ← map_mul]
  rw [εr_algebraMap] at h1
  exact inclusion_injective h1

/-! ### D. The pion Adler root -/

theorem null_atZero_shiftSeries (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (r : K₀)
    (w : List I) (hnull : ∀ i ∈ w, Matrix.toBilin' G (p i) (p i) = 0) :
    ∀ v ∈ (w.map (shiftSeries p a r)).map atZero, Matrix.toBilin' G v v = 0 := by
  intro v hv
  rw [List.map_map] at hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  simp only [Function.comp_apply, atZero_shiftSeries, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hnull i hi, mul_zero]

/-- **The Adler zero of the shift numerator at the pion point `z = (a i₀)⁻¹`.** -/
theorem shiftNumer_pion_root [CharZero K₀] (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀)
    (singlet : I) (w : List I) (i₀ : I) (hi₀ : i₀ ∈ w) (ha : a i₀ ≠ 0)
    (hnull : ∀ i ∈ w, Matrix.toBilin' G (p i) (p i) = 0)
    (hr : CyclicRegularChannels G (w.map (shiftSeries p a (a i₀)⁻¹)))
    (num : Polynomial K₀)
    (hnum : algebraMap (Polynomial K₀) (RatFunc K₀) num =
      treeSum (CayleyDegree.metric G) (ChiralShift.shifted p a singlet)
          (w.map (ChiralShift.shifted p a)) *
        cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a))) :
    Polynomial.X - Polynomial.C (a i₀)⁻¹ ∣ num := by
  set r : K₀ := (a i₀)⁻¹ with hrdef
  obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem hi₀
  have hklen : k < (w.map (shiftSeries p a r)).length := by simpa using hk
  have hsoft : atZero (w.map (shiftSeries p a r))[k] = 0 := by
    rw [List.getElem_map, hwk, atZero_shiftSeries, hrdef, inv_mul_cancel₀ ha, sub_self,
      zero_smul]
  obtain ⟨A, hA⟩ := SourceSoftSeries.treeSum_soft_order_one G (shiftSeries p a r singlet)
    (w.map (shiftSeries p a r)) k hklen hsoft
    (null_atZero_shiftSeries G p a r w hnull) hr
  have hcomp := comp_eq_of_treeSum r G p a singlet w num hnum _ hA
  have hroot : num.eval r = 0 := by
    have h0 : PowerSeries.constantCoeff
        ((num.comp (Polynomial.X + Polynomial.C r) : Polynomial K₀) : PowerSeries K₀) = 0 := by
      rw [hcomp, mul_assoc, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp] at h0
    simpa using h0
  exact Polynomial.dvd_iff_isRoot.mpr hroot

/-! ### E. The singlet root of order four -/

omit [Fintype ι] [DecidableEq ι] in
theorem lift_shiftSeries_singlet (p : I → ι → K₀) (a : I → K₀) (singlet : I)
    (ha : a singlet ≠ 0) :
    lift (shiftSeries p a (a singlet)⁻¹ singlet)
      = inclusion (PowerSeries.X : PowerSeries K₀) •
          lift (fun j => PowerSeries.C (-(a singlet * p singlet j))) := by
  funext j
  simp only [lift, shiftSeries, Pi.smul_apply, smul_eq_mul, ← map_mul,
    inv_mul_cancel₀ ha, sub_self, zero_mul, map_zero, zero_sub]
  congr 1
  rw [map_neg]
  ring

/-- **The fourth-order singlet root of the shift numerator at `z = (a singlet)⁻¹`.** -/
theorem shiftNumer_singlet_root (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀)
    (singlet : I) (w : List I) (ha : a singlet ≠ 0)
    (hr : CyclicRegularChannels G (w.map (shiftSeries p a (a singlet)⁻¹)))
    (num : Polynomial K₀)
    (hnum : algebraMap (Polynomial K₀) (RatFunc K₀) num =
      treeSum (CayleyDegree.metric G) (ChiralShift.shifted p a singlet)
          (w.map (ChiralShift.shifted p a)) *
        cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a))) :
    (Polynomial.X - Polynomial.C (a singlet)⁻¹) ^ 4 ∣ num := by
  set r : K₀ := (a singlet)⁻¹ with hrdef
  obtain ⟨A, hA⟩ := singlet_soft_order_four G (fun j => PowerSeries.C (-(a singlet * p singlet j)))
    (w.map (shiftSeries p a r)) hr
  rw [← lift_shiftSeries_singlet p a singlet ha] at hA
  have hcomp := comp_eq_of_treeSum r G p a singlet w num hnum _ hA
  have hdvd : (Polynomial.X : Polynomial K₀) ^ 4 ∣
      num.comp (Polynomial.X + Polynomial.C r) := by
    refine Polynomial.X_pow_dvd_iff.mpr fun d hd => ?_
    have h0 : (PowerSeries.coeff d)
        ((num.comp (Polynomial.X + Polynomial.C r) : Polynomial K₀) : PowerSeries K₀) = 0 := by
      rw [hcomp, mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    rwa [Polynomial.coeff_coe] at h0
  have himg := map_dvd (Polynomial.compRingHom (Polynomial.X - Polynomial.C r)) hdvd
  rw [map_pow] at himg
  simpa only [Polynomial.coe_compRingHom_apply, Polynomial.X_comp, comp_add_comp_sub] using himg

end

end YMEYM.SourceShiftSoft
