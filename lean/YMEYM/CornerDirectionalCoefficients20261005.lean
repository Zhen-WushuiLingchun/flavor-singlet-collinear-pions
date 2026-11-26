import YMEYM.CornerPolynomialBlocks20261005
import YMEYM.WorldsheetPeanoIdentities20261005

/-! Actual single-chart right Peano coefficients obtained from the joint jet.
The normalized original integral is identified only on positive-real-part
Mellin directions. Nonzero exponents alone do not give convergence. -/
noncomputable section
namespace YMEYM.CornerDirectionalCoefficients20261005

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Filter Asymptotics MvPolynomial
open scoped BigOperators Topology
open YMEYM.FiniteCornerMellin20261005 YMEYM.FiniteCornerPoles20261005
open YMEYM.FiniteCornerParameters20261005 YMEYM.FiniteCornerPeano20261005
open YMEYM.CornerPolynomialBlocks20261005
open YMEYM.ControlledVectorEndpoint20261005 (ControlledVectorEndpointFamily)
open YMEYM.SingletonCornerFrechet20261005 (axisFamily)
open YMEYM.WorldsheetPeanoIdentities20261005 (HasRightCoefficients2 coefficients_const_mul)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m l : ℕ}

theorem parameterLine_tendsto (s : ParameterSpace m) :
    Tendsto (fun a : ℝ => (a : ℂ) • s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ha : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun _ : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 s) := tendsto_const_nhds
  simpa using ha.smul hs

theorem jointLittleO_line_quotient {r : ParameterSpace m → ℂ}
    (hr : r =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2))
    (s : ParameterSpace m) :
    Tendsto (fun a : ℝ => r ((a : ℂ) • s) / (a : ℂ) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hb : (fun a : ℝ => ‖(a : ℂ) • s‖ ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun a => (a : ℂ) ^ 2) := by
    apply IsBigO.of_bound (‖s‖ ^ 2)
    filter_upwards [] with a
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, mul_pow, norm_pow]
    exact le_of_eq (mul_comm _ _)
  exact ((hr.comp_tendsto (parameterLine_tendsto s)).trans_isBigO hb).tendsto_div_nhds_zero

theorem rightCoefficients_of_remainder (f : ℝ → ℂ) (c0 c1 c2 : ℂ)
    (hr : Tendsto (fun a => (f a - (c0 + (a : ℂ) * c1 + (a : ℂ) ^ 2 * c2)) /
      (a : ℂ) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    HasRightCoefficients2 f c0 c1 c2 := by
  let r := fun a : ℝ => (f a - (c0 + (a : ℂ) * c1 + (a : ℂ) ^ 2 * c2)) / (a : ℂ) ^ 2
  have ha : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, (a : ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with a h
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt h)
  have hr' : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := hr
  have h0 : Tendsto (fun a : ℝ => c0 + (a : ℂ) * c1 + (a : ℂ) ^ 2 * c2 + (a : ℂ) ^ 2 * r a)
      (𝓝[>] (0 : ℝ)) (𝓝 c0) := by
    simpa using ((tendsto_const_nhds.add (ha.mul_const c1)).add
      ((ha.pow 2).mul_const c2)).add ((ha.pow 2).mul hr')
  have h1 : Tendsto (fun a : ℝ => c1 + (a : ℂ) * c2 + (a : ℂ) * r a)
      (𝓝[>] (0 : ℝ)) (𝓝 c1) := by
    simpa using (tendsto_const_nhds.add (ha.mul_const c2)).add (ha.mul hr')
  have h2 : Tendsto (fun a => c2 + r a) (𝓝[>] (0 : ℝ)) (𝓝 c2) := by
    simpa using tendsto_const_nhds.add hr'
  refine ⟨h0.congr' ?_,h1.congr' ?_,h2.congr' ?_⟩
  all_goals
    filter_upwards [hpos] with a ha0
    dsimp [r]
    field_simp [ha0]
    ring

theorem rightCoefficients_congr {f g : ℝ → ℂ} {c0 c1 c2 : ℂ}
    (hf : HasRightCoefficients2 f c0 c1 c2)
    (he : f =ᶠ[𝓝[>] (0 : ℝ)] g) : HasRightCoefficients2 g c0 c1 c2 := by
  refine ⟨hf.1.congr' he,hf.2.1.congr' ?_,hf.2.2.congr' ?_⟩
  · filter_upwards [he] with a ha
    rw [ha]
  · filter_upwards [he] with a ha
    rw [ha]

theorem actualCorner_hasRightCoefficients (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (hj : (fun q => finiteCornerRenormalized (f q) (σ q) -
      actualCornerPeanoPolynomial σ f Fq L B q)
        =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2)) (s : ParameterSpace m) :
    HasRightCoefficients2 (fun a : ℝ => finiteCornerRenormalized (f ((a : ℂ) • s)) (σ ((a : ℂ) • s)))
      (eval s (block0 f)) (eval s (block1 σ f L)) (eval s (block2 σ f Fq B)) := by
  apply rightCoefficients_of_remainder
  simpa only [actualPolynomial_on_line] using jointLittleO_line_quotient hj s

theorem actualCorner_pullback_hasRightCoefficients (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (hj : (fun q => finiteCornerRenormalized (f q) (σ q) -
      actualCornerPeanoPolynomial σ f Fq L B q)
        =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2))
    (A : ParameterSpace l →L[ℂ] ParameterSpace m) (s : ParameterSpace l) :
    HasRightCoefficients2 (fun a : ℝ =>
      finiteCornerRenormalized (f (A ((a : ℂ) • s))) (σ (A ((a : ℂ) • s))))
      (eval s (linearPullback A (block0 f)))
      (eval s (linearPullback A (block1 σ f L)))
      (eval s (linearPullback A (block2 σ f Fq B))) := by
  simpa only [eval_linearPullback, map_smul] using
    actualCorner_hasRightCoefficients σ f Fq L B hj (A s)

omit [DecidableEq ι] in
theorem exponentProduct_scaling (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (a : ℂ) (s : ParameterSpace m) :
    (∏ i : ι, σ (a • s) i) = a ^ Fintype.card ι * ∏ i : ι, σ s i := by
  simp [map_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

omit [DecidableEq ι] in
theorem exponentProduct_ne_zero (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (s : ParameterSpace m) (hs : ∀ i : ι, σ s i ≠ 0) : (∏ i : ι, σ s i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => hs i)

theorem normalizedIntegral_eventually_eq (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hcorner : ParameterCornerControls (Metric.ball 0 ρ) f D C)
    (s : ParameterSpace m) (hs : ∀ i : ι, 0 < (σ s i).re) :
    (fun a : ℝ => (a : ℂ) ^ Fintype.card ι *
      finiteCornerIntegral (f ((a : ℂ) • s)) (σ ((a : ℂ) • s)))
      =ᶠ[𝓝[>] (0 : ℝ)]
    (fun a => finiteCornerRenormalized (f ((a : ℂ) • s)) (σ ((a : ℂ) • s)) /
      (∏ i : ι, σ s i)) := by
  have hd : (∏ i : ι, σ s i) ≠ 0 := exponentProduct_ne_zero σ s
    (fun i => fun hz => by simpa [hz] using hs i)
  have hb := (parameterLine_tendsto s).eventually (Metric.ball_mem_nhds 0 hρ)
  filter_upwards [hb,self_mem_nhdsWithin] with a ha hapos
  have hσ : ∀ i : ι, 0 < (σ ((a : ℂ) • s) i).re := by
    intro i
    simpa [map_smul, Pi.smul_apply, smul_eq_mul] using mul_pos hapos (hs i)
  apply (eq_div_iff hd).mpr
  calc
    ((a : ℂ) ^ Fintype.card ι * finiteCornerIntegral (f ((a : ℂ) • s)) (σ ((a : ℂ) • s))) *
        (∏ i : ι, σ s i) =
      ((a : ℂ) ^ Fintype.card ι * (∏ i : ι, σ s i)) *
        finiteCornerIntegral (f ((a : ℂ) • s)) (σ ((a : ℂ) • s)) := by ring
    _ = finiteCornerRenormalized (f ((a : ℂ) • s)) (σ ((a : ℂ) • s)) := by
      rw [← exponentProduct_scaling]
      exact finiteCornerRenormalized_eq_integral (hcorner.2 _ ha) hσ

theorem normalizedIntegral_hasRightCoefficients (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {K : ι → ℝ} {Fx : ι → ParameterSpace m → ℝ → ℂ}
    {Fq Fqx : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hcorner : ParameterCornerControls (Metric.ball 0 ρ) f D C)
    (haxis : ∀ i : ι, ControlledVectorEndpointFamily (axisFamily i f) (Fx i) (Fq i) (Fqx i) ρ (K i))
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (hendpoint : (fun q => f q (fun _ => 0) - (f 0 (fun _ => 0) + L q + B q q))
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2))
    (s : ParameterSpace m) (hs : ∀ i : ι, 0 < (σ s i).re) :
    HasRightCoefficients2 (fun a : ℝ => (a : ℂ) ^ Fintype.card ι *
      finiteCornerIntegral (f ((a : ℂ) • s)) (σ ((a : ℂ) • s)))
      (eval s (block0 f) / eval s (exponentDenominator σ))
      (eval s (block1 σ f L) / eval s (exponentDenominator σ))
      (eval s (block2 σ f Fq B) / eval s (exponentDenominator σ)) := by
  have hj := finiteCornerRenormalized_jointSecondJet σ hρ hρ1 hcorner haxis L B hendpoint
  have hc := coefficients_const_mul (∏ i : ι, σ s i)⁻¹ _ _ _ _
    (actualCorner_hasRightCoefficients σ f Fq L B hj s)
  have hc' : HasRightCoefficients2 (fun a : ℝ =>
      finiteCornerRenormalized (f ((a : ℂ) • s)) (σ ((a : ℂ) • s)) / (∏ i : ι, σ s i))
      (eval s (block0 f) / eval s (exponentDenominator σ))
      (eval s (block1 σ f L) / eval s (exponentDenominator σ))
      (eval s (block2 σ f Fq B) / eval s (exponentDenominator σ)) := by
    simpa only [eval_exponentDenominator, div_eq_mul_inv, mul_comm] using hc
  exact rightCoefficients_congr hc' (normalizedIntegral_eventually_eq σ hρ hcorner s hs).symm

theorem rationalBlocks_scaling (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (a : ℂ) (s : ParameterSpace m) :
    eval (a • s) (block0 f) / eval (a • s) (exponentDenominator σ) =
      (a ^ 0 / a ^ Fintype.card ι) * (eval s (block0 f) / eval s (exponentDenominator σ)) ∧
    eval (a • s) (block1 σ f L) / eval (a • s) (exponentDenominator σ) =
      (a ^ 1 / a ^ Fintype.card ι) * (eval s (block1 σ f L) / eval s (exponentDenominator σ)) ∧
    eval (a • s) (block2 σ f Fq B) / eval (a • s) (exponentDenominator σ) =
      (a ^ 2 / a ^ Fintype.card ι) * (eval s (block2 σ f Fq B) / eval s (exponentDenominator σ)) := by
  obtain ⟨h0,h1,h2⟩ := block_evaluation_scaling σ f Fq L B a s
  rw [h0,h1,h2,eval_exponentDenominator,exponentProduct_scaling]
  simp only [eval_exponentDenominator,pow_zero,pow_one,
    div_eq_mul_inv,mul_inv_rev]
  constructor
  · ring
  constructor <;> ring

theorem rationalBlocks_scaling_degree (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (a : ℂ) (ha : a ≠ 0) (s : ParameterSpace m) :
    eval (a • s) (block0 f) / eval (a • s) (exponentDenominator σ) =
      a ^ (((0 : ℕ) : ℤ) - Fintype.card ι) * (eval s (block0 f) / eval s (exponentDenominator σ)) ∧
    eval (a • s) (block1 σ f L) / eval (a • s) (exponentDenominator σ) =
      a ^ (((1 : ℕ) : ℤ) - Fintype.card ι) * (eval s (block1 σ f L) / eval s (exponentDenominator σ)) ∧
    eval (a • s) (block2 σ f Fq B) / eval (a • s) (exponentDenominator σ) =
      a ^ (((2 : ℕ) : ℤ) - Fintype.card ι) * (eval s (block2 σ f Fq B) / eval s (exponentDenominator σ)) := by
  have hw (w : ℕ) : a ^ ((w : ℤ) - Fintype.card ι) = a ^ w / a ^ Fintype.card ι :=
    zpow_natCast_sub_natCast₀ ha w (Fintype.card ι)
  rw [hw 0,hw 1,hw 2]
  exact rationalBlocks_scaling σ f Fq L B a s

end YMEYM.CornerDirectionalCoefficients20261005
