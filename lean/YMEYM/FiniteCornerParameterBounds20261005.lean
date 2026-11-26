import YMEYM.FiniteCornerParameters20261005

/-! Quantitative bounds are evaluated from actual positive-power integrals.
They retain arbitrary fixed prefactors and nonzero mixed remainder values. -/

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped BigOperators Topology
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.FiniteCornerPoles20261005 YMEYM.FiniteCornerParameters20261005

namespace YMEYM.FiniteCornerParameterBounds20261005

theorem unitInterval_norm_cpow_integral {z : ℂ} (hz : -1 < z.re) :
    (∫ x : ℝ, ‖(x : ℂ) ^ z‖ ∂unitIntervalMeasure) = 1 / (1 + z.re) := by
  have he : (∫ x : ℝ, ‖(x : ℂ) ^ z‖ ∂unitIntervalMeasure) =
      ∫ x : ℝ in (0 : ℝ)..1, x ^ z.re := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Complex.norm_cpow_eq_rpow_re_of_pos hx.1 z
  rw [he, integral_rpow (Or.inl hz)]
  have hp : 0 < z.re + 1 := by linarith
  rw [Real.one_rpow, Real.zero_rpow hp.ne', sub_zero, add_comm z.re 1]

theorem powerWeight_norm_integral {κ : Type*} [Fintype κ] {a : κ → ℂ}
    (ha : ∀ i, -1 < (a i).re) :
    (∫ u : κ → ℝ, ‖powerWeight a u‖ ∂cubeMeasure) = ∏ i, 1 / (1 + (a i).re) := by
  have he : (∫ u : κ → ℝ, ∏ i, ‖(u i : ℂ) ^ a i‖ ∂cubeMeasure) =
      ∏ i, ∫ x : ℝ, ‖(x : ℂ) ^ a i‖ ∂unitIntervalMeasure := by
    simpa only [cubeMeasure] using!
      (integral_fintype_prod_eq_prod (fun (i : κ) (x : ℝ) => ‖(x : ℂ) ^ a i‖)
        (μ := fun _ : κ => unitIntervalMeasure))
  simp only [powerWeight, norm_prod]
  rw [he]
  apply Finset.prod_congr rfl
  intro i _hi
  exact unitInterval_norm_cpow_integral (ha i)

variable {ι : Type*} [DecidableEq ι] {m : ℕ}

theorem cornerControl_constant_nonneg {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) (S : Finset ι) : 0 ≤ C S := by
  have ht : (fun _ : ι => (0 : ℝ)) ∈ closedCube := mem_closedCube.mpr (fun _ => by norm_num)
  exact (norm_nonneg _).trans (h.2.2.2 S _ ht)

/-- Sharp positive-power denominator bound for the actual R_S(q).
The remainder's norm bound is derived, rather than assumed. -/
theorem subsetFamilyRemainder_norm_bound {U : Set (ParameterSpace m)}
    {f : ParameterSpace m → (ι → ℝ) → ℂ} {σ : ParameterSpace m → ι → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : ParameterCornerControls U f D C) (S : Finset ι) {q : ParameterSpace m} (hq : q ∈ U)
    (hσ : ∀ i : S, -1 < (σ q i).re) :
    ‖subsetFamilyRemainder S f σ q‖ ≤ C S * ∏ i : S, 1 / (1 + (σ q i).re) := by
  have hC := cornerControl_constant_nonneg (h.2 q hq) S
  calc
    _ ≤ ∫ u : S → ℝ, |C S| * ‖powerWeight (fun i : S => σ q i) u‖ ∂cubeMeasure := by
      apply norm_integral_le_of_norm_le ((powerWeight_integrable hσ).norm.const_mul |C S|)
      filter_upwards [ae_mem_openCube] with u hu
      change ‖subsetFamilyIntegrand S f σ q u‖ ≤ |C S| * ‖powerWeight (fun i : S => σ q i) u‖
      rw [subsetFamilyIntegrand_eq_shifted S f σ q hu, norm_mul]
      have hQ := (subsetFamilyQuotient_bound h S hq hu).trans (le_abs_self (C S))
      exact (mul_le_mul_of_nonneg_left hQ (norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = |C S| * ∏ i : S, 1 / (1 + (σ q i).re) := by
      rw [integral_const_mul, powerWeight_norm_integral hσ]
    _ = _ := by rw [abs_of_nonneg hC]

omit [DecidableEq ι] in
theorem subsetUniformBound_eq (S : Finset ι) (C : Finset ι → ℝ) {a : ℝ} (ha : -1 < a) :
    subsetUniformBound S C a = |C S| * (1 / (1 + a)) ^ Fintype.card S := by
  unfold subsetUniformBound subsetDominatingFunction
  rw [integral_const_mul, powerWeight_norm_integral (fun _ : S => by simpa only [Complex.ofReal_re] using ha)]
  simp only [Complex.ofReal_re, Finset.prod_const, Finset.card_univ]

omit [DecidableEq ι] in
theorem subsetUniformBound_half (S : Finset ι) (C : Finset ι → ℝ) :
    subsetUniformBound S C (-(1 / 2 : ℝ)) = |C S| * (2 : ℝ) ^ Fintype.card S := by
  rw [subsetUniformBound_eq S C (by norm_num)]
  norm_num

theorem subsetFamilyRemainders_CLM_quantitative [Fintype ι]
    {f : ParameterSpace m → (ι → ℝ) → ℂ} (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (h : ParameterCornerControls (Metric.ball 0 ρ) f D C) :
    ∃ r > 0, r ≤ ρ ∧ ∀ S : Finset ι,
      ContinuousOn (subsetFamilyRemainder S f σ) (Metric.ball 0 r) ∧
      ∀ q ∈ Metric.ball 0 r, ‖subsetFamilyRemainder S f σ q‖ ≤ C S * (2 : ℝ) ^ Fintype.card S := by
  obtain ⟨r, hr, hrρ, hR⟩ := subsetFamilyRemainders_CLM_local σ hρ h
  refine ⟨r, hr, hrρ, fun S => ⟨(hR S).1, ?_⟩⟩
  intro q hq
  have hC := cornerControl_constant_nonneg (h.2 0 (Metric.mem_ball_self hρ)) S
  simpa only [subsetUniformBound_half, abs_of_nonneg hC] using (hR S).2 q hq

omit [DecidableEq ι] in
theorem CLM_coordinate_product_norm_bound [Fintype ι]
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (S : Finset ι) (q : ParameterSpace m) :
    ‖∏ i ∈ S, σ q i‖ ≤ ‖σ‖ ^ S.card * ‖q‖ ^ S.card := by
  rw [norm_prod, ← mul_pow]
  have hp : (∏ i ∈ S, ‖σ q i‖) ≤ ∏ _i ∈ S, (‖σ‖ * ‖q‖) := by
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _hi
    exact (norm_le_pi_norm (σ q) i).trans (σ.le_opNorm q)
  simpa only [Finset.prod_const] using hp

/-- Quantitative estimate for actual normalized Mellin summands. No Taylor
series, formal coefficient family, or assumed remainder bound is used. -/
theorem subsetCLMSummands_local_bound [Fintype ι]
    {f : ParameterSpace m → (ι → ℝ) → ℂ} (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (h : ParameterCornerControls (Metric.ball 0 ρ) f D C) :
    ∃ r > 0, r ≤ ρ ∧ ∀ S : Finset ι, ∀ q ∈ Metric.ball 0 r,
      ‖(∏ i ∈ S, σ q i) * subsetFamilyRemainder S f σ q‖ ≤
        (C S * (2 : ℝ) ^ S.card * ‖σ‖ ^ S.card) * ‖q‖ ^ S.card := by
  obtain ⟨r, hr, hrρ, hR⟩ := subsetFamilyRemainders_CLM_quantitative σ hρ h
  refine ⟨r, hr, hrρ, fun S q hq => ?_⟩
  have hB : ‖subsetFamilyRemainder S f σ q‖ ≤ C S * (2 : ℝ) ^ S.card := by
    simpa only [Fintype.card_coe] using (hR S).2 q hq
  rw [norm_mul]
  calc
    _ ≤ (‖σ‖ ^ S.card * ‖q‖ ^ S.card) * ‖subsetFamilyRemainder S f σ q‖ :=
      mul_le_mul_of_nonneg_right (CLM_coordinate_product_norm_bound σ S q) (norm_nonneg _)
    _ ≤ (‖σ‖ ^ S.card * ‖q‖ ^ S.card) * (C S * (2 : ℝ) ^ S.card) :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
    _ = _ := by ring

/-- For linear exponent maps the actual high-subset terms are O(norm(q)^3).
The CLM condition is essential; plain continuity of sigma is not a Lipschitz bound. -/
theorem subsetCLMSummand_isBigO_cubic [Fintype ι]
    {f : ParameterSpace m → (ι → ℝ) → ℂ} (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (h : ParameterCornerControls (Metric.ball 0 ρ) f D C)
    (S : Finset ι) (hS : 3 ≤ S.card) :
    (fun q => (∏ i ∈ S, σ q i) * subsetFamilyRemainder S f σ q)
      =O[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 3) := by
  obtain ⟨r, hr, _hrρ, hB⟩ := subsetCLMSummands_local_bound σ hρ h
  apply IsBigO.of_bound (C S * (2 : ℝ) ^ S.card * ‖σ‖ ^ S.card)
  filter_upwards [Metric.ball_mem_nhds (0 : ParameterSpace m) hr,
    Metric.ball_mem_nhds (0 : ParameterSpace m) (by norm_num : (0 : ℝ) < 1)] with q hqr hq1
  have hqnlt : ‖q‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hq1
  have hqn : ‖q‖ ≤ 1 := hqnlt.le
  have hC := cornerControl_constant_nonneg (h.2 0 (Metric.mem_ball_self hρ)) S
  have hcoef : 0 ≤ C S * (2 : ℝ) ^ S.card * ‖σ‖ ^ S.card := by positivity
  have hp : ‖q‖ ^ S.card ≤ ‖q‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg _) hqn hS
  have hb := (hB S q hqr).trans (mul_le_mul_of_nonneg_left hp hcoef)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg q) 3)] using hb

end YMEYM.FiniteCornerParameterBounds20261005
