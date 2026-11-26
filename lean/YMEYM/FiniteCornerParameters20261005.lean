import YMEYM.FiniteCornerPoles20261005
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Actual independent finite complex parameter families of all finite
corner remainders. Joint numerator continuity and uniform real mixed
derivative controls produce a common L1 majorant and genuine Bochner DCT. -/

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped BigOperators Topology
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.FiniteCornerPoles20261005

namespace YMEYM.FiniteCornerParameters20261005

abbrev ParameterSpace (m : ℕ) := Fin m → ℂ

variable {ι : Type*} [DecidableEq ι] {m : ℕ}

def ParameterCornerControls (U : Set (ParameterSpace m))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ) (C : Finset ι → ℝ) : Prop :=
  ContinuousOn (fun p : ParameterSpace m × (ι → ℝ) => f p.1 p.2) (U ×ˢ closedCube) ∧
  ∀ q ∈ U, FiniteCornerControls (f q) (D q) C

def subsetFamilyIntegrand (S : Finset ι) (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (σ : ParameterSpace m → ι → ℂ) (q : ParameterSpace m) (u : S → ℝ) : ℂ :=
  powerWeight (fun i : S => σ q i - 1) u * delta S (f q) (faceLift S u)

def subsetFamilyRemainder (S : Finset ι) (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (σ : ParameterSpace m → ι → ℂ) (q : ParameterSpace m) : ℂ :=
  subsetMellinIntegral S (f q) (σ q)

def subsetDominatingFunction (S : Finset ι) (C : Finset ι → ℝ) (a : ℝ) (u : S → ℝ) : ℝ :=
  |C S| * ‖powerWeight (fun _ : S => (a : ℂ)) u‖

def subsetUniformBound (S : Finset ι) (C : Finset ι → ℝ) (a : ℝ) : ℝ :=
  ∫ u : S → ℝ, subsetDominatingFunction S C a u ∂cubeMeasure

theorem parameterCornerControls_mono {U V : Set (ParameterSpace m)}
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : ParameterCornerControls U f D C) (hVU : V ⊆ U) : ParameterCornerControls V f D C :=
  ⟨h.1.mono (fun _ hp => ⟨hVU hp.1, hp.2⟩), fun q hq => h.2 q (hVU hq)⟩

theorem delta_parameter_continuousOn {U : Set (ParameterSpace m)}
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    (hf : ContinuousOn (fun p : ParameterSpace m × (ι → ℝ) => f p.1 p.2) (U ×ˢ closedCube))
    (S : Finset ι) {t : ι → ℝ} (ht : t ∈ closedCube) :
    ContinuousOn (fun q => delta S (f q) t) U := by
  apply continuousOn_finsetSum
  intro T _hT
  have hslice : ContinuousOn (fun q : ParameterSpace m => f q (reset T t)) U :=
    hf.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hq => ⟨hq, reset_mem_closedCube T ht⟩)
  exact continuousOn_const.mul hslice

theorem subsetFamilyIntegrand_parameter_continuousOn {U : Set (ParameterSpace m)}
    {f : ParameterSpace m → (ι → ℝ) → ℂ} {σ : ParameterSpace m → ι → ℂ}
    (hf : ContinuousOn (fun p : ParameterSpace m × (ι → ℝ) => f p.1 p.2) (U ×ˢ closedCube))
    (hσ : ContinuousOn σ U) (S : Finset ι) {u : S → ℝ} (hu : u ∈ openCube) :
    ContinuousOn (fun q => subsetFamilyIntegrand S f σ q u) U := by
  have hpow : ContinuousOn (fun q : ParameterSpace m => powerWeight (fun i : S => σ q i - 1) u) U := by
    apply continuousOn_finsetProd
    intro i _hi
    exact ((continuousOn_pi.mp hσ i).sub continuousOn_const).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (mem_openCube.mp hu i).1.ne'))
  exact hpow.mul (delta_parameter_continuousOn hf S
    (faceLift_mem_closedCube S (openCube_subset hu)))

omit [DecidableEq ι] in
theorem powerWeight_lower_re_bound (S : Finset ι) {z : S → ℂ} {a : ℝ} {u : S → ℝ}
    (hu : u ∈ openCube) (hz : ∀ i : S, a ≤ (z i).re) :
    ‖powerWeight z u‖ ≤ ‖powerWeight (fun _ : S => (a : ℂ)) u‖ := by
  simp only [powerWeight, norm_prod]
  apply Finset.prod_le_prod₀ (fun i _hi => norm_nonneg _)
  intro i _hi
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (mem_openCube.mp hu i).1,
    Complex.norm_cpow_eq_rpow_re_of_pos (mem_openCube.mp hu i).1, Complex.ofReal_re]
  exact Real.rpow_le_rpow_of_exponent_ge (mem_openCube.mp hu i).1 (mem_openCube.mp hu i).2 (hz i)

theorem subsetFamilyIntegrand_eq_shifted (S : Finset ι)
    (f : ParameterSpace m → (ι → ℝ) → ℂ) (σ : ParameterSpace m → ι → ℂ)
    (q : ParameterSpace m) {u : S → ℝ} (hu : u ∈ openCube) :
    subsetFamilyIntegrand S f σ q u = powerWeight (fun i : S => σ q i) u *
      gainQuotient Finset.univ (fun v : S → ℝ => delta S (f q) (faceLift S v)) u := by
  have he : shiftedExponents (Finset.univ : Finset S) (fun i : S => σ q i) =
      (fun i : S => σ q i) := by
    funext i
    simp [shiftedExponents]
  have hp := shifted_weight_eq (Finset.univ : Finset S) (fun i : S => σ q i) hu
  rw [he] at hp
  rw [hp, gainQuotient, subsetFamilyIntegrand, mul_assoc,
    mul_div_cancel₀ _ (coordinateProduct_ne_zero (Finset.univ : Finset S) hu)]

theorem subsetFamilyQuotient_bound {U : Set (ParameterSpace m)}
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : ParameterCornerControls U f D C) (S : Finset ι) {q : ParameterSpace m} (hq : q ∈ U)
    {u : S → ℝ} (hu : u ∈ openCube) :
    ‖gainQuotient Finset.univ (fun v : S → ℝ => delta S (f q) (faceLift S v)) u‖ ≤ C S := by
  apply gainQuotient_bound Finset.univ (fun v hv => ?_) hu
  have hg := numerator_delta_bound (h.2 q hq) S (faceLift_mem_closedCube S (openCube_subset hv))
  simpa only [faceLift_product] using hg

/-- A parameter-independent genuine product-power majorant, obtained from
the actual mixed spatial derivative gain. -/
theorem subsetFamilyIntegrand_uniform_bound {U : Set (ParameterSpace m)}
    {f : ParameterSpace m → (ι → ℝ) → ℂ} {σ : ParameterSpace m → ι → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : ParameterCornerControls U f D C) (S : Finset ι) {q : ParameterSpace m} (hq : q ∈ U)
    {a : ℝ} (hσ : ∀ i : S, a ≤ (σ q i).re) {u : S → ℝ} (hu : u ∈ openCube) :
    ‖subsetFamilyIntegrand S f σ q u‖ ≤ subsetDominatingFunction S C a u := by
  rw [subsetFamilyIntegrand_eq_shifted S f σ q hu, norm_mul]
  have hP := powerWeight_lower_re_bound S hu hσ
  have hQ := (subsetFamilyQuotient_bound h S hq hu).trans (le_abs_self (C S))
  calc
    _ ≤ ‖powerWeight (fun _ : S => (a : ℂ)) u‖ *
        ‖gainQuotient Finset.univ (fun v : S → ℝ => delta S (f q) (faceLift S v)) u‖ :=
      mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ ≤ ‖powerWeight (fun _ : S => (a : ℂ)) u‖ * |C S| :=
      mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
    _ = _ := mul_comm _ _

omit [DecidableEq ι] in
theorem subsetDominatingFunction_integrable (S : Finset ι) (C : Finset ι → ℝ) {a : ℝ}
    (ha : -1 < a) : Integrable (subsetDominatingFunction S C a) cubeMeasure := by
  exact (powerWeight_integrable (fun _ : S => by simpa only [Complex.ofReal_re] using ha)).norm.const_mul |C S|

omit [DecidableEq ι] in
theorem subsetUniformBound_nonneg (S : Finset ι) (C : Finset ι → ℝ) (a : ℝ) :
    0 ≤ subsetUniformBound S C a :=
  integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))

/-- This bound concerns the actual lower-dimensional Mellin integral. -/
theorem subsetFamilyRemainder_uniform_bound {U : Set (ParameterSpace m)}
    {f : ParameterSpace m → (ι → ℝ) → ℂ} {σ : ParameterSpace m → ι → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : ParameterCornerControls U f D C) (S : Finset ι) {a : ℝ} (ha : -1 < a)
    {q : ParameterSpace m} (hq : q ∈ U) (hσ : ∀ i : S, a ≤ (σ q i).re) :
    ‖subsetFamilyRemainder S f σ q‖ ≤ subsetUniformBound S C a := by
  apply norm_integral_le_of_norm_le (subsetDominatingFunction_integrable S C ha)
  filter_upwards [ae_mem_openCube] with u hu
  exact subsetFamilyIntegrand_uniform_bound h S hq hσ hu

/-- Genuine finite-parameter continuity of each actual R_S, with neither
integral continuity nor integrability assumed as an input. -/
theorem subsetFamilyRemainder_continuousOn {U : Set (ParameterSpace m)}
    {f : ParameterSpace m → (ι → ℝ) → ℂ} {σ : ParameterSpace m → ι → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : ParameterCornerControls U f D C) (hσ : ContinuousOn σ U) (S : Finset ι)
    {a : ℝ} (ha : -1 < a) (hLower : ∀ q ∈ U, ∀ i : S, a ≤ (σ q i).re) :
    ContinuousOn (subsetFamilyRemainder S f σ) U := by
  apply continuousOn_of_dominated
    (bound := subsetDominatingFunction S C a)
    (μ := (cubeMeasure : Measure (S → ℝ)))
  · intro q hq
    exact (subsetMellinIntegrand_integrable (h.2 q hq) S
      (fun i => ha.trans_le (hLower q hq i))).aestronglyMeasurable
  · intro q hq
    filter_upwards [ae_mem_openCube] with u hu
    exact subsetFamilyIntegrand_uniform_bound h S hq (hLower q hq) hu
  · exact subsetDominatingFunction_integrable S C ha
  · filter_upwards [ae_mem_openCube] with u hu
    exact subsetFamilyIntegrand_parameter_continuousOn h.1 hσ S hu

omit [DecidableEq ι] in
/-- Continuity of sigma at zero supplies a common half-plane neighborhood
for all independent radial coordinates, without an exponent-bound hypothesis. -/
theorem exists_common_parameter_ball [Fintype ι] {σ : ParameterSpace m → ι → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hσ : ContinuousOn σ (Metric.ball 0 ρ)) (hσ0 : σ 0 = 0) :
    ∃ r > 0, r ≤ ρ ∧ ∀ q ∈ Metric.ball (0 : ParameterSpace m) r,
      ∀ i : ι, -(1 / 2 : ℝ) < (σ q i).re := by
  have hσAt : ContinuousAt σ 0 := hσ.continuousAt (Metric.ball_mem_nhds _ hρ)
  have hN : ∀ᶠ q in 𝓝 (0 : ParameterSpace m), σ q ∈ Metric.ball 0 (1 / 2 : ℝ) := by
    apply hσAt.tendsto.eventually
    rw [hσ0]
    exact Metric.ball_mem_nhds _ (by norm_num)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨min ρ ε, lt_min hρ hε, min_le_left _ _, ?_⟩
  intro q hq i
  have hqε := Metric.ball_subset_ball (min_le_right ρ ε) hq
  have hz := hsub hqε
  have hzN : ‖σ q‖ < (1 / 2 : ℝ) := by
    simpa only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] using hz
  have hri : |(σ q i).re| < (1 / 2 : ℝ) :=
    (Complex.abs_re_le_norm _).trans_lt ((norm_le_pi_norm (σ q) i).trans_lt hzN)
  exact (abs_lt.mp hri).1

/-- One actual neighborhood works simultaneously for every finite subset
remainder, including empty S and empty radial/parameter index types. -/
theorem subsetFamilyRemainders_local [Fintype ι] {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {σ : ParameterSpace m → ι → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (h : ParameterCornerControls (Metric.ball 0 ρ) f D C)
    (hσ : ContinuousOn σ (Metric.ball 0 ρ)) (hσ0 : σ 0 = 0) :
    ∃ r > 0, r ≤ ρ ∧ ∀ S : Finset ι,
      ContinuousOn (subsetFamilyRemainder S f σ) (Metric.ball 0 r) ∧
      ∀ q ∈ Metric.ball 0 r, ‖subsetFamilyRemainder S f σ q‖ ≤
        subsetUniformBound S C (-(1 / 2 : ℝ)) := by
  obtain ⟨r, hr, hrρ, hLow⟩ := exists_common_parameter_ball hρ hσ hσ0
  have hsub : Metric.ball (0 : ParameterSpace m) r ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball hrρ
  have hsmall := parameterCornerControls_mono h hsub
  refine ⟨r, hr, hrρ, fun S => ⟨?_, ?_⟩⟩
  · exact subsetFamilyRemainder_continuousOn hsmall (hσ.mono hsub) S (by norm_num)
      (fun q hq i => (hLow q hq i).le)
  · intro q hq
    exact subsetFamilyRemainder_uniform_bound hsmall S (by norm_num) hq (fun i => (hLow q hq i).le)

theorem subsetFamilyRemainder_continuousAt_zero [Fintype ι] {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {σ : ParameterSpace m → ι → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (h : ParameterCornerControls (Metric.ball 0 ρ) f D C)
    (hσ : ContinuousOn σ (Metric.ball 0 ρ)) (hσ0 : σ 0 = 0) (S : Finset ι) :
    ContinuousAt (subsetFamilyRemainder S f σ) 0 := by
  obtain ⟨r, hr, _hrρ, hR⟩ := subsetFamilyRemainders_local hρ h hσ hσ0
  exact (hR S).1.continuousAt (Metric.ball_mem_nhds _ hr)

/-- Actual analytic input for the existing finite-stratum truncation:
R_S is O(1), obtained from DCT and derivative domination. -/
theorem subsetFamilyRemainder_isBigO_one [Fintype ι] {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {σ : ParameterSpace m → ι → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (h : ParameterCornerControls (Metric.ball 0 ρ) f D C)
    (hσ : ContinuousOn σ (Metric.ball 0 ρ)) (hσ0 : σ 0 = 0) (S : Finset ι) :
    subsetFamilyRemainder S f σ =O[𝓝 (0 : ParameterSpace m)] (fun _ => (1 : ℝ)) :=
  (subsetFamilyRemainder_continuousAt_zero hρ h hσ hσ0 S).tendsto.isBigO_one ℝ

theorem subsetFamilyRemainders_CLM_local [Fintype ι] {f : ParameterSpace m → (ι → ℝ) → ℂ}
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (h : ParameterCornerControls (Metric.ball 0 ρ) f D C) :
    ∃ r > 0, r ≤ ρ ∧ ∀ S : Finset ι,
      ContinuousOn (subsetFamilyRemainder S f σ) (Metric.ball 0 r) ∧
      ∀ q ∈ Metric.ball 0 r, ‖subsetFamilyRemainder S f σ q‖ ≤
        subsetUniformBound S C (-(1 / 2 : ℝ)) :=
  subsetFamilyRemainders_local hρ h σ.continuous.continuousOn (map_zero σ)

end YMEYM.FiniteCornerParameters20261005
