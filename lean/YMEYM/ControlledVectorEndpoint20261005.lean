import YMEYM.VectorEndpointFrechet20261005

/-! Actual numerator derivatives produce the quotient hypotheses needed
for dominated joint endpoint differentiation, with independent finite
complex parameters and arbitrary fixed smooth numerator prefactors. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open YMEYM.MellinBoundary20261005 YMEYM.MellinBoundaryParam20261005
open YMEYM.VectorEndpointFrechet20261005

namespace YMEYM.ControlledVectorEndpoint20261005

abbrev ParameterSpace (m : ℕ) := Fin m → ℂ

variable {m : ℕ}

def ControlledVectorEndpointFamily
    (F Fx : ParameterSpace m → ℝ → ℂ)
    (Fq Fqx : ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ) (r C : ℝ) : Prop :=
  (∀ q ∈ Metric.ball (0 : ParameterSpace m) r, ∀ x ∈ Icc (0 : ℝ) 1,
    HasFDerivAt (fun p => F p x) (Fq q x) q) ∧
  (∀ q ∈ Metric.ball (0 : ParameterSpace m) r, ∀ x ∈ Icc (0 : ℝ) 1,
    HasDerivAt (F q) (Fx q x) x) ∧
  (∀ q ∈ Metric.ball (0 : ParameterSpace m) r, ∀ x ∈ Icc (0 : ℝ) 1,
    HasDerivAt (Fq q) (Fqx q x) x) ∧
  (∀ q ∈ Metric.ball (0 : ParameterSpace m) r, ∀ x ∈ Icc (0 : ℝ) 1, ‖Fx q x‖ ≤ C) ∧
  (∀ q ∈ Metric.ball (0 : ParameterSpace m) r, ∀ x ∈ Icc (0 : ℝ) 1, ‖Fqx q x‖ ≤ C)

def vectorEndpointParameterQuotient
    (Fq : ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ) (q : ParameterSpace m) :
    ℝ → ParameterSpace m →L[ℂ] ℂ := dslope (Fq q) 0

def vectorEndpointRemainder (F : ParameterSpace m → ℝ → ℂ) (z : ℂ × ParameterSpace m) : ℂ :=
  endpointRemainder (F z.2) z.1

/-- The removable real divided difference is continuous for general normed
targets, including the complex CLM-valued parameter derivative. -/
theorem dslope_zero_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hd : DifferentiableAt ℝ f 0) :
    ContinuousOn (dslope f 0) (Icc (0 : ℝ) 1) := by
  intro x _hx
  by_cases hx : x = 0
  · subst x
    exact (continuousAt_dslope_same.mpr hd).continuousWithinAt
  · exact (continuousWithinAt_dslope_of_ne hx).mpr (hf x _hx)

/-- The quotient norm bound follows from actual real derivatives and MVT,
even when the target is a space of complex continuous linear maps. -/
theorem dslope_zero_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f fX : ℝ → E} {C : ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (fX x) x)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖fX x‖ ≤ C) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖dslope f 0 x‖ ≤ C := by
  by_cases hn : x = 0
  · subst x
    simpa only [dslope_same, (hf 0 (by norm_num)).deriv] using hb 0 (by norm_num)
  · have hdiff : ‖f x - f 0‖ ≤ C * x := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (f' := fX) (x := 0) (y := x)
        (fun y hy => (hf y hy).hasDerivWithinAt) hb (convex_Icc 0 1) (by norm_num) hx
      simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1] using h
    have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hn)
    have hnorm : x * ‖dslope f 0 x‖ = ‖f x - f 0‖ := by
      simpa only [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.1] using
        congrArg norm (sub_smul_dslope f 0 x)
    nlinarith

theorem vectorEndpointQuotient_hasFDerivAt {F : ParameterSpace m → ℝ → ℂ}
    {Fq : ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ}
    {q : ParameterSpace m} {x : ℝ} (hx : x ≠ 0)
    (hp : HasFDerivAt (fun p => F p x) (Fq q x) q)
    (h0 : HasFDerivAt (fun p => F p 0) (Fq q 0) q) :
    HasFDerivAt (fun p => endpointQuotient (F p) x)
      (vectorEndpointParameterQuotient Fq q x) q := by
  have h := (hp.sub h0).const_smul (x⁻¹ : ℝ)
  simpa only [endpointQuotient, vectorEndpointParameterQuotient, dslope_of_ne _ hx,
    slope_def_module, sub_zero, Pi.smul_apply, Pi.sub_apply] using! h

theorem controlledVectorEndpoint_hasFDerivAt
    {F Fx : ParameterSpace m → ℝ → ℂ}
    {Fq Fqx : ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ}
    {r C : ℝ} {z0 : ℂ × ParameterSpace m} (hr1 : r < 1) (hz0 : z0 ∈ Metric.ball 0 r)
    (h : ControlledVectorEndpointFamily F Fx Fq Fqx r C) :
    HasFDerivAt (vectorEndpointRemainder F)
      (∫ x : ℝ in (0 : ℝ)..1,
        vectorShiftedDerivative (fun q => endpointQuotient (F q))
          (vectorEndpointParameterQuotient Fq) z0 x) z0 := by
  let g : ParameterSpace m → ℝ → ℂ := fun q => endpointQuotient (F q)
  let gQ := vectorEndpointParameterQuotient Fq
  have hg : ∀ q ∈ Metric.ball (0 : ParameterSpace m) r, ContinuousOn (g q) (Icc (0 : ℝ) 1) := by
    intro q hq
    exact endpointQuotient_continuousOn
      (fun x hx => (h.2.1 q hq x hx).continuousAt.continuousWithinAt)
      (h.2.1 q hq 0 (by norm_num)).differentiableAt
  have hQ : ∀ q ∈ Metric.ball (0 : ParameterSpace m) r, ContinuousOn (gQ q) (Icc (0 : ℝ) 1) := by
    intro q hq
    exact dslope_zero_continuousOn
      (fun x hx => (h.2.2.1 q hq x hx).continuousAt.continuousWithinAt)
      (h.2.2.1 q hq 0 (by norm_num)).differentiableAt
  have hp : ∀ q ∈ Metric.ball (0 : ParameterSpace m) r, ∀ x ∈ Ioc (0 : ℝ) 1,
      HasFDerivAt (fun p => g p x) (gQ q x) q := by
    intro q hq x hx
    exact vectorEndpointQuotient_hasFDerivAt hx.1.ne'
      (h.1 q hq x (Ioc_subset_Icc_self hx)) (h.1 q hq 0 (by norm_num))
  have hb : ∀ q ∈ Metric.ball (0 : ParameterSpace m) r, ∀ x ∈ Ioc (0 : ℝ) 1, ‖g q x‖ ≤ C := by
    intro q hq x hx
    exact quotient_bound_of_spatial_derivative (h.2.1 q hq) (h.2.2.2.1 q hq) x (Ioc_subset_Icc_self hx)
  have hQb : ∀ q ∈ Metric.ball (0 : ParameterSpace m) r, ∀ x ∈ Ioc (0 : ℝ) 1, ‖gQ q x‖ ≤ C := by
    intro q hq x hx
    exact dslope_zero_bound (h.2.2.1 q hq) (h.2.2.2.2 q hq) (Ioc_subset_Icc_self hx)
  have hd := vectorShifted_hasFDerivAt hr1 hz0 hg hQ hp hb hQb
  have he : vectorShiftedIntegral g = vectorEndpointRemainder F := by
    funext z
    exact (endpoint_remainder_shift (F z.2) z.1).symm
  rw [he] at hd
  exact hd

def exponentParameterMap (ell : ParameterSpace m →L[ℂ] ℂ) :
    ParameterSpace m →L[ℂ] (ℂ × ParameterSpace m) := ell.prod (ContinuousLinearMap.id ℂ _)

def originRemainderDerivative (F : ParameterSpace m → ℝ → ℂ)
    (Fq : ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (ell : ParameterSpace m →L[ℂ] ℂ) : ParameterSpace m →L[ℂ] ℂ :=
  (∫ x : ℝ in (0 : ℝ)..1,
    vectorShiftedDerivative (fun q => endpointQuotient (F q))
      (vectorEndpointParameterQuotient Fq) 0 x).comp (exponentParameterMap ell)

/-- A genuine joint finite-parameter first derivative at the origin for
the actual subtracted endpoint integral with a linear exponent map. -/
theorem controlledLinearEndpoint_hasFDerivAt_zero
    {F Fx : ParameterSpace m → ℝ → ℂ}
    {Fq Fqx : ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ}
    {r C : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h : ControlledVectorEndpointFamily F Fx Fq Fqx r C) (ell : ParameterSpace m →L[ℂ] ℂ) :
    HasFDerivAt (fun q => endpointRemainder (F q) (ell q))
      (originRemainderDerivative F Fq ell) 0 := by
  have hz : (0 : ℂ × ParameterSpace m) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hd := controlledVectorEndpoint_hasFDerivAt hr1 hz h
  have hmap0 : exponentParameterMap ell (0 : ParameterSpace m) = 0 := map_zero _
  rw [← hmap0] at hd
  have hc := hd.comp 0 (exponentParameterMap ell).hasFDerivAt
  simpa only [Function.comp_def, originRemainderDerivative, vectorEndpointRemainder, exponentParameterMap,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, map_zero] using! hc

end YMEYM.ControlledVectorEndpoint20261005
