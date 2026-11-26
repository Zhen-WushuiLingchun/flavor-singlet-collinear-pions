import YMEYM.FinitePeanoAssembly20261005
import YMEYM.SingletonCornerFrechet20261005

/-! Joint second-order Peano expansion of the actual finite-corner Mellin
renormalization. The single additional jet input is for the true endpoint
value f(q,0). All nonempty-subset analytic information is derived from the
actual numerator controls in previously checked modules. -/

noncomputable section
open Set Filter Asymptotics
open scoped BigOperators Topology
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.FiniteCornerPoles20261005 YMEYM.FiniteCornerParameters20261005
open YMEYM.FiniteCornerParameterBounds20261005 YMEYM.FinitePeanoAssembly20261005
open YMEYM.ControlledVectorEndpoint20261005 (ControlledVectorEndpointFamily originRemainderDerivative)
open YMEYM.SingletonCornerFrechet20261005 (axisFamily coordinateExponentMap singletonRemainder_firstJet)

namespace YMEYM.FiniteCornerPeano20261005

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def actualSingletonDerivative
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ) (v : ι) :
    ParameterSpace m →L[ℂ] ℂ :=
  originRemainderDerivative (axisFamily v f) (Fq v) (coordinateExponentMap v σ)

def actualCornerPeanoPolynomial
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ)) (q : ParameterSpace m) : ℂ :=
  finitePeanoPolynomial σ (fun S => subsetFamilyRemainder S f σ) L B
    (actualSingletonDerivative σ f Fq) q

/-- The coefficients are genuine actual Mellin origin values and actual
Bochner-integral singleton derivatives. Mixed two-active constants are
retained even when a fixed PT prefactor makes them nonzero. -/
theorem actualCornerPeanoPolynomial_eq
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ)) (q : ParameterSpace m) :
    actualCornerPeanoPolynomial σ f Fq L B q =
      f 0 (fun _ => 0) + L q + B q q +
        (∑ v : ι, σ q v * (subsetMellinIntegral {v} (f 0) (σ 0) +
          actualSingletonDerivative σ f Fq v q)) +
        ∑ S ∈ Finset.univ.powersetCard 2,
          (∏ i ∈ S, σ q i) * subsetMellinIntegral S (f 0) (σ 0) := by
  simp only [actualCornerPeanoPolynomial, finitePeanoPolynomial, subsetFamilyRemainder,
    subsetMellinIntegral_empty]

/-- The whole finite sum of three-or-more-active strata is genuinely
cubic in the independent complex parameter norm. -/
theorem highSubsetMellinSum_isBigO_cubic
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hcorner : ParameterCornerControls (Metric.ball 0 ρ) f D C) :
    (fun q => ∑ S ∈ (Finset.univ : Finset ι).powerset.filter (fun S => 3 ≤ S.card),
      (∏ i ∈ S, σ q i) * subsetMellinIntegral S (f q) (σ q))
      =O[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 3) := by
  have hs := IsBigO.sum
    (s := (Finset.univ : Finset ι).powerset.filter (fun S => 3 ≤ S.card))
    (fun S hS => subsetCLMSummand_isBigO_cubic σ hρ hcorner S (Finset.mem_filter.mp hS).2)
  convert hs using 1
  funext q
  simp only [Finset.sum_apply, subsetFamilyRemainder]

/-- Actual joint second-order Peano assembly. The endpoint-value second
jet is the only jet assumed. Corner controls and axis controls are separate
actual-numerator hypotheses for the same f; neither is silently inferred
from the other. No integral continuity or integral derivative is assumed. -/
theorem finiteCornerRenormalized_jointSecondJet
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {K : ι → ℝ} {Fx : ι → ParameterSpace m → ℝ → ℂ}
    {Fq Fqx : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hcorner : ParameterCornerControls (Metric.ball 0 ρ) f D C)
    (haxis : ∀ v : ι, ControlledVectorEndpointFamily (axisFamily v f) (Fx v) (Fq v) (Fqx v) ρ (K v))
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (hendpoint : (fun q => f q (fun _ => 0) - (f 0 (fun _ => 0) + L q + B q q))
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2)) :
    (fun q => finiteCornerRenormalized (f q) (σ q) - actualCornerPeanoPolynomial σ f Fq L B q)
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2) := by
  apply finitePeanoAssembly σ (fun S => subsetFamilyRemainder S f σ) L B
    (actualSingletonDerivative σ f Fq)
  · simpa only [subsetFamilyRemainder, subsetMellinIntegral_empty] using hendpoint
  · intro v
    simpa only [subsetFamilyRemainder, actualSingletonDerivative] using!
      singletonRemainder_firstJet v hρ hρ1 (haxis v) σ
  · intro S _hS
    exact subsetFamilyRemainder_continuousAt_zero hρ hcorner
      σ.continuous.continuousOn (map_zero σ) S
  · intro S hS
    exact subsetCLMSummand_isBigO_cubic σ hρ hcorner S hS

/-- If the actual endpoint value is locally constant, its second jet has
zero linear and bilinear coefficients without an extra Taylor hypothesis. -/
theorem finiteCornerRenormalized_constantEndpoint_jointSecondJet
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {K : ι → ℝ} {Fx : ι → ParameterSpace m → ℝ → ℂ}
    {Fq Fqx : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hcorner : ParameterCornerControls (Metric.ball 0 ρ) f D C)
    (haxis : ∀ v : ι, ControlledVectorEndpointFamily (axisFamily v f) (Fx v) (Fq v) (Fqx v) ρ (K v))
    (hendpoint : ∀ᶠ q in 𝓝 (0 : ParameterSpace m), f q (fun _ => 0) = f 0 (fun _ => 0)) :
    (fun q => finiteCornerRenormalized (f q) (σ q) - actualCornerPeanoPolynomial σ f Fq 0 0 q)
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2) := by
  apply finiteCornerRenormalized_jointSecondJet σ hρ hρ1 hcorner haxis 0 0
  have he : (fun q => f q (fun _ => 0) - (f 0 (fun _ => 0) +
      (0 : ParameterSpace m →L[ℂ] ℂ) q +
      (0 : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ)) q q))
        =ᶠ[𝓝 (0 : ParameterSpace m)] (fun _ => (0 : ℂ)) := by
    filter_upwards [hendpoint] with q hq
    simp only [hq, zero_apply, add_zero, sub_self]
  exact (isLittleO_zero _ _).congr' he.symm EventuallyEq.rfl

def positiveExponentCone (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) : Set (ParameterSpace m) :=
  {q | ∀ i : ι, 0 < (σ q i).re}

/-- On the true positive convergence cone this is the same Peano jet of
the original product-Lebesgue Mellin integral multiplied by all exponents.
This within-cone statement does not assert that the cone is nonempty. -/
theorem finiteCornerIntegral_jointSecondJet
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {K : ι → ℝ} {Fx : ι → ParameterSpace m → ℝ → ℂ}
    {Fq Fqx : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hcorner : ParameterCornerControls (Metric.ball 0 ρ) f D C)
    (haxis : ∀ v : ι, ControlledVectorEndpointFamily (axisFamily v f) (Fx v) (Fq v) (Fqx v) ρ (K v))
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (hendpoint : (fun q => f q (fun _ => 0) - (f 0 (fun _ => 0) + L q + B q q))
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2)) :
    (fun q => (∏ i : ι, σ q i) * finiteCornerIntegral (f q) (σ q) -
      actualCornerPeanoPolynomial σ f Fq L B q)
      =o[𝓝[positiveExponentCone σ] (0 : ParameterSpace m)] (fun q => ‖q‖ ^ 2) := by
  have hj := (finiteCornerRenormalized_jointSecondJet σ hρ hρ1 hcorner haxis L B hendpoint).mono
    (nhdsWithin_le_nhds (s := positiveExponentCone σ))
  have he : (fun q => (∏ i : ι, σ q i) * finiteCornerIntegral (f q) (σ q) -
      actualCornerPeanoPolynomial σ f Fq L B q) =ᶠ[𝓝[positiveExponentCone σ] (0 : ParameterSpace m)]
      (fun q => finiteCornerRenormalized (f q) (σ q) - actualCornerPeanoPolynomial σ f Fq L B q) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ParameterSpace m) hρ),
      self_mem_nhdsWithin] with q hq hpos
    rw [finiteCornerRenormalized_eq_integral (hcorner.2 q hq) hpos]
  exact hj.congr' he.symm EventuallyEq.rfl

end YMEYM.FiniteCornerPeano20261005
