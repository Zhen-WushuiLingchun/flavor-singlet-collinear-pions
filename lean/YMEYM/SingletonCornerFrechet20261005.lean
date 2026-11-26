import YMEYM.ControlledVectorEndpoint20261005
import YMEYM.FiniteCornerPoles20261005

/-! The actual singleton finite-corner remainder is a scalar endpoint
integral after a genuine restricted-Lebesgue finite Pi equivalence. -/

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped BigOperators Topology
open YMEYM.MellinBoundary20261005
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.FiniteCornerPoles20261005 YMEYM.ControlledVectorEndpoint20261005

namespace YMEYM.SingletonCornerFrechet20261005

variable {ι : Type*} [DecidableEq ι] {m : ℕ}

def axisPoint (v : ι) (x : ℝ) : ι → ℝ := Function.update (fun _ => 0) v x

def axisFamily (v : ι) (f : ParameterSpace m → (ι → ℝ) → ℂ) : ParameterSpace m → ℝ → ℂ :=
  fun q x => f q (axisPoint v x)

@[instance_reducible]
def singletonUnique (v : ι) : Unique ({v} : Finset ι) where
  default := ⟨v, Finset.mem_singleton_self v⟩
  uniq i := Subtype.ext (Finset.mem_singleton.mp i.property)

def singletonCoordinateEquiv (v : ι) : (({v} : Finset ι) → ℝ) ≃ᵐ ℝ := by
  letI := singletonUnique v
  exact MeasurableEquiv.funUnique ↥({v} : Finset ι) ℝ

omit [DecidableEq ι] in
theorem singletonCoordinateEquiv_symm_apply (v : ι) (x : ℝ) (i : ({v} : Finset ι)) :
    (singletonCoordinateEquiv v).symm x i = x := rfl

omit [DecidableEq ι] in
/-- Actual restricted-Lebesgue Pi transport from the singleton coordinate
space to the unit interval. The two finite enumerations are explicitly equal. -/
theorem singletonCoordinateEquiv_measurePreserving (v : ι) :
    MeasurePreserving (singletonCoordinateEquiv v)
      (cubeMeasure : Measure (({v} : Finset ι) → ℝ)) unitIntervalMeasure := by
  let _ : Unique ({v} : Finset ι) := singletonUnique v
  have hm := measurePreserving_funUnique unitIntervalMeasure ↥({v} : Finset ι)
  have he : (Unique.fintype : Fintype ({v} : Finset ι)) = Finset.Subtype.fintype ({v} : Finset ι) :=
    Subsingleton.elim _ _
  rw [he] at hm
  simpa only [singletonCoordinateEquiv, cubeMeasure] using! hm

theorem axisPoint_zero (v : ι) : axisPoint v 0 = fun _ : ι => (0 : ℝ) := by
  funext i
  simp [axisPoint, Function.update]

theorem faceLift_singletonCoordinateEquiv (v : ι) (x : ℝ) :
    faceLift ({v} : Finset ι) ((singletonCoordinateEquiv v).symm x) = axisPoint v x := by
  funext i
  by_cases hi : i = v
  · subst i
    simp [faceLift, singletonCoordinateEquiv_symm_apply, axisPoint]
  · simp [faceLift, hi, axisPoint]

theorem delta_singleton_axisPoint (v : ι) (f : (ι → ℝ) → ℂ) (x : ℝ) :
    delta ({v} : Finset ι) f (axisPoint v x) = f (axisPoint v x) - f (axisPoint v 0) := by
  rw [show ({v} : Finset ι) = insert v ∅ from by simp,
    delta_insert (by simp : v ∉ (∅ : Finset ι)), delta_empty, delta_empty]
  congr 1
  simp only [axisPoint, Function.update_idem]

omit [DecidableEq ι] in
theorem powerWeight_singletonCoordinateEquiv (v : ι) (σ : ι → ℂ) (x : ℝ) :
    powerWeight (fun i : ({v} : Finset ι) => σ i - 1) ((singletonCoordinateEquiv v).symm x) =
      (x : ℂ) ^ (σ v - 1) := by
  have hp : powerWeight (fun i : ({v} : Finset ι) => σ i - 1) ((singletonCoordinateEquiv v).symm x) =
      ∏ _i : ({v} : Finset ι), (x : ℂ) ^ (σ v - 1) := by
    apply Finset.prod_congr rfl
    intro i _hi
    rw [singletonCoordinateEquiv_symm_apply]
    change (x : ℂ) ^ (σ i.val - 1) = (x : ℂ) ^ (σ v - 1)
    rw [Finset.mem_singleton.mp i.property]
  rw [hp]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton, pow_one]

/-- A true measure-preserving integral dictionary, with no convergence or
integral identity supplied as a hypothesis. Convergent applications use the
actual derivative-derived endpoint bounds in the companion module. -/
theorem singletonMellinIntegral_eq_endpointRemainder (v : ι) (f : (ι → ℝ) → ℂ) (σ : ι → ℂ) :
    subsetMellinIntegral ({v} : Finset ι) f σ =
      endpointRemainder (fun x => f (axisPoint v x)) (σ v) := by
  unfold subsetMellinIntegral
  rw [← (singletonCoordinateEquiv_measurePreserving v).symm.integral_comp']
  simp_rw [powerWeight_singletonCoordinateEquiv, faceLift_singletonCoordinateEquiv, delta_singleton_axisPoint]
  exact (intervalIntegral.integral_of_le zero_le_one).symm

def coordinateExponentMap (v : ι) (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) :
    ParameterSpace m →L[ℂ] ℂ := (ContinuousLinearMap.proj v).comp σ

/-- The actual all-corner singleton R_{v} has a joint complex Frechet
derivative at q=0, obtained from the actual numerator parameter/spatial
derivatives. Fixed prefactors need not be constant at q=0. -/
theorem singletonRemainder_hasFDerivAt_zero
    (v : ι) {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {Fx : ParameterSpace m → ℝ → ℂ}
    {Fq Fqx : ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ}
    {r C : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h : ControlledVectorEndpointFamily (axisFamily v f) Fx Fq Fqx r C)
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) :
    HasFDerivAt (fun q => subsetMellinIntegral ({v} : Finset ι) (f q) (σ q))
      (originRemainderDerivative (axisFamily v f) Fq (coordinateExponentMap v σ)) 0 := by
  have he : (fun q => subsetMellinIntegral ({v} : Finset ι) (f q) (σ q)) =
      (fun q => endpointRemainder (axisFamily v f q) (coordinateExponentMap v σ q)) := by
    funext q
    rw [singletonMellinIntegral_eq_endpointRemainder]
    rfl
  rw [he]
  exact controlledLinearEndpoint_hasFDerivAt_zero hr hr1 h (coordinateExponentMap v σ)

/-- A genuine first Peano jet for the actual singleton remainder. Its
constant and derivative terms are retained for arbitrary smooth prefactors. -/
theorem singletonRemainder_firstJet
    (v : ι) {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {Fx : ParameterSpace m → ℝ → ℂ}
    {Fq Fqx : ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ}
    {r C : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h : ControlledVectorEndpointFamily (axisFamily v f) Fx Fq Fqx r C)
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) :
    (fun q => subsetMellinIntegral ({v} : Finset ι) (f q) (σ q) -
      subsetMellinIntegral ({v} : Finset ι) (f 0) (σ 0) -
        originRemainderDerivative (axisFamily v f) Fq (coordinateExponentMap v σ) q)
      =o[𝓝 (0 : ParameterSpace m)] (fun q => ‖q‖) := by
  have hd := singletonRemainder_hasFDerivAt_zero v hr hr1 h σ
  simpa only [sub_zero] using! hd.isLittleO.norm_right

end YMEYM.SingletonCornerFrechet20261005
