import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic

/-! A nonempty real open set is a uniqueness set for complex multivariate
polynomials. The proof first extends the restricted function by REAL analytic
uniqueness, then uses the infinite real subset of each complex coordinate.
It never treats the real open set as a complex open set. -/
noncomputable section
namespace YMEYM.RealSlicePolynomialExtension20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open MvPolynomial Set Filter
open scoped Topology

theorem real_restriction_analytic {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) :
    AnalyticOnNhd ℝ (fun x : σ → ℝ => eval (fun i => (x i : ℂ)) P) Set.univ := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply] using
    AnalyticOnNhd.eval_continuousLinearMap' (𝕜 := ℝ)
      (fun i : σ => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)) P

theorem polynomial_zero_of_real_evaluations {σ : Type*}
    (P : MvPolynomial σ ℂ)
    (h : ∀ x : σ → ℝ, eval (fun i => (x i : ℂ)) P = 0) : P = 0 := by
  classical
  apply MvPolynomial.funext_set (fun _ : σ => Set.range Complex.ofReal)
    (fun _ => by simpa only [Set.image_univ] using
      Set.infinite_univ.image Complex.ofReal_injective.injOn)
  intro x hx
  have hr : ∀ i : σ, ∃ r : ℝ, (r : ℂ) = x i := fun i => hx i (Set.mem_univ i)
  choose r hr using hr
  have he : (fun i => (r i : ℂ)) = x := funext hr
  simpa only [he, map_zero] using h r

/-- Only openness in `σ → ℝ` is assumed; the resulting identity is in the
complex polynomial ring, with no positivity left in the conclusion. -/
theorem polynomial_zero_of_nonempty_real_open {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (U : Set (σ → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hz : ∀ x ∈ U, eval (fun i => (x i : ℂ)) P = 0) : P = 0 := by
  obtain ⟨x0, hx0⟩ := hne
  have hev : (fun x : σ → ℝ => eval (fun i => (x i : ℂ)) P) =ᶠ[𝓝 x0] 0 := by
    filter_upwards [hU.mem_nhds hx0] with x hx
    exact hz x hx
  have hall := (real_restriction_analytic P).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ x0) hev
  exact polynomial_zero_of_real_evaluations P (fun x => hall (Set.mem_univ x))

theorem polynomial_eq_of_nonempty_real_open {σ : Type*} [Fintype σ]
    (P Q : MvPolynomial σ ℂ) (U : Set (σ → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (he : ∀ x ∈ U, eval (fun i => (x i : ℂ)) P = eval (fun i => (x i : ℂ)) Q) : P = Q := by
  apply sub_eq_zero.mp
  exact polynomial_zero_of_nonempty_real_open (P-Q) U hU hne
    (fun x hx => by rw [map_sub, he x hx, sub_self])

end YMEYM.RealSlicePolynomialExtension20261008
end
