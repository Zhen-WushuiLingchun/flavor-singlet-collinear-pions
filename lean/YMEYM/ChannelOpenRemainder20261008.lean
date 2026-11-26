import YMEYM.FinitePairActualCoefficients20261008
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness

/-! Complex polynomial identity on a nonempty relative open subset of a literal
linear channel hyperplane. Rational equalities are cleared with both displayed
denominators nonzero. Actual continuous-channel sewing remains a separate OPEN
input; none of these conditional algebraic implications proves that equality. -/
noncomputable section
namespace YMEYM.ChannelOpenRemainder20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial Filter Set
open scoped Topology BigOperators
open YMEYM.LinearDivisorCriterion255
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualSubtreeClusters20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.FinitePairActualCoefficients20261008

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem polynomial_evaluation_continuous (P : MvPolynomial σ ℂ) :
    Continuous (fun x : σ → ℂ => eval x P) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (AnalyticOnNhd.eval_mvPolynomial P x (Set.mem_univ x)).continuousAt

omit [DecidableEq σ] in
/-- A literal complex polynomial vanishing on a nonempty open set is zero. -/
theorem polynomial_zero_of_nonempty_open (P : MvPolynomial σ ℂ) (U : Set (σ → ℂ))
    (hU : IsOpen U) (hne : U.Nonempty) (hz : ∀ x ∈ U, eval x P = 0) : P = 0 := by
  obtain ⟨x0, hx0⟩ := hne
  have he : (fun x : σ → ℂ => eval x P) =ᶠ[𝓝 x0] 0 :=
    by
      filter_upwards [hU.mem_nhds hx0] with x hx
      exact hz x hx
  have hall := (AnalyticOnNhd.eval_mvPolynomial P).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ x0) he
  apply MvPolynomial.funext
  intro x
  simpa only [map_zero, Pi.zero_apply] using hall (Set.mem_univ x)

/-- The channel hyperplane carries its actual subspace topology. -/
abbrev CutPoint (c : σ → ℂ) := {x : σ → ℂ // eval x (linForm c) = 0}

def cutRetract (c : σ → ℂ) (pivot : σ) (hc : c pivot ≠ 0) : (σ → ℂ) → CutPoint c :=
  fun x => ⟨retrPt c pivot x, eval_retrPt_linForm c pivot hc x⟩

theorem cutRetract_continuous (c : σ → ℂ) (pivot : σ) (hc : c pivot ≠ 0) :
    Continuous (cutRetract c pivot hc) := by
  exact (continuous_pi (fun i => polynomial_evaluation_continuous (retr c pivot i))).subtype_mk _

theorem retrPt_fixed_on_cut (c : σ → ℂ) (pivot : σ) (x : CutPoint c) :
    retrPt c pivot x.val = x.val := by
  funext i
  simp only [retrPt, retr, map_sub]
  split_ifs <;> simp [x.property]

theorem cutRetract_fixed (c : σ → ℂ) (pivot : σ) (hc : c pivot ≠ 0) (x : CutPoint c) :
    cutRetract c pivot hc x.val = x :=
  Subtype.ext (retrPt_fixed_on_cut c pivot x)

/-- Relative openness and nonemptiness pull back to genuine ambient openness.
The pullback is nonempty because the retraction fixes every literal cut point. -/
theorem cutRetract_open_preimage (c : σ → ℂ) (pivot : σ) (hc : c pivot ≠ 0)
    (U : Set (CutPoint c)) (hU : IsOpen U) (hne : U.Nonempty) :
    IsOpen (cutRetract c pivot hc ⁻¹' U) ∧ (cutRetract c pivot hc ⁻¹' U).Nonempty := by
  refine ⟨hU.preimage (cutRetract_continuous c pivot hc), ?_⟩
  obtain ⟨x, hx⟩ := hne
  refine ⟨x.val, ?_⟩
  change cutRetract c pivot hc x.val ∈ U
  rw [cutRetract_fixed]
  exact hx

/-- The exact accepted pivot-psi remainder is zero, from vanishing on an
explicitly nonempty relative open part of the channel. -/
theorem remainder_zero_of_relative_open (c : σ → ℂ) (pivot : σ) (hc : c pivot ≠ 0)
    (P : MvPolynomial σ ℂ) (U : Set (CutPoint c)) (hU : IsOpen U) (hne : U.Nonempty)
    (hz : ∀ x ∈ U, eval x.val P = 0) : psi c pivot P = 0 := by
  have hv := cutRetract_open_preimage c pivot hc U hU hne
  apply polynomial_zero_of_nonempty_open (psi c pivot P) _ hv.1 hv.2
  intro x hx
  rw [eval_psi]
  exact hz (cutRetract c pivot hc x) hx

def rationalDifference (N1 D1 N2 D2 : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  N1 * D2 - N2 * D1

/-- Equality of two displayed rational functions on a nonempty relative open
regular cut domain forces the displayed cross-multiplied difference remainder. -/
theorem rationalDifference_remainder_zero_of_open (c : σ → ℂ) (pivot : σ) (hc : c pivot ≠ 0)
    (N1 D1 N2 D2 : MvPolynomial σ ℂ) (U : Set (CutPoint c))
    (hU : IsOpen U) (hne : U.Nonempty)
    (hreg : ∀ x ∈ U, eval x.val D1 ≠ 0 ∧ eval x.val D2 ≠ 0)
    (heq : ∀ x ∈ U, eval x.val N1 / eval x.val D1 = eval x.val N2 / eval x.val D2) :
    psi c pivot (rationalDifference N1 D1 N2 D2) = 0 := by
  apply remainder_zero_of_relative_open c pivot hc _ U hU hne
  intro x hx
  simp only [rationalDifference, map_sub, map_mul]
  exact sub_eq_zero.mpr ((div_eq_div_iff (hreg x hx).1 (hreg x hx).2).mp (heq x hx))

theorem rationalDifference_divisible_of_open (c : σ → ℂ) (pivot : σ) (hc : c pivot ≠ 0)
    (N1 D1 N2 D2 : MvPolynomial σ ℂ) (U : Set (CutPoint c))
    (hU : IsOpen U) (hne : U.Nonempty)
    (hreg : ∀ x ∈ U, eval x.val D1 ≠ 0 ∧ eval x.val D2 ≠ 0)
    (heq : ∀ x ∈ U, eval x.val N1 / eval x.val D1 = eval x.val N2 / eval x.val D2) :
    linForm c ∣ rationalDifference N1 D1 N2 D2 :=
  (dvd_iff_psi_eq_zero c pivot hc _).mpr
    (rationalDifference_remainder_zero_of_open c pivot hc N1 D1 N2 D2 U hU hne hreg heq)

/-- With one common nonzero denominator the actual cleared difference is N1-N2. -/
theorem sameDenominator_remainder_zero_of_open (c : σ → ℂ) (pivot : σ) (hc : c pivot ≠ 0)
    (N1 N2 D : MvPolynomial σ ℂ) (U : Set (CutPoint c))
    (hU : IsOpen U) (hne : U.Nonempty) (hreg : ∀ x ∈ U, eval x.val D ≠ 0)
    (heq : ∀ x ∈ U, eval x.val N1 / eval x.val D = eval x.val N2 / eval x.val D) :
    psi c pivot (N1 - N2) = 0 := by
  apply remainder_zero_of_relative_open c pivot hc _ U hU hne
  intro x hx
  simp only [map_sub, sub_eq_zero]
  exact (div_left_inj' (hreg x hx)).mp (heq x hx)

/-- A cut denominator with no channel factor has a genuinely nonempty regular
cut domain; zero-dimensional ambient endpoints are covered whenever a pivot exists. -/
theorem regular_cut_open_nonempty (c : σ → ℂ) (pivot : σ) (hc : c pivot ≠ 0)
    (D : MvPolynomial σ ℂ) (hD : ¬ linForm c ∣ D) :
    IsOpen {x : CutPoint c | eval x.val D ≠ 0} ∧ {x : CutPoint c | eval x.val D ≠ 0}.Nonempty := by
  refine ⟨isOpen_ne_fun ((polynomial_evaluation_continuous D).comp continuous_subtype_val)
    continuous_const, ?_⟩
  have hnot : ¬ ∀ x : σ → ℂ, eval x (linForm c) = 0 → eval x D = 0 :=
    fun h => hD (linForm_dvd_of_vanish c pivot hc D h)
  push Not at hnot
  obtain ⟨x, hx, hdx⟩ := hnot
  exact ⟨⟨x, hx⟩, hdx⟩


/-- The full actual free denominator with exactly this one channel removed. -/
def freeChannelComplement {m : ℕ} (I : ProperCluster m) : FreePolynomial m :=
  ∏ J ∈ (Finset.univ : Finset (ProperCluster m)).erase I, freeClusterSigma J

theorem freeDenominator_channel_factorization {m : ℕ} (I : ProperCluster m) :
    freeDenominator m = freeClusterSigma I * freeChannelComplement I :=
  (Finset.mul_prod_erase Finset.univ freeClusterSigma (Finset.mem_univ I)).symm

/-- The actual squarefree denominator proves the remaining factors have no cut factor. -/
theorem freeChannelComplement_not_dvd {m : ℕ} (I : ProperCluster m) :
    ¬ freeClusterSigma I ∣ freeChannelComplement I := by
  rintro ⟨R, hR⟩
  apply freeClusterSigma_sq_not_dvd I
  rw [freeDenominator_channel_factorization I, hR, pow_two]
  exact ⟨R, by ring⟩

/-- This explicit relative regular domain is proved open and nonempty in the
sole total-pair-zero free ring. Additional physical constraints are not imposed. -/
theorem freeChannel_regular_domain {m : ℕ} (I : ProperCluster m) :
    IsOpen {x : CutPoint (freeClusterIndicator I) | eval x.val (freeChannelComplement I) ≠ 0} ∧
      {x : CutPoint (freeClusterIndicator I) | eval x.val (freeChannelComplement I) ≠ 0}.Nonempty :=
  regular_cut_open_nonempty (freeClusterIndicator I) (freeClusterAnchor I)
    (by rw [freeClusterIndicator_anchor]; exact one_ne_zero) _ (freeChannelComplement_not_dvd I)

/-- Explicit algebraic channel fraction of the accepted actual coefficient.
Its identification with an analytic upper residue requires separate sewing. -/
def actualChannelFraction {m : ℕ} (w : Fin 3) (Q : Equiv.Perm (CommonPoint m))
    (I : ProperCluster m) (q : FreeParameter m) : ℂ :=
  eval q (freeClearedCoefficient w Q) / eval q (freeChannelComplement I)

/-- OPEN local rational equality is converted to the precise actual numerator
remainder; the theorem does not assert that the local equality holds. -/
theorem actualChannel_sameDenominator_remainder_of_open {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m) (R : FreePolynomial m)
    (U : Set (CutPoint (freeClusterIndicator I))) (hU : IsOpen U) (hne : U.Nonempty)
    (hreg : ∀ x ∈ U, eval x.val (freeChannelComplement I) ≠ 0)
    (heq : ∀ x ∈ U, actualChannelFraction w Q I x.val =
      eval x.val R / eval x.val (freeChannelComplement I)) :
    freeClusterRemainder I (freeClearedCoefficient w Q - R) = 0 :=
  sameDenominator_remainder_zero_of_open (freeClusterIndicator I) (freeClusterAnchor I)
    (by rw [freeClusterIndicator_anchor]; exact one_ne_zero) _ _ _ U hU hne hreg heq

/-- A reference coefficient may use a different explicit denominator E.
This is exactly the cross-multiplied actual difference, with no BG target hidden. -/
theorem actualChannel_crossDifference_remainder_of_open {m : ℕ} (w : Fin 3)
    (Q : Equiv.Perm (CommonPoint m)) (I : ProperCluster m) (R E : FreePolynomial m)
    (U : Set (CutPoint (freeClusterIndicator I))) (hU : IsOpen U) (hne : U.Nonempty)
    (hreg : ∀ x ∈ U, eval x.val (freeChannelComplement I) ≠ 0 ∧ eval x.val E ≠ 0)
    (heq : ∀ x ∈ U, actualChannelFraction w Q I x.val = eval x.val R / eval x.val E) :
    freeClusterRemainder I
      (freeClearedCoefficient w Q * E - R * freeChannelComplement I) = 0 :=
  rationalDifference_remainder_zero_of_open (freeClusterIndicator I) (freeClusterAnchor I)
    (by rw [freeClusterIndicator_anchor]; exact one_ne_zero) _ _ _ _ U hU hne hreg heq

end YMEYM.ChannelOpenRemainder20261008
