import YMEYM.ActualPeriodPoleRemoval20261008
import YMEYM.FinitePairQuotient20261008
import YMEYM.LowerCompatibleChannels20261008

/-! Polynomial pullbacks of the literal original lower pair tables, retaining the
true full proper-channel denominators and the complete convolution through weight
two. No reference amplitude is used, and no positivity is needed for the rational
coefficient dictionary itself. -/
noncomputable section
namespace YMEYM.ActualLowerPolynomialPullback20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008 YMEYM.ActualPeriodPoleRemoval20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.LowerPairTables20261008
open YMEYM.LowerCompatibleChannels20261008

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ]

/-- Actual coordinate polynomials of a finite complex continuous linear map. -/
def parameterGenerator (A : (σ → ℂ) →L[ℂ] (τ → ℂ)) (j : τ) : MvPolynomial σ ℂ :=
  ∑ i : σ, C (A (Pi.single i 1) j) * X i

theorem eval_parameterGenerator (A : (σ → ℂ) →L[ℂ] (τ → ℂ)) (j : τ)
    (q : σ → ℂ) : eval q (parameterGenerator A j) = A q j := by
  have hd : q = ∑ i : σ, q i • (Pi.single i (1 : ℂ) : σ → ℂ) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hd]
  simp [parameterGenerator, map_sum, map_smul, Finset.sum_apply, mul_comm]

/-- Contravariant polynomial algebra map, defined from the actual linear map. -/
def parameterPolynomialPullback (A : (σ → ℂ) →L[ℂ] (τ → ℂ)) :
    MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ := aeval (parameterGenerator A)

theorem eval_parameterPolynomialPullback (A : (σ → ℂ) →L[ℂ] (τ → ℂ))
    (P : MvPolynomial τ ℂ) (q : σ → ℂ) :
    eval q (parameterPolynomialPullback A P) = eval (A q) P := by
  apply MvPolynomial.induction_on P
  · intro c
    simp [parameterPolynomialPullback]
  · intro P Q hP hQ
    simp only [map_add, hP, hQ]
  · intro P j hP
    simp only [map_mul]
    rw [hP]
    rw [parameterPolynomialPullback, aeval_X, eval_parameterGenerator, eval_X]

def externalPolynomialMap {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    PairPolynomial (e - 1) →ₐ[ℂ] FreePolynomial (e + h - 1) :=
  parameterPolynomialPullback ((externalTableMap he hh k).comp (totalZeroTableMap (e+h-1)))

def internalPolynomialMap {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1)) :
    PairPolynomial (h - 1) →ₐ[ℂ] FreePolynomial (e + h - 1) :=
  parameterPolynomialPullback ((internalTableMap he hh k).comp (totalZeroTableMap (e+h-1)))

theorem externalPolynomialMap_eval {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (P : PairPolynomial (e-1)) (q : FreeParameter (e+h-1)) :
    eval q (externalPolynomialMap he hh k P) =
      eval (externalTableMap he hh k (totalZeroTableMap (e+h-1) q)) P :=
  eval_parameterPolynomialPullback _ _ _

theorem internalPolynomialMap_eval {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e + 1)) (P : PairPolynomial (h-1)) (q : FreeParameter (e+h-1)) :
    eval q (internalPolynomialMap he hh k P) =
      eval (internalTableMap he hh k (totalZeroTableMap (e+h-1) q)) P :=
  eval_parameterPolynomialPullback _ _ _

/-- Precisely the product of the two accepted actual lower common denominators. -/
def lowerDenominator {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) :
    FreePolynomial (e+h-1) :=
  externalPolynomialMap he hh k (commonDenominator (e-1)) *
    internalPolynomialMap he hh k (commonDenominator (h-1))

def lowerClearedConvolution {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (w : Fin 3) (QE : Equiv.Perm (CommonPoint (e-1)))
    (QT : Equiv.Perm (CommonPoint (h-1))) : FreePolynomial (e+h-1) :=
  match w.val with
  | 0 => externalPolynomialMap he hh k (clearedCoefficient 0 QE) *
      internalPolynomialMap he hh k (clearedCoefficient 0 QT)
  | 1 => externalPolynomialMap he hh k (clearedCoefficient 0 QE) *
      internalPolynomialMap he hh k (clearedCoefficient 1 QT) +
      externalPolynomialMap he hh k (clearedCoefficient 1 QE) *
        internalPolynomialMap he hh k (clearedCoefficient 0 QT)
  | _ => externalPolynomialMap he hh k (clearedCoefficient 0 QE) *
      internalPolynomialMap he hh k (clearedCoefficient 2 QT) +
      externalPolynomialMap he hh k (clearedCoefficient 1 QE) *
        internalPolynomialMap he hh k (clearedCoefficient 1 QT) +
      externalPolynomialMap he hh k (clearedCoefficient 2 QE) *
        internalPolynomialMap he hh k (clearedCoefficient 0 QT)

/-- The actual original-period coefficients, with the first-order cross term kept. -/
def lowerActualConvolution {e h : ℕ} (w : Fin 3) (sE : CommonParameter (e-1))
    (sT : CommonParameter (h-1)) (QE : Equiv.Perm (CommonPoint (e-1)))
    (QT : Equiv.Perm (CommonPoint (h-1))) : ℂ :=
  match w.val with
  | 0 => actualC0 sE QE * actualC0 sT QT
  | 1 => actualC0 sE QE * actualC1 sT QT + actualC1 sE QE * actualC0 sT QT
  | _ => actualC0 sE QE * actualC2 sT QT + actualC1 sE QE * actualC1 sT QT +
      actualC2 sE QE * actualC0 sT QT

theorem lowerDenominator_eval {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : FreeParameter (e+h-1)) :
    eval q (lowerDenominator he hh k) =
      eval (externalTableMap he hh k (totalZeroTableMap (e+h-1) q)) (commonDenominator (e-1)) *
        eval (internalTableMap he hh k (totalZeroTableMap (e+h-1) q)) (commonDenominator (h-1)) := by
  rw [lowerDenominator, map_mul, externalPolynomialMap_eval, internalPolynomialMap_eval]

/-- No cone hypothesis: the frozen global rational dictionary supplies actual C0,C1,C2. -/
theorem lowerActualConvolution_quotient {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (w : Fin 3) (QE : Equiv.Perm (CommonPoint (e-1)))
    (QT : Equiv.Perm (CommonPoint (h-1))) (q : FreeParameter (e+h-1))
    (hE : eval (externalTableMap he hh k (totalZeroTableMap (e+h-1) q))
      (commonDenominator (e-1)) ≠ 0)
    (hT : eval (internalTableMap he hh k (totalZeroTableMap (e+h-1) q))
      (commonDenominator (h-1)) ≠ 0) :
    lowerActualConvolution w (externalTableMap he hh k (totalZeroTableMap (e+h-1) q))
      (internalTableMap he hh k (totalZeroTableMap (e+h-1) q)) QE QT =
      eval q (lowerClearedConvolution he hh k w QE QT) / eval q (lowerDenominator he hh k) := by
  fin_cases w <;> simp [lowerActualConvolution, lowerClearedConvolution,
    clearedCoefficient, map_mul, map_add, externalPolynomialMap_eval, internalPolynomialMap_eval,
    lowerDenominator_eval]
  · rw [actualC0_commonDenominator QE _ hE, actualC0_commonDenominator QT _ hT]
    ring
  · rw [actualC0_commonDenominator QE _ hE, actualC1_commonDenominator QE _ hE,
      actualC0_commonDenominator QT _ hT, actualC1_commonDenominator QT _ hT]
    ring
  · rw [actualC0_commonDenominator QE _ hE, actualC1_commonDenominator QE _ hE,
      actualC2_commonDenominator QE _ hE, actualC0_commonDenominator QT _ hT,
      actualC1_commonDenominator QT _ hT, actualC2_commonDenominator QT _ hT]
    ring

/-- Named original cluster polynomial equals the accepted literal finite pair sum. -/
theorem clusterSigma_eval_eq_clusterExponent {m : ℕ} (J : ProperCluster m)
    (q : CommonParameter m) : eval q (clusterSigma J) = clusterExponent q J :=
  clusterSigma_eval J q

theorem lowerCommonDenominators_regular_on_cut {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (k : Fin (e+1)) (s : CommonParameter (e+h-1)) (hcut : fixedSigma he hh k s = 0)
    (hreg : ∀ J : ProperCluster (e+h-1), J ≠ fixedProperCluster he hh k →
      eval s (clusterSigma J) ≠ 0) :
    eval (externalTableMap he hh k s) (commonDenominator (e-1)) ≠ 0 ∧
      eval (internalTableMap he hh k s) (commonDenominator (h-1)) ≠ 0 := by
  classical
  constructor
  · rw [commonDenominator, map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro J _
    rw [clusterSigma_eval_eq_clusterExponent, external_cluster_on_cut he hh k s J hcut,
      ← clusterSigma_eval_eq_clusterExponent]
    exact hreg _ (externalClusterLift_compatible he hh k J).2
  · rw [commonDenominator, map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro J _
    rw [clusterSigma_eval_eq_clusterExponent, internal_cluster_exponent,
      ← clusterSigma_eval_eq_clusterExponent]
    exact hreg _ (internalClusterLift_compatible he hh k J).2

end YMEYM.ActualLowerPolynomialPullback20261008
end