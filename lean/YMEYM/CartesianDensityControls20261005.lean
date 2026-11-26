import YMEYM.HamiltonPathDensity20261005
import YMEYM.PositiveKobaNielsenControls20261005
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! The actual all-pair interval units and normalized signed PT numerator
instantiate both previously proved controls. This dictionary has independent
complex parameters per finite pair. Physical linear momentum substitution
and the remaining global KN normalizer exponent are separate obligations. -/

namespace YMEYM.CartesianDensityControls20261005

set_option autoImplicit false
noncomputable section
open Set
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005
open YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005
open YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.HamiltonPathDensity20261005
open YMEYM.PositiveKobaNielsenControls20261005
open YMEYM.FiniteCornerDifference20261005
open YMEYM.FiniteCornerParameters20261005
open YMEYM.SmoothCornerControls20261005
open YMEYM.SmoothAxisControls20261005
open YMEYM.SingletonCornerFrechet20261005
open YMEYM.ControlledVectorEndpoint20261005 (ControlledVectorEndpointFamily)
open scoped BigOperators

abbrev PairIndex (S : GapShape) := {ab : PointIndex S × PointIndex S // ab.1 < ab.2}

def pairEnumeration (S : GapShape) : Fin (Fintype.card (PairIndex S)) ≃ PairIndex S :=
  (Fintype.equivFin (PairIndex S)).symm

def allPairUnits (S : GapShape) (hS : 0 < S.size)
    (a : Fin (Fintype.card (PairIndex S))) : MvPolynomial (Fin (S.size - 1)) ℝ :=
  MvPolynomial.map (Nat.castRingHom ℝ) (pairUnitPolynomial S hS
    (pairEnumeration S a).val.1 (pairEnumeration S a).val.2 (pairEnumeration S a).property)

def ptUnitDenominators (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (e : EdgeIndex S) : MvPolynomial (Fin (S.size - 1)) ℝ :=
  MvPolynomial.map (Nat.castRingHom ℝ) (edgeUnitPolynomial S hS Q e)

def ptNumeratorPolynomial (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S) :
    MvPolynomial (Fin (S.size - 1)) ℂ :=
  MvPolynomial.C (pathSign S Q : ℂ) * ∏ v, MvPolynomial.X v ^ numeratorExponent S hS Q v

theorem natPolynomial_real_eval {n : ℕ} (P : MvPolynomial (Fin n) ℕ) (t : Fin n → ℝ) :
    realPolynomialValue (MvPolynomial.map (Nat.castRingHom ℝ) P) t =
      MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t P := by
  exact (MvPolynomial.eval₂_eq_eval_map (Nat.castRingHom ℝ) t P).symm

theorem allPairUnits_pos (S : GapShape) (hS : 0 < S.size)
    (a : Fin (Fintype.card (PairIndex S))) (t : Fin (S.size - 1) → ℝ)
    (ht : closedCube t) : 0 < realPolynomialValue (allPairUnits S hS a) t := by
  rw [allPairUnits, natPolynomial_real_eval]
  exact lt_of_lt_of_le zero_lt_one (pairUnitPolynomial_bounds S hS _ _
    (pairEnumeration S a).property t (fun i => ht i (mem_univ i))).1

theorem ptUnitDenominators_pos (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (e : EdgeIndex S) (t : Fin (S.size - 1) → ℝ) (ht : closedCube t) :
    0 < realPolynomialValue (ptUnitDenominators S hS Q e) t := by
  rw [ptUnitDenominators, natPolynomial_real_eval]
  exact edgeUnitPolynomial_pos S hS Q e t (fun i => ht i (mem_univ i))

theorem ptNumeratorPolynomial_eval (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (t : Fin (S.size - 1) → ℝ) :
    complexPolynomialValue (ptNumeratorPolynomial S hS Q) t =
      ((pathSign S Q * ∏ v, t v ^ numeratorExponent S hS Q v : ℝ) : ℂ) := by
  simp [ptNumeratorPolynomial, complexPolynomialValue]

theorem actual_prefactor_dictionary (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (t : Fin (S.size - 1) → ℝ) :
    fixedUnitPrefactor (ptNumeratorPolynomial S hS Q) (ptUnitDenominators S hS Q) t =
      (regularDensityNumerator S hS Q t : ℂ) := by
  simp only [fixedUnitPrefactor, ptNumeratorPolynomial_eval, ptUnitDenominators,
    natPolynomial_real_eval, regularDensityNumerator, Complex.ofReal_div, Complex.ofReal_prod]

def chartNumerator (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (q : ParameterSpace (Fintype.card (PairIndex S))) (t : Fin (S.size - 1) → ℝ) : ℂ :=
  positiveKN (allPairUnits S hS) (ptNumeratorPolynomial S hS Q) (ptUnitDenominators S hS Q) q t

def chartParameterDerivative (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (q : ParameterSpace (Fintype.card (PairIndex S))) (t : Fin (S.size - 1) → ℝ) :
    ParameterSpace (Fintype.card (PairIndex S)) →L[ℂ] ℂ :=
  positiveKNParameterDerivative (allPairUnits S hS) (ptNumeratorPolynomial S hS Q)
    (ptUnitDenominators S hS Q) q t

theorem chartNumerator_controls (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S) :
    ∃ C : Finset (Fin (S.size - 1)) → ℝ, ∃ K : Fin (S.size - 1) → ℝ,
      ParameterCornerControls (Metric.ball (0 : ParameterSpace (Fintype.card (PairIndex S))) (1 / 2))
        (chartNumerator S hS Q) (fun q A => squareFreeDerivative (chartNumerator S hS Q) A q) C ∧
      ∀ i : Fin (S.size - 1), ControlledVectorEndpointFamily
        (axisFamily i (chartNumerator S hS Q))
        (axisSpatialDerivative (chartNumerator S hS Q) i)
        (fun q x => chartParameterDerivative S hS Q q (axisPoint i x))
        (axisSpatialDerivative (chartParameterDerivative S hS Q) i) (1 / 2) (K i) := by
  exact positiveKN_controls (allPairUnits S hS) (ptNumeratorPolynomial S hS Q)
    (ptUnitDenominators S hS Q) (allPairUnits_pos S hS) (ptUnitDenominators_pos S hS Q)

theorem chartNumerator_zero_parameters (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (t : Fin (S.size - 1) → ℝ) :
    chartNumerator S hS Q 0 t = (regularDensityNumerator S hS Q t : ℂ) := by
  simp only [chartNumerator, positiveKN, map_zero, Complex.exp_zero, mul_one,
    actual_prefactor_dictionary]

theorem allPairUnits_zero_space (S : GapShape) (hS : 0 < S.size)
    (a : Fin (Fintype.card (PairIndex S))) : realPolynomialValue (allPairUnits S hS a) 0 = 1 := by
  rw [allPairUnits, natPolynomial_real_eval, MvPolynomial.eval₂Hom_zero_apply,
    pairUnitPolynomial_constantCoeff]
  simp

theorem chartNumerator_zero_space (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (q : ParameterSpace (Fintype.card (PairIndex S))) :
    chartNumerator S hS Q q 0 = (regularDensityNumerator S hS Q 0 : ℂ) := by
  exact (positiveKN_zero_space _ _ _ (allPairUnits_zero_space S hS) q).trans
    (actual_prefactor_dictionary S hS Q 0)

theorem positive_unit_cpow (u : ℝ) (hu : 0 < u) (b : ℂ) :
    Complex.exp (b * (Real.log u : ℂ)) = (u : ℂ) ^ b := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le]
  congr 1
  ring

theorem chartNumerator_eq_actual_unit_cpow (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (q : ParameterSpace (Fintype.card (PairIndex S)))
    (t : Fin (S.size - 1) → ℝ) (ht : closedCube t) :
    chartNumerator S hS Q q t = (regularDensityNumerator S hS Q t : ℂ) *
      ∏ a, (realPolynomialValue (allPairUnits S hS a) t : ℂ) ^ q a := by
  simp only [chartNumerator, positiveKN, actual_prefactor_dictionary,
    unitLogFunctional_apply, Complex.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  exact positive_unit_cpow _ (allPairUnits_pos S hS a t ht) _

theorem actual_density_complex_dictionary (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    ((actualJacobian S hS t * actualOpenPT S hS Q t : ℝ) : ℂ) =
      (∏ v, (t v : ℂ)⁻¹) * chartNumerator S hS Q 0 t := by
  rw [chartNumerator_zero_parameters]
  simpa only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_inv] using
    congrArg (fun r : ℝ => (r : ℂ)) (actual_density_mellin S hS Q t ht)

end
end YMEYM.CartesianDensityControls20261005
