import YMEYM.PhysicalKNDensity20261005
import YMEYM.WorldsheetGaugeChain20261005
import Mathlib.Algebra.BigOperators.Fin

/-! The actual directed PT product is the frozen literal gauge openPT
of exactly the same finite point array and Hamilton ordering. -/

namespace YMEYM.CartesianOpenChainBridge20261005

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005
open YMEYM.HamiltonPathDensity20261005
open YMEYM.CartesianDensityControls20261005
open YMEYM.ActualPairKobaNielsen20261005
open YMEYM.PhysicalKNParameters20261005
open YMEYM.PhysicalKNDensity20261005
open YMEYM.WorldsheetPTBoundary20261005
open YMEYM.WorldsheetGaugeChain20261005
open scoped BigOperators

theorem openDen_ofFn {R : Type*} [CommRing R] (n : ℕ) (z : Fin (n + 1) → R) :
    openDen (List.ofFn z) = ∏ e : Fin n, (z e.castSucc - z e.succ) := by
  induction n with
  | zero => simp [List.ofFn_succ, openDen, chainTail]
  | succ n ih =>
    have he : openDen (List.ofFn z) =
        (z 0 - z 1) * openDen (List.ofFn (fun i : Fin (n + 1) => z i.succ)) := by
      simp only [List.ofFn_succ, openDen, chainTail, Fin.succ_zero_eq_one]
    rw [he, ih, Fin.prod_univ_succ]
    congr 1

theorem actualOpenPT_eq_gauge_openPT (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (t : Fin (S.size - 1) → ℝ) :
    actualOpenPT S hS Q t =
      openPT (List.ofFn (fun i : PointIndex S => fullOrderedPoint S hS t (Q i))) := by
  rw [openPT, openDen_ofFn, ← Finset.prod_inv_distrib]
  rfl

theorem actualOpenPT_complex_eq_gauge_openPT (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (t : Fin (S.size - 1) → ℝ) :
    (actualOpenPT S hS Q t : ℂ) =
      openPT (List.ofFn (fun i : PointIndex S => (fullOrderedPoint S hS t (Q i) : ℂ))) := by
  simp only [actualOpenPT, edgeLeft, edgeRight, openPT, openDen_ofFn,
    Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_sub, Finset.prod_inv_distrib]

theorem literal_gauge_density_general_table (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (q : PairParameter S) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) :
    (actualJacobian S hS t : ℂ) *
      openPT (List.ofFn (fun i : PointIndex S => (fullOrderedPoint S hS t (Q i) : ℂ))) *
      actualFiniteKN S hS q t =
      (∏ v, (t v : ℂ) ^ (mellinExponentMap S hS q v - 1)) *
        chartNumerator S hS Q (normalizerAbsorption S q) t := by
  rw [← actualOpenPT_complex_eq_gauge_openPT, ← Complex.ofReal_mul]
  exact actual_density_general_table S hS Q q t ht

end
end YMEYM.CartesianOpenChainBridge20261005
