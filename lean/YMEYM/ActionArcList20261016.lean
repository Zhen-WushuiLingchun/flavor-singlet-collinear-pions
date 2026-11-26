import YMEYM.UsedEdgeSupport20261016
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.MinkowskiMomentCurve20261016

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/ActionArcList20261016.lean`.
Original SHA-256 `e16b321be25a72eb4fc8749b65415a331b9bc6ed3ab4ff9219b557f39e242be1`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

namespace YMEYM.ActionArcList20261016

open MvPolynomial
open YMEYM.MinkowskiMomentCurve20261016 (V4 B B_apply)
open YMEYM.ActualArcEulerOddSplits20261015 (metricSquare)
open YMEYM.ArcWordVertex20261015 (blockMomentum)
open YMEYM.CyclicSourceCounting20261014 (consecutive)

noncomputable section

open scoped BigOperators

variable {h : ℕ} [NeZero h]



abbrev metric : Matrix (Fin 4) (Fin 4) ℂ := YMEYM.MinkowskiMomentCurve20261016.eta

theorem metric_symm : ∀ mu nu, metric mu nu = metric nu mu := by
  intro mu nu
  unfold metric YMEYM.MinkowskiMomentCurve20261016.eta
  by_cases hmn : mu = nu
  · rw [hmn]
  · rw [Matrix.diagonal_apply_ne _ hmn, Matrix.diagonal_apply_ne _ (Ne.symm hmn)]

theorem metricSquare_eq_B (x : V4) : metricSquare (fun mu nu => metric mu nu) x = B x x := by
  rw [B_apply]
  simp only [metricSquare, metric, YMEYM.MinkowskiMomentCurve20261016.eta, Fin.sum_univ_four,
    Matrix.diagonal_apply]
  simp



theorem pathDegree_weighted_sum {R : Type*} [CommRing R] (a : Fin h) (m : ℕ) (x : Fin h → R) :
    ∑ i, ((YMEYM.CyclicColorEvaluation20261014.pathDegree a m i : ℕ) : R) * x i =
      ∑ j : Fin m, x (YMEYM.CyclicColorEvaluation20261014.advance a j.val) := by
  unfold YMEYM.CyclicColorEvaluation20261014.pathDegree
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finsupp.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end

end YMEYM.ActionArcList20261016

