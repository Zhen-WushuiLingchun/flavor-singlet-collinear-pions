import YMEYM.ChiralSoftRegular

/-!
# Fixed hyperbolic metric for power-series Gram tables

An arbitrary symmetric power-series Gram table on a finite label type is
realized by power-series vectors in the fixed hyperbolic space `Sum ι ι → K`.
The metric is constant and does not depend on the table.
-/

set_option autoImplicit false

namespace YMEYM.FixedMetricSeriesGram208

noncomputable section

open ChiralSoftRegular
open scoped BigOperators

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

/-- The constant hyperbolic matrix with identity off-diagonal blocks. -/
def fixedMetric : Matrix (Sum ι ι) (Sum ι ι) K
  | Sum.inl a, Sum.inr b => if a = b then 1 else 0
  | Sum.inr a, Sum.inl b => if a = b then 1 else 0
  | _, _ => 0

/-- The left unit coordinate and the right half-Gram row of label `i`. -/
def seriesLeg (g : Matrix ι ι (PowerSeries K)) (i : ι) :
    Sum ι ι → PowerSeries K
  | Sum.inl a => if a = i then 1 else 0
  | Sum.inr a => (1 / 2 : K) • g i a

/-- The fixed metric is symmetric, independently of the series table. -/
theorem fixedMetric_symmetric (a b : Sum ι ι) :
    fixedMetric (K := K) a b = fixedMetric (K := K) b a := by
  cases a <;> cases b <;> simp [fixedMetric, eq_comm]

/-- The associated constant bilinear form is symmetric on arbitrary vectors. -/
theorem fixedBilin_symmetric (u v : Sum ι ι → K) :
    Matrix.toBilin' (fixedMetric (K := K)) u v =
      Matrix.toBilin' (fixedMetric (K := K)) v u := by
  simp only [Matrix.toBilin'_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [fixedMetric_symmetric b a]
  ring

/-- The Gram pairing before invoking symmetry of `g`. -/
theorem seriesMetric_seriesLeg (g : Matrix ι ι (PowerSeries K)) (i j : ι) :
    seriesMetric (fixedMetric (K := K)) (seriesLeg g i) (seriesLeg g j) =
      (1 / 2 : K) • (g i j + g j i) := by
  simp [seriesMetric, Matrix.toBilin'_apply, fixedMetric, seriesLeg,
    Fintype.sum_sum_type, Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp [add_comm]

/-- Every symmetric series Gram table is realized by the same fixed metric. -/
theorem seriesMetric_eq_gram (g : Matrix ι ι (PowerSeries K))
    (hg : ∀ i j, g i j = g j i) (i j : ι) :
    seriesMetric (fixedMetric (K := K)) (seriesLeg g i) (seriesLeg g j) = g i j := by
  rw [seriesMetric_seriesLeg, ← hg i j]
  have hhalf : (1 / 2 : K) + 1 / 2 = 1 := by norm_num
  rw [smul_add, ← add_smul, hhalf, one_smul]

/-- Vanishing diagonal entries give null series legs; no symmetry assumption
is needed for this diagonal statement. -/
theorem seriesLeg_null (g : Matrix ι ι (PowerSeries K))
    (hdiag : ∀ i, g i i = 0) (i : ι) :
    seriesMetric (fixedMetric (K := K)) (seriesLeg g i) (seriesLeg g i) = 0 := by
  rw [seriesMetric_seriesLeg, hdiag]
  simp

/-- At the endpoint, the fixed bilinear form pairs the evaluated legs by
the constant coefficient of the original table. -/
theorem endpoint_pairing (g : Matrix ι ι (PowerSeries K))
    (hg : ∀ i j, g i j = g j i) (i j : ι) :
    Matrix.toBilin' (fixedMetric (K := K))
      (atZero (seriesLeg g i)) (atZero (seriesLeg g j)) =
        PowerSeries.constantCoeff (g i j) := by
  rw [← metric_zero, seriesMetric_eq_gram g hg]

end

end YMEYM.FixedMetricSeriesGram208
