import YMEYM.CayleyDensityHomogeneous20261014
import YMEYM.CayleyContractedDensity20261014
import YMEYM.CayleyDensityContractions20261014
import YMEYM.TwoClosedInvariantHilbert20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyLowOrders20261014.lean`.
Original SHA-256 `e2678d4410716773a8dfa8e9a95a1a45df73758ee1c0dc9da056e47e4d7bf6b2`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CayleyLowOrders20261014

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TwoClosedInvariantHilbert20261014
open YMEYM.CayleyContractedDensity20261014
open YMEYM.CayleyDensityContractions20261014

noncomputable section

variable {R c : Type*} [CommRing R] [Fintype c]

def MatrixEmpty {r : ℕ} (f : MatrixTensorPolynomial R c r) : Prop := ∀ a b, f a b=[]

theorem polynomial_sum_empty {β A : Type*} {r : ℕ} (s : Finset β)
    (f : β → TensorPolynomial R A r) (hf : ∀ b∈s, f b=[]) : polynomialSum s f=[] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro b hb
  exact hf b (by simpa using hb)

theorem matrix_scale_empty {r : ℕ} (s : R) {f : MatrixTensorPolynomial R c r}
    (hf : MatrixEmpty f) : MatrixEmpty (matrixPolynomialScale s f) := by
  intro a b
  simp [matrixPolynomialScale,polynomialScale,hf a b]

theorem matrix_add_empty {r : ℕ} {f h : MatrixTensorPolynomial R c r}
    (hf : MatrixEmpty f) (hh : MatrixEmpty h) : MatrixEmpty (matrixPolynomialAdd f h) := by
  intro a b
  simp [matrixPolynomialAdd,hf a b,hh a b]

theorem matrix_permute_empty {r : ℕ} (p : Fin r ≃ Fin r) {f : MatrixTensorPolynomial R c r}
    (hf : MatrixEmpty f) : MatrixEmpty (matrixPolynomialPermute p f) := by
  intro a b
  simp [matrixPolynomialPermute,polynomialPermute,hf a b]

theorem matrix_product_empty_left {r s : ℕ} {f : MatrixTensorPolynomial R c r}
    (h : MatrixTensorPolynomial R c s) (hf : MatrixEmpty f) : MatrixEmpty (matrixPolynomialProduct f h) := by
  intro a b
  apply polynomial_sum_empty
  intro k _
  simp [polynomialProduct,hf a k]

theorem matrix_product_empty_right {r s : ℕ} (f : MatrixTensorPolynomial R c r)
    {h : MatrixTensorPolynomial R c s} (hh : MatrixEmpty h) : MatrixEmpty (matrixPolynomialProduct f h) := by
  intro a b
  apply polynomial_sum_empty
  intro k _
  simp [polynomialProduct,hh k b]

theorem matrix_sum_empty {β : Type*} {r : ℕ} (s : Finset β)
    (f : β → MatrixTensorPolynomial R c r) (hf : ∀ b∈s, MatrixEmpty (f b)) :
    MatrixEmpty (matrixPolynomialSum s f) :=
  fun a b => polynomial_sum_empty s _ (fun z hz => hf z hz a b)

def SeriesBelow {r : ℕ} (f : MatrixTensorSeries R c r) (d : ℕ) : Prop :=
  ∀ n, n<d → MatrixEmpty (f n)

theorem actual_current_below_one (ii : R) : SeriesBelow (fullCurrentPolynomial (c := c) ii) 1 := by
  intro n hn
  have hn0 : n=0 := by omega
  subst n
  exact fun _ _ => rfl

theorem actual_derivative_below_one (ii : R) : SeriesBelow (derivativeCurrentPolynomial (c := c) ii) 1 := by
  intro n hn
  have hn0 : n=0 := by omega
  subst n
  exact fun _ _ => rfl

theorem actual_covariant_below_one (ii : R) : SeriesBelow (covariantCurrentPolynomial (c := c) ii) 1 := by
  intro n hn
  apply matrix_add_empty (actual_derivative_below_one ii n hn)
  apply matrix_scale_empty
  apply matrix_sum_empty
  intro kl hkl
  have hs := Finset.mem_antidiagonal.mp hkl
  have hleft := actual_current_below_one (c := c) ii kl.1 (by omega)
  have hp := matrix_product_empty_left (fullCurrentPolynomial ii kl.2) hleft
  exact matrix_add_empty hp (matrix_scale_empty (-1) (matrix_permute_empty swapTwo hp))

theorem actual_series_product_below {r s d e : ℕ} (f : MatrixTensorSeries R c r)
    (h : MatrixTensorSeries R c s) (hf : SeriesBelow f d) (hh : SeriesBelow h e) :
    SeriesBelow (tensorSeriesProduct f h) (d+e) := by
  intro n hn
  apply matrix_sum_empty
  intro kl hkl
  have hs := Finset.mem_antidiagonal.mp hkl
  by_cases hleft : kl.1<d
  · exact matrix_product_empty_left _ (hf kl.1 hleft)
  · exact matrix_product_empty_right _ (hh kl.2 (by omega))

theorem actual_jj_below_two (ii : R) : SeriesBelow (jjSeries (c := c) ii) 2 :=
  actual_series_product_below _ _ (actual_current_below_one ii) (actual_current_below_one ii)

theorem actual_dd_below_two (ii : R) : SeriesBelow (ddSeries (c := c) ii) 2 :=
  actual_series_product_below _ _ (actual_covariant_below_one ii) (actual_covariant_below_one ii)

theorem actual_ddj_below_three (ii : R) : SeriesBelow (ddjSeries (c := c) ii) 3 :=
  actual_series_product_below _ _ (actual_dd_below_two ii) (actual_current_below_one ii)

theorem actual_ddjj_below_four (ii : R) : SeriesBelow (ddjjSeries (c := c) ii) 4 :=
  actual_series_product_below _ _ (actual_ddj_below_three ii) (actual_current_below_one ii)

theorem actual_jjj_below_three (ii : R) : SeriesBelow (jjjSeries (c := c) ii) 3 :=
  actual_series_product_below _ _ (actual_jj_below_two ii) (actual_current_below_one ii)

theorem actual_jjjj_below_four (ii : R) : SeriesBelow (jjjjSeries (c := c) ii) 4 :=
  actual_series_product_below _ _ (actual_jjj_below_three ii) (actual_current_below_one ii)

theorem actual_jjjjj_below_five (ii : R) : SeriesBelow (jjjjjSeries (c := c) ii) 5 :=
  actual_series_product_below _ _ (actual_jjjj_below_four ii) (actual_current_below_one ii)

theorem actual_sixj_below_six (ii : R) : SeriesBelow (sixJSeries (c := c) ii) 6 :=
  actual_series_product_below _ _ (actual_jjjjj_below_five ii) (actual_current_below_one ii)

variable {ι : Type*} [Fintype ι]

theorem tracePair_empty (g : ι → ι → R) (f : MatrixTensorPolynomial R c 2) (hf : MatrixEmpty f) :
    generatedLagrangian g (tracePairExpression f)=0 := by
  rw [tracePairExpression,scalarExpressionFinSum_eval]
  apply Finset.sum_eq_zero
  intro a _
  simp [generatedLagrangian,pairContractionExpression,hf a a,polynomialExpression,
    sumExpressionList,zeroExpression_eval,evalTensor,contractTensor]

theorem traceSix_empty (g : ι → ι → R) (p : Fin 6 ≃ Fin 6)
    (f : MatrixTensorPolynomial R c 6) (hf : MatrixEmpty f) :
    generatedLagrangian g (traceSixExpression p f)=0 := by
  rw [traceSixExpression,scalarExpressionFinSum_eval]
  apply Finset.sum_eq_zero
  intro a _
  simp [generatedLagrangian,sixContractionExpression,hf a a,polynomialExpression,
    sumExpressionList,zeroExpression_eval,evalTensor,contractTensor]

theorem actual_kinetic_below_two (g : ι → ι → R) (ii half : R) (n : ℕ) (hn : n<2) :
    generatedLagrangian g (kineticExpression (c := c) ii half n)=0 := by
  simp only [kineticExpression,generatedLagrangian,scaleExpression_eval]
  rw [show evalTensor g (tracePairExpression (jjSeries ii n)) Fin.elim0=0 from
    tracePair_empty g _ (actual_jj_below_two ii n hn),mul_zero]

theorem generated_add (g : ι → ι → R) (e f : ContractionExpr R (c×c) 0) :
    generatedLagrangian g (.add e f)=generatedLagrangian g e+generatedLagrangian g f := rfl

theorem generated_scale (g : ι → ι → R) (s : R) (e : ContractionExpr R (c×c) 0) :
    generatedLagrangian g (scaleExpression s e)=C s*generatedLagrangian g e := by
  simp only [generatedLagrangian,scaleExpression_eval]

theorem actual_l6_below_four (g : ι → ι → R) (ii third : R) (n : ℕ) (hn : n<4) :
    generatedLagrangian g (l6Expression (c := c) ii third n)=0 := by
  have hc1 : generatedLagrangian g (c1Expression (c := c) ii n)=0 :=
    traceSix_empty g layoutC1 (ddjjSeries ii n) (actual_ddjj_below_four ii n hn)
  have hc2 : generatedLagrangian g (c2Expression (c := c) ii n)=0 :=
    traceSix_empty g layoutC2 (ddjjSeries ii n) (actual_ddjj_below_four ii n hn)
  have ht2 : generatedLagrangian g (t2Expression (c := c) ii n)=0 :=
    traceSix_empty g layoutT2 (sixJSeries ii n) (actual_sixj_below_six ii n (by omega))
  have ht3 : generatedLagrangian g (t3Expression (c := c) ii n)=0 :=
    traceSix_empty g layoutT3 (sixJSeries ii n) (actual_sixj_below_six ii n (by omega))
  have ht4 : generatedLagrangian g (t4Expression (c := c) ii n)=0 :=
    traceSix_empty g layoutT4 (sixJSeries ii n) (actual_sixj_below_six ii n (by omega))
  have ht5 : generatedLagrangian g (t5Expression (c := c) ii n)=0 :=
    traceSix_empty g layoutT5 (sixJSeries ii n) (actual_sixj_below_six ii n (by omega))
  rw [l6Expression]
  simp only [generated_add,generated_scale]
  rw [hc1,hc2,ht2,ht3,ht4,ht5]
  simp

end

end YMEYM.CayleyLowOrders20261014

