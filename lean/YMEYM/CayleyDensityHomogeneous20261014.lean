import YMEYM.CayleyTermCount20261014
import YMEYM.CayleyContractedDensity20261014
import YMEYM.CayleyDensityContractions20261014
import YMEYM.TwoClosedInvariantHilbert20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyDensityHomogeneous20261014.lean`.
Original SHA-256 `c6575e49edf27b7b4ab4d3c98efb61da72f44bb4a156e793e649abcd3d5b4441`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CayleyDensityHomogeneous20261014

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TwoClosedInvariantHilbert20261014
open YMEYM.CayleyContractedDensity20261014
open YMEYM.CayleyDensityContractions20261014
open YMEYM.CayleyTermCount20261014

noncomputable section

variable {R A ι : Type*} [CommRing R] [Fintype ι]

theorem wordExpression_homogeneous (g : ι → ι → R) (fs : List (JetFactor A))
    (x : Fin (wordRank fs) → ι) : IsHomogeneous (evalTensor g (wordExpression fs) x) fs.length := by
  induction fs with
  | nil => exact isHomogeneous_one _ _
  | cons f fs ih =>
    cases f with
    | field a =>
      change IsHomogeneous (fieldX a*evalTensor g (wordExpression fs) x) (fs.length+1)
      have hh : IsHomogeneous (fieldX (R := R) (ι := ι) a) 1 := isHomogeneous_X _ _
      simpa only [Nat.add_comm 1 fs.length] using hh.mul (ih x)
    | first a =>
      change (Fin (wordRank fs+1) → ι) at x
      change IsHomogeneous (firstX a (x 0)*evalTensor g (wordExpression fs) (Fin.tail x)) (fs.length+1)
      have hh : IsHomogeneous (firstX (R := R) a (x 0)) 1 := isHomogeneous_X _ _
      simpa only [Nat.add_comm 1 fs.length] using hh.mul (ih (Fin.tail x))
    | second a =>
      change (Fin (wordRank fs+2) → ι) at x
      change IsHomogeneous (secondX a (x 0) (x 1)*evalTensor g (wordExpression fs) (Fin.tail (Fin.tail x))) (fs.length+1)
      have hh : IsHomogeneous (secondX (R := R) a (x 0) (x 1)) 1 := isHomogeneous_X _ _
      simpa only [Nat.add_comm 1 fs.length] using hh.mul (ih (Fin.tail (Fin.tail x)))

theorem termExpression_homogeneous (g : ι → ι → R) {r : ℕ} (t : TensorTerm R A r)
    (x : Fin r → ι) : IsHomogeneous (evalTensor g (termExpression t) x) t.factors.length := by
  rcases t with ⟨fs,hr,p,s⟩
  cases hr
  simp only [termExpression,scaleExpression_eval,evalTensor]
  exact (wordExpression_homogeneous g fs (x ∘ p)).C_mul s

theorem polynomialExpression_homogeneous (g : ι → ι → R) {r d : ℕ} (a : A)
    (f : TensorPolynomial R A r) (hf : PolynomialCount f d) (x : Fin r → ι) :
    IsHomogeneous (evalTensor g (polynomialExpression a f) x) d := by
  induction f with
  | nil =>
    simpa only [polynomialExpression,List.map_nil,sumExpressionList,zeroExpression_eval] using
      (isHomogeneous_zero (LowVar A ι) R d)
  | cons t f ih =>
    simp only [polynomialExpression,List.map_cons,sumExpressionList,evalTensor]
    apply IsHomogeneous.add
    · simpa only [hf t (by simp)] using termExpression_homogeneous g t x
    · exact ih (fun u hu => hf u (by simp [hu]))

theorem contract_homogeneous (g : ι → ι → R) {r d : ℕ} (e : ContractionExpr R A (r+2))
    (he : ∀ x, IsHomogeneous (evalTensor g e x) d) (x : Fin r → ι) :
    IsHomogeneous (evalTensor g (.contract e) x) d := by
  simp only [evalTensor,contractTensor]
  apply IsHomogeneous.sum
  intro mu _
  apply IsHomogeneous.sum
  intro nu _
  exact (he _).C_mul (g mu nu)

theorem scalar_fin_sum_homogeneous {β : Type*} (g : ι → ι → R) (s : Finset β)
    (f : β → ContractionExpr R A 0) (d : ℕ)
    (hf : ∀ b∈s, IsHomogeneous (generatedLagrangian g (f b)) d) :
    IsHomogeneous (generatedLagrangian g (scalarExpressionFinSum s f)) d := by
  rw [scalarExpressionFinSum_eval]
  exact IsHomogeneous.sum s _ d hf

variable {c : Type*} [Fintype c]

theorem tracePair_homogeneous (g : ι → ι → R) {d : ℕ}
    (f : MatrixTensorPolynomial R c 2) (hf : MatrixCount f d) :
    IsHomogeneous (generatedLagrangian g (tracePairExpression f)) d := by
  apply scalar_fin_sum_homogeneous
  intro a _
  exact contract_homogeneous g (polynomialExpression (a,a) (f a a))
    (polynomialExpression_homogeneous g (a,a) _ (hf a a)) _

theorem traceSix_homogeneous (g : ι → ι → R) {d : ℕ} (p : Fin 6 ≃ Fin 6)
    (f : MatrixTensorPolynomial R c 6) (hf : MatrixCount f d) :
    IsHomogeneous (generatedLagrangian g (traceSixExpression p f)) d := by
  apply scalar_fin_sum_homogeneous
  intro a _
  apply contract_homogeneous
  intro x
  apply contract_homogeneous
  intro y
  apply contract_homogeneous
  intro z
  exact polynomialExpression_homogeneous g (a,a) _ (hf a a) (z ∘ p)

theorem generated_scale_homogeneous (g : ι → ι → R) {d : ℕ} (s : R)
    (e : ContractionExpr R A 0) (he : IsHomogeneous (generatedLagrangian g e) d) :
    IsHomogeneous (generatedLagrangian g (scaleExpression s e)) d := by
  simpa only [generatedLagrangian,scaleExpression_eval] using he.C_mul s

theorem actual_kinetic_Taylor_homogeneous (g : ι → ι → R) (ii half : R) (n : ℕ) :
    IsHomogeneous (generatedLagrangian g (kineticExpression (c := c) ii half n)) n :=
  generated_scale_homogeneous g half _ (tracePair_homogeneous g _ (actual_jj_count ii n))

theorem actual_l6_Taylor_homogeneous (g : ι → ι → R) (ii third : R) (n : ℕ) :
    IsHomogeneous (generatedLagrangian g (l6Expression (c := c) ii third n)) n := by
  have hc1 := traceSix_homogeneous g layoutC1 _ (actual_ddjj_count (c := c) ii n)
  have hc2 := traceSix_homogeneous g layoutC2 _ (actual_ddjj_count (c := c) ii n)
  have ht2 := traceSix_homogeneous g layoutT2 _ (actual_sixj_count (c := c) ii n)
  have ht3 := traceSix_homogeneous g layoutT3 _ (actual_sixj_count (c := c) ii n)
  have ht4 := traceSix_homogeneous g layoutT4 _ (actual_sixj_count (c := c) ii n)
  have ht5 := traceSix_homogeneous g layoutT5 _ (actual_sixj_count (c := c) ii n)
  have h12 : IsHomogeneous (generatedLagrangian g
      (.add (c1Expression (c := c) ii n) (scaleExpression (-1) (c2Expression (c := c) ii n)))) n := by
    change IsHomogeneous (generatedLagrangian g (c1Expression (c := c) ii n)+
      generatedLagrangian g (scaleExpression (-1) (c2Expression (c := c) ii n))) n
    exact hc1.add (generated_scale_homogeneous (d := n) g (-1) _ hc2)
  exact ((((generated_scale_homogeneous (d := n) g (-(4*third)) _ h12).add
    (generated_scale_homogeneous (d := n) g (-4) _ ht2)).add
    (generated_scale_homogeneous (d := n) g (8*third) _ ht3)).add
    (generated_scale_homogeneous (d := n) g (8*third) _ ht4)).add
    (generated_scale_homogeneous (d := n) g (-(4*third)) _ ht5)

end

end YMEYM.CayleyDensityHomogeneous20261014

