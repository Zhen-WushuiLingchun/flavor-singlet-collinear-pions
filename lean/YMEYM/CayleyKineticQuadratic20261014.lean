import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyLowOrders20261014
import YMEYM.CayleyContractedDensity20261014
import YMEYM.CayleyDensityContractions20261014
import YMEYM.TwoClosedInvariantHilbert20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyKineticQuadratic20261014.lean`.
Original SHA-256 `d36ce5a0224e0fa48b6f09b91c87f2d423688a27a7a442a8a11b54c25b070dd2`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CayleyKineticQuadratic20261014

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TwoClosedInvariantHilbert20261014
open YMEYM.CayleyContractedDensity20261014
open YMEYM.CayleyDensityContractions20261014
open YMEYM.CayleyLowOrders20261014
open YMEYM.ActualKineticEuler20261014

noncomputable section

variable {R A ι : Type*} [CommRing R] [Fintype ι]

local notation "L" => Low (R := R) (A := A) (ι := ι)

def lowWordValue : List (JetFactor A) → (ℕ → ι) → L
  | [], _ => 1
  | .field a::fs, x => fieldX a*lowWordValue fs x
  | .first a::fs, x => firstX a (x 0)*lowWordValue fs (fun k => x (k+1))
  | .second a::fs, x => secondX a (x 0) (x 1)*lowWordValue fs (fun k => x (k+2))

theorem low_word_append (fs gs : List (JetFactor A)) (x : ℕ → ι) :
    lowWordValue (R := R) (fs++gs) x=lowWordValue fs x*lowWordValue gs (fun k => x (k+wordRank fs)) := by
  induction fs generalizing x with
  | nil => simp [lowWordValue,wordRank]
  | cons f fs ih =>
    cases f <;> simp only [List.cons_append,lowWordValue,wordRank,ih,mul_assoc]
    all_goals congr 2

theorem low_word_congr (fs : List (JetFactor A)) (x y : ℕ → ι)
    (h : ∀ k, k<wordRank fs → x k=y k) : lowWordValue (R := R) fs x=lowWordValue fs y := by
  induction fs generalizing x y with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | field a =>
      simp only [lowWordValue]
      rw [ih x y (by simpa only [wordRank] using h)]
    | first a =>
      simp only [lowWordValue]
      rw [h 0 (by simp [wordRank]),ih _ _ (by intro k hk; exact h (k+1) (by simpa [wordRank] using hk))]
    | second a =>
      simp only [lowWordValue]
      rw [h 0 (by simp [wordRank]),h 1 (by simp [wordRank]),
        ih _ _ (by intro k hk; exact h (k+2) (by simpa [wordRank] using hk))]

theorem wordExpression_low_eval (g : ι → ι → R) (fs : List (JetFactor A)) (x : ℕ → ι) :
    evalTensor g (wordExpression fs) (fun k => x k.val)=lowWordValue (R := R) fs x := by
  induction fs generalizing x with
  | nil => simp [wordExpression,lowWordValue,evalTensor]
  | cons f fs ih =>
    cases f with
    | field a =>
      exact congrArg (fun z => fieldX a*z) (ih x)
    | first a =>
      exact congrArg (fun z => firstX a (x 0)*z) (ih (fun k => x (k+1)))
    | second a =>
      exact congrArg (fun z => secondX a (x 0) (x 1)*z) (ih (fun k => x (k+2)))

def lowTermValue {r : ℕ} (t : TensorTerm R A r) (x : ℕ → ι) : L :=
  C t.coefficient*lowWordValue t.factors (permutedStream t.layout x)

theorem termExpression_low_eval (g : ι → ι → R) {r : ℕ} (t : TensorTerm R A r) (x : ℕ → ι) :
    evalTensor g (termExpression t) (fun k => x k.val)=lowTermValue t x := by
  rcases t with ⟨fs,hr,p,s⟩
  cases hr
  simp only [termExpression,lowTermValue,scaleExpression_eval,evalTensor]
  have he : ((fun k : Fin (wordRank fs) => x k.val) ∘ p)=
      (fun k : Fin (wordRank fs) => permutedStream p x k.val) := by
    funext k
    simp [permutedStream,k.isLt]
  rw [he,wordExpression_low_eval]

theorem low_term_product {r s : ℕ} (t : TensorTerm R A r) (u : TensorTerm R A s) (x : ℕ → ι) :
    lowTermValue (termProduct t u) x=lowTermValue t x*lowTermValue u (fun k => x (k+r)) := by
  simp only [lowTermValue,termProduct,low_word_append,map_mul]
  have hl : lowWordValue (R := R) t.factors (permutedStream (blockLayout t.layout u.layout) x)=
      lowWordValue t.factors (permutedStream t.layout x) := by
    apply low_word_congr
    intro k hk
    have hkr : k<r := by simpa [t.rank_eq] using hk
    have hsum : k<r+s := by omega
    simp only [permutedStream,dite_eq_left hkr,dite_eq_left hsum]
    exact congrArg x (congrArg Fin.val (blockLayout_left t.layout u.layout ⟨k,hkr⟩))
  have hr : lowWordValue (R := R) u.factors (fun k => permutedStream (blockLayout t.layout u.layout) x (k+wordRank t.factors))=
      lowWordValue u.factors (permutedStream u.layout (fun k => x (k+r))) := by
    apply low_word_congr
    intro k hk
    have hks : k<s := by simpa [u.rank_eq] using hk
    have hsum : k+r<r+s := by omega
    simp only [t.rank_eq,permutedStream,dite_eq_left hks,dite_eq_left hsum]
    have hh := congrArg Fin.val (blockLayout_right t.layout u.layout ⟨k,hks⟩)
    simpa [Nat.add_comm] using congrArg x hh
  rw [hl,hr]
  ring

def lowPolynomialValue {r : ℕ} (f : TensorPolynomial R A r) (x : ℕ → ι) : L :=
  (f.map fun t => lowTermValue t x).sum

theorem low_polynomial_append {r : ℕ} (f h : TensorPolynomial R A r) (x : ℕ → ι) :
    lowPolynomialValue (f++h) x=lowPolynomialValue f x+lowPolynomialValue h x := by
  simp [lowPolynomialValue]

theorem low_polynomial_scale {r : ℕ} (s : R) (f : TensorPolynomial R A r) (x : ℕ → ι) :
    lowPolynomialValue (polynomialScale s f) x=C s*lowPolynomialValue f x := by
  induction f with
  | nil => simp [polynomialScale,lowPolynomialValue]
  | cons t f ih =>
    change lowTermValue (termScale s t) x+lowPolynomialValue (polynomialScale s f) x=
      C s*(lowTermValue t x+lowPolynomialValue f x)
    rw [ih]
    simp only [lowTermValue,termScale,map_mul]
    ring

theorem low_term_product_map {r s : ℕ} (t : TensorTerm R A r) (h : TensorPolynomial R A s) (x : ℕ → ι) :
    lowPolynomialValue (h.map (termProduct t)) x=lowTermValue t x*lowPolynomialValue h (fun k => x (k+r)) := by
  induction h with
  | nil => simp [lowPolynomialValue]
  | cons u h ih =>
    change lowTermValue (termProduct t u) x+lowPolynomialValue (h.map (termProduct t)) x=
      lowTermValue t x*(lowTermValue u (fun k => x (k+r))+lowPolynomialValue h (fun k => x (k+r)))
    rw [low_term_product,ih]
    ring

theorem low_polynomial_product {r s : ℕ} (f : TensorPolynomial R A r) (h : TensorPolynomial R A s) (x : ℕ → ι) :
    lowPolynomialValue (polynomialProduct f h) x=lowPolynomialValue f x*lowPolynomialValue h (fun k => x (k+r)) := by
  induction f with
  | nil => simp [polynomialProduct,lowPolynomialValue]
  | cons t f ih =>
    change lowPolynomialValue ((h.map (termProduct t))++polynomialProduct f h) x=
      (lowTermValue t x+lowPolynomialValue f x)*lowPolynomialValue h (fun k => x (k+r))
    rw [low_polynomial_append,low_term_product_map,ih]
    ring

theorem low_polynomial_flatMap {β : Type*} {r : ℕ} (bs : List β)
    (f : β → TensorPolynomial R A r) (x : ℕ → ι) :
    lowPolynomialValue (bs.flatMap f) x=(bs.map fun b => lowPolynomialValue (f b) x).sum := by
  induction bs with
  | nil => simp [lowPolynomialValue]
  | cons b bs ih => simp only [List.flatMap_cons,low_polynomial_append,List.map_cons,List.sum_cons,ih]

theorem low_polynomial_sum {β : Type*} {r : ℕ} (s : Finset β) (f : β → TensorPolynomial R A r) (x : ℕ → ι) :
    lowPolynomialValue (polynomialSum s f) x=∑ b∈s, lowPolynomialValue (f b) x := by
  rw [polynomialSum,low_polynomial_flatMap]
  exact Finset.sum_map_toList s _

theorem polynomialExpression_low_eval (g : ι → ι → R) {r : ℕ} (a : A)
    (f : TensorPolynomial R A r) (x : ℕ → ι) :
    evalTensor g (polynomialExpression a f) (fun k => x k.val)=lowPolynomialValue f x := by
  induction f with
  | nil => simp [polynomialExpression,sumExpressionList,zeroExpression_eval,lowPolynomialValue]
  | cons t f ih =>
    simp only [polynomialExpression,List.map_cons,sumExpressionList,evalTensor,
      termExpression_low_eval,lowPolynomialValue,List.sum_cons]
    exact congrArg (fun z => lowTermValue t x+z) ih

variable {c : Type*} [Fintype c]

local notation "LM" => Matrix c c (Low (R := R) (A := c×c) (ι := ι))

def lowMatrixValue {r : ℕ} (f : MatrixTensorPolynomial R c r) (x : ℕ → ι) : LM :=
  Matrix.of fun a b => lowPolynomialValue (f a b) x

theorem low_matrix_scale {r : ℕ} (s : R) (f : MatrixTensorPolynomial R c r) (x : ℕ → ι) :
    lowMatrixValue (matrixPolynomialScale s f) x=(C s : Low (R := R) (A := c×c) (ι := ι)) • lowMatrixValue f x := by
  apply Matrix.ext
  intro a b
  exact low_polynomial_scale s _ _

theorem low_matrix_product {r s : ℕ} (f : MatrixTensorPolynomial R c r) (h : MatrixTensorPolynomial R c s) (x : ℕ → ι) :
    lowMatrixValue (matrixPolynomialProduct f h) x=lowMatrixValue f x*lowMatrixValue h (fun k => x (k+r)) := by
  apply Matrix.ext
  intro a b
  simp only [lowMatrixValue,matrixPolynomialProduct,Matrix.of_apply,Matrix.mul_apply,
    low_polynomial_sum,low_polynomial_product]

theorem low_matrix_sum {β : Type*} {r : ℕ} (s : Finset β)
    (f : β → MatrixTensorPolynomial R c r) (x : ℕ → ι) :
    lowMatrixValue (matrixPolynomialSum s f) x=∑ b∈s, lowMatrixValue (f b) x := by
  apply Matrix.ext
  intro a b
  simp only [lowMatrixValue,matrixPolynomialSum,Matrix.of_apply,Matrix.sum_apply,low_polynomial_sum]

theorem low_identity (x : ℕ → ι) : lowMatrixValue (identityPolynomial (R := R) (c := c)) x=1 := by
  apply Matrix.ext
  intro a b
  simp [lowMatrixValue,identityPolynomial,lowPolynomialValue,constantPolynomial,lowTermValue,
    lowWordValue,Matrix.one_apply]

def lowFirstMatrix (mu : ι) : LM := Matrix.of fun a b => firstX (a,b) mu

theorem low_first_matrix (x : ℕ → ι) : lowMatrixValue (firstMatrixPolynomial (R := R) (c := c)) x=lowFirstMatrix (x 0) := by
  apply Matrix.ext
  intro a b
  simp [lowMatrixValue,firstMatrixPolynomial,lowPolynomialValue,firstPolynomial,lowTermValue,
    lowWordValue,lowFirstMatrix,permutedStream]

theorem actual_current_zero_low (ii : R) (x : ℕ → ι) :
    lowMatrixValue (fullCurrentPolynomial (c := c) ii 0) x=0 := by
  apply Matrix.ext
  intro a b
  rfl

theorem actual_current_one_low (ii : R) (x : ℕ → ι) :
    lowMatrixValue (fullCurrentPolynomial (c := c) ii 1) x=lowFirstMatrix (x 0) := by
  simp only [fullCurrentPolynomial,currentPolynomial,low_matrix_sum,Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton,low_matrix_scale,pow_zero,one_mul,low_matrix_product,
    pionPowerPolynomial,low_identity,low_first_matrix,Nat.add_zero,Nat.zero_add]
  simp

theorem actual_jj_two_low (ii : R) (x : ℕ → ι) :
    lowMatrixValue (jjSeries (c := c) ii 2) x=lowFirstMatrix (x 0)*lowFirstMatrix (x 1) := by
  rw [jjSeries,tensorSeriesProduct,low_matrix_sum]
  have he : (∑ kl∈Finset.antidiagonal 2,
      lowMatrixValue (matrixPolynomialProduct (fullCurrentPolynomial (c := c) ii kl.1) (fullCurrentPolynomial ii kl.2)) x)=
      lowMatrixValue (matrixPolynomialProduct (fullCurrentPolynomial ii 1) (fullCurrentPolynomial ii 1)) x := by
    apply Finset.sum_eq_single (1,1)
    · intro kl hkl hne
      have hs := Finset.mem_antidiagonal.mp hkl
      have hnot : ¬(kl.1=1 ∧ kl.2=1) := by
        rintro ⟨h1,h2⟩
        exact hne (Prod.ext h1 h2)
      by_cases h0 : kl.1=0
      · rw [low_matrix_product,h0,actual_current_zero_low,zero_mul]
      · have h0r : kl.2=0 := by omega
        rw [low_matrix_product,h0r,actual_current_zero_low,mul_zero]
    · intro h
      exact False.elim (h (by simp))
  rw [he,low_matrix_product,actual_current_one_low,actual_current_one_low]

theorem pairContraction_low_eval (g : ι → ι → R) (a : A) (f : TensorPolynomial R A 2) :
    generatedLagrangian g (pairContractionExpression a f)=
      ∑ mu, ∑ nu, C (g mu nu)*lowPolynomialValue f (pairStream mu nu) := by
  simp only [generatedLagrangian,pairContractionExpression,evalTensor,contractTensor]
  apply Finset.sum_congr rfl
  intro mu _
  apply Finset.sum_congr rfl
  intro nu _
  rw [pairFrame_eq,polynomialExpression_low_eval]

theorem tracePair_low_eval (g : ι → ι → R) (f : MatrixTensorPolynomial R c 2) :
    generatedLagrangian g (tracePairExpression f)=
      ∑ mu, ∑ nu, C (g mu nu)*Matrix.trace (lowMatrixValue f (pairStream mu nu)) := by
  rw [tracePairExpression,scalarExpressionFinSum_eval]
  simp only [pairContraction_low_eval]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro mu _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro nu _
  rw [← Finset.mul_sum]
  rfl

theorem sum_pair_shuffle {α β γ δ S : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [AddCommMonoid S] (f : α → β → γ → δ → S) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)=∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm

theorem actual_kinetic_Taylor_two (g : ι → ι → R) (ii half : R) :
    generatedLagrangian g (kineticExpression (c := c) ii half 2)=
      pairedKineticLagrangian (F := c×c) half g Prod.swap := by
  simp only [kineticExpression,generatedLagrangian,scaleExpression_eval]
  change C half*generatedLagrangian g (tracePairExpression (jjSeries ii 2))=_
  rw [tracePair_low_eval]
  unfold pairedKineticLagrangian
  apply congrArg (fun z => C half*z)
  have hh : (∑ mu, ∑ nu, C (g mu nu)*Matrix.trace (lowMatrixValue (jjSeries (c := c) ii 2) (pairStream mu nu)))=
      ∑ mu, ∑ nu, C (g mu nu)*Matrix.trace (lowFirstMatrix (c := c) (R := R) mu*lowFirstMatrix nu) := by
    apply Finset.sum_congr rfl
    intro mu _
    apply Finset.sum_congr rfl
    intro nu _
    apply congrArg (fun z => C (g mu nu)*Matrix.trace z)
    exact actual_jj_two_low ii (pairStream mu nu)
  rw [hh]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.of_apply,lowFirstMatrix,
    Finset.mul_sum,← mul_assoc,Fintype.sum_prod_type,Prod.swap,firstX]
  exact sum_pair_shuffle (fun (mu nu : ι) (a b : c) =>
    (C (g mu nu) * firstX (a,b) mu * firstX (b,a) nu : Low (R := R) (A := c×c) (ι := ι)))

end

end YMEYM.CayleyKineticQuadratic20261014

