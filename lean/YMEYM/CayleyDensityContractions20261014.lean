import Mathlib.Logic.Equiv.Fin.Basic
import YMEYM.CayleyContractedDensity20261014
import YMEYM.TwoClosedInvariantHilbert20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyDensityContractions20261014.lean`.
Original SHA-256 `822a55260790f7e5783c1d2453b53afd2d896f46d5dcc131f9ff30eaa42869b4`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators

namespace YMEYM.CayleyDensityContractions20261014

open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TwoClosedInvariantHilbert20261014
open YMEYM.CayleyContractedDensity20261014

noncomputable section

variable {R A ι : Type*} [CommRing R]

inductive JetFactor (A : Type*)
  | field : A → JetFactor A
  | first : A → JetFactor A
  | second : A → JetFactor A

def wordRank : List (JetFactor A) → ℕ
  | [] => 0
  | .field _::fs => wordRank fs
  | .first _::fs => wordRank fs+1
  | .second _::fs => wordRank fs+2

def wordValue : List (JetFactor A) → (ℕ → ι) → Jet (R := R) (A := A) (ι := ι)
  | [], _ => 1
  | .field a::fs, x => phi a*wordValue fs x
  | .first a::fs, x => v a (x 0)*wordValue fs (fun k => x (k+1))
  | .second a::fs, x => w a (x 0) (x 1)*wordValue fs (fun k => x (k+2))

theorem wordRank_append (fs gs : List (JetFactor A)) : wordRank (fs++gs)=wordRank fs+wordRank gs := by
  induction fs with
  | nil => simp [wordRank]
  | cons f fs ih => cases f <;> simp [wordRank,ih] <;> omega

theorem wordValue_append (fs gs : List (JetFactor A)) (x : ℕ → ι) :
    wordValue (R := R) (fs++gs) x=wordValue fs x*wordValue gs (fun k => x (k+wordRank fs)) := by
  induction fs generalizing x with
  | nil => simp [wordValue,wordRank]
  | cons f fs ih =>
    cases f <;> simp only [List.cons_append,wordValue,wordRank,ih,mul_assoc]
    all_goals congr 2

theorem wordValue_congr (fs : List (JetFactor A)) (x y : ℕ → ι)
    (h : ∀ k, k<wordRank fs → x k=y k) : wordValue (R := R) fs x=wordValue fs y := by
  induction fs generalizing x y with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | field a =>
      simp only [wordValue]
      rw [ih x y (by simpa only [wordRank] using h)]
    | first a =>
      simp only [wordValue]
      rw [h 0 (by simp [wordRank]),ih _ _ (by intro k hk; exact h (k+1) (by simpa [wordRank] using hk))]
    | second a =>
      simp only [wordValue]
      rw [h 0 (by simp [wordRank]),h 1 (by simp [wordRank]),
        ih _ _ (by intro k hk; exact h (k+2) (by simpa [wordRank] using hk))]

def wordExpression : (fs : List (JetFactor A)) → ContractionExpr R A (wordRank fs)
  | [] => .constant 1
  | .field a::fs => .field a (wordExpression fs)
  | .first a::fs => .vector a (wordExpression fs)
  | .second a::fs => .second a (wordExpression fs)

variable [Fintype ι]

theorem wordExpression_eval (g : ι → ι → R) (fs : List (JetFactor A)) (x : ℕ → ι) :
    embed (evalTensor g (wordExpression (R := R) fs) (fun k => x k.val))=wordValue fs x := by
  induction fs generalizing x with
  | nil => simp [wordExpression,wordValue,evalTensor]
  | cons f fs ih =>
    cases f with
    | field a =>
      simp only [wordExpression,wordValue,evalTensor,map_mul,fieldX,embed_X,lowJet]
      exact congrArg (fun z => phi a*z) (ih x)
    | first a =>
      simp only [wordExpression,wordValue,evalTensor,map_mul,firstX,embed_X,lowJet]
      exact congrArg (fun z => v a (x 0)*z) (ih (fun k => x (k+1)))
    | second a =>
      simp only [wordExpression,wordValue,evalTensor,map_mul,secondX,embed_X,lowJet]
      exact congrArg (fun z => w a (x 0) (x 1)*z) (ih (fun k => x (k+2)))

structure TensorTerm (R A : Type*) (n : ℕ) where
  factors : List (JetFactor A)
  rank_eq : wordRank factors=n
  layout : Fin n ≃ Fin n
  coefficient : R

def permutedStream {n : ℕ} (p : Fin n ≃ Fin n) (x : ℕ → ι) (k : ℕ) : ι :=
  if hk : k<n then x (p ⟨k,hk⟩).val else x k

def termValue {n : ℕ} (t : TensorTerm R A n) (x : ℕ → ι) : Jet (R := R) (A := A) (ι := ι) :=
  MvPolynomial.C t.coefficient*wordValue t.factors (permutedStream t.layout x)

def termExpression {n : ℕ} (t : TensorTerm R A n) : ContractionExpr R A n :=
  scaleExpression t.coefficient (.permute t.layout (t.rank_eq ▸ wordExpression t.factors))

theorem termExpression_eval (g : ι → ι → R) {n : ℕ} (t : TensorTerm R A n) (x : ℕ → ι) :
    embed (evalTensor g (termExpression t) (fun k => x k.val))=termValue t x := by
  rcases t with ⟨fs,hr,p,r⟩
  cases hr
  simp only [termExpression,termValue,scaleExpression_eval,map_mul,evalTensor]
  have hc : embed (MvPolynomial.C r : Low (R := R) (A := A) (ι := ι))=MvPolynomial.C r := embed.commutes r
  rw [hc]
  have he : ((fun k : Fin (wordRank fs) => x k.val) ∘ p)=
      (fun k : Fin (wordRank fs) => permutedStream p x k.val) := by
    funext k
    simp [permutedStream,k.isLt]
  rw [he,wordExpression_eval]

def blockLayout {n m : ℕ} (p : Fin n ≃ Fin n) (q : Fin m ≃ Fin m) : Fin (n+m) ≃ Fin (n+m) :=
  (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).symm.trans
    ((Equiv.sumCongr p q).trans (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)))

theorem blockLayout_left {n m : ℕ} (p : Fin n ≃ Fin n) (q : Fin m ≃ Fin m) (k : Fin n) :
    blockLayout p q (Fin.castAdd m k)=Fin.castAdd m (p k) := by
  simp [blockLayout]

theorem blockLayout_right {n m : ℕ} (p : Fin n ≃ Fin n) (q : Fin m ≃ Fin m) (k : Fin m) :
    blockLayout p q (Fin.natAdd n k)=Fin.natAdd n (q k) := by
  simp [blockLayout]

def termProduct {n m : ℕ} (t : TensorTerm R A n) (u : TensorTerm R A m) : TensorTerm R A (n+m) where
  factors := t.factors++u.factors
  rank_eq := by rw [wordRank_append,t.rank_eq,u.rank_eq]
  layout := blockLayout t.layout u.layout
  coefficient := t.coefficient*u.coefficient

omit [Fintype ι] in
theorem termProduct_value {n m : ℕ} (t : TensorTerm R A n) (u : TensorTerm R A m) (x : ℕ → ι) :
    termValue (termProduct t u) x=termValue t x*termValue u (fun k => x (k+n)) := by
  simp only [termValue,termProduct,wordValue_append,map_mul]
  have hl : wordValue (R := R) t.factors (permutedStream (blockLayout t.layout u.layout) x)=
      wordValue t.factors (permutedStream t.layout x) := by
    apply wordValue_congr
    intro k hk
    have hkn : k<n := by simpa [t.rank_eq] using hk
    have hsum : k<n+m := by omega
    simp only [permutedStream,dite_eq_left hkn,dite_eq_left hsum]
    exact congrArg x (congrArg Fin.val (blockLayout_left t.layout u.layout ⟨k,hkn⟩))
  have hr : wordValue (R := R) u.factors (fun k => permutedStream (blockLayout t.layout u.layout) x (k+wordRank t.factors))=
      wordValue u.factors (permutedStream u.layout (fun k => x (k+n))) := by
    apply wordValue_congr
    intro k hk
    have hkm : k<m := by simpa [u.rank_eq] using hk
    have hsum : k+n<n+m := by omega
    simp only [t.rank_eq,permutedStream,dite_eq_left hkm,dite_eq_left hsum]
    have hh := congrArg Fin.val (blockLayout_right t.layout u.layout ⟨k,hkm⟩)
    simpa [Nat.add_comm] using congrArg x hh
  rw [hl,hr]
  ring1

abbrev TensorPolynomial (R A : Type*) (n : ℕ) := List (TensorTerm R A n)

def polynomialValue {n : ℕ} (f : TensorPolynomial R A n) (x : ℕ → ι) : Jet (R := R) (A := A) (ι := ι) :=
  (f.map fun t => termValue t x).sum

def termScale {n : ℕ} (r : R) (t : TensorTerm R A n) : TensorTerm R A n :=
  {t with coefficient := r*t.coefficient}

def polynomialScale {n : ℕ} (r : R) (f : TensorPolynomial R A n) : TensorPolynomial R A n := f.map (termScale r)

def polynomialProduct {n m : ℕ} (f : TensorPolynomial R A n) (h : TensorPolynomial R A m) : TensorPolynomial R A (n+m) :=
  f.flatMap fun t => h.map (termProduct t)

def termPermute {n : ℕ} (p : Fin n ≃ Fin n) (t : TensorTerm R A n) : TensorTerm R A n :=
  {t with layout := t.layout.trans p}

def polynomialPermute {n : ℕ} (p : Fin n ≃ Fin n) (f : TensorPolynomial R A n) : TensorPolynomial R A n := f.map (termPermute p)

omit [Fintype ι] in
theorem polynomialValue_append {n : ℕ} (f h : TensorPolynomial R A n) (x : ℕ → ι) :
    polynomialValue (f++h) x=polynomialValue f x+polynomialValue h x := by
  simp [polynomialValue]

omit [Fintype ι] in
theorem polynomialScale_value {n : ℕ} (r : R) (f : TensorPolynomial R A n) (x : ℕ → ι) :
    polynomialValue (polynomialScale r f) x=MvPolynomial.C r*polynomialValue f x := by
  induction f with
  | nil => simp [polynomialScale,polynomialValue]
  | cons t f ih =>
    change termValue (termScale r t) x+polynomialValue (polynomialScale r f) x=
      MvPolynomial.C r*(termValue t x+polynomialValue f x)
    rw [ih]
    simp only [termValue,termScale,map_mul]
    ring1

omit [Fintype ι] in
theorem termProduct_map_value {n m : ℕ} (t : TensorTerm R A n) (h : TensorPolynomial R A m) (x : ℕ → ι) :
    polynomialValue (h.map (termProduct t)) x=termValue t x*polynomialValue h (fun k => x (k+n)) := by
  induction h with
  | nil => simp [polynomialValue]
  | cons u h ih =>
    change termValue (termProduct t u) x+polynomialValue (h.map (termProduct t)) x=
      termValue t x*(termValue u (fun k => x (k+n))+polynomialValue h (fun k => x (k+n)))
    rw [termProduct_value,ih]
    ring1

omit [Fintype ι] in
theorem polynomialProduct_value {n m : ℕ} (f : TensorPolynomial R A n) (h : TensorPolynomial R A m) (x : ℕ → ι) :
    polynomialValue (polynomialProduct f h) x=polynomialValue f x*polynomialValue h (fun k => x (k+n)) := by
  induction f with
  | nil => simp [polynomialProduct,polynomialValue]
  | cons t f ih =>
    change polynomialValue ((h.map (termProduct t))++polynomialProduct f h) x=
      (termValue t x+polynomialValue f x)*polynomialValue h (fun k => x (k+n))
    rw [polynomialValue_append,termProduct_map_value,ih]
    ring1

omit [Fintype ι] in
theorem termPermute_value {n : ℕ} (p : Fin n ≃ Fin n) (t : TensorTerm R A n) (x : ℕ → ι) :
    termValue (termPermute p t) x=termValue t (permutedStream p x) := by
  simp only [termValue,termPermute]
  congr 1
  apply wordValue_congr
  intro k hk
  have hkn : k<n := by simpa [t.rank_eq] using hk
  simp [permutedStream,hkn,(t.layout ⟨k,hkn⟩).isLt]

omit [Fintype ι] in
theorem polynomialPermute_value {n : ℕ} (p : Fin n ≃ Fin n) (f : TensorPolynomial R A n) (x : ℕ → ι) :
    polynomialValue (polynomialPermute p f) x=polynomialValue f (permutedStream p x) := by
  induction f with
  | nil => simp [polynomialPermute,polynomialValue]
  | cons t f ih =>
    change termValue (termPermute p t) x+polynomialValue (polynomialPermute p f) x=
      termValue t (permutedStream p x)+polynomialValue f (permutedStream p x)
    rw [termPermute_value,ih]

omit [Fintype ι] in
theorem polynomialValue_flatMap {β : Type*} {n : ℕ} (bs : List β)
    (f : β → TensorPolynomial R A n) (x : ℕ → ι) :
    polynomialValue (bs.flatMap f) x=(bs.map fun b => polynomialValue (f b) x).sum := by
  induction bs with
  | nil => simp [polynomialValue]
  | cons b bs ih =>
    simp only [List.flatMap_cons,polynomialValue_append,List.map_cons,List.sum_cons,ih]

def polynomialSum {β : Type*} {n : ℕ} (s : Finset β) (f : β → TensorPolynomial R A n) : TensorPolynomial R A n :=
  s.toList.flatMap f

omit [Fintype ι] in
theorem polynomialSum_value {β : Type*} {n : ℕ} (s : Finset β) (f : β → TensorPolynomial R A n) (x : ℕ → ι) :
    polynomialValue (polynomialSum s f) x=∑ b ∈ s, polynomialValue (f b) x := by
  rw [polynomialSum,polynomialValue_flatMap]
  exact Finset.sum_map_toList s _

def polynomialExpression {n : ℕ} (a : A) (f : TensorPolynomial R A n) : ContractionExpr R A n :=
  sumExpressionList a (f.map termExpression)

theorem polynomialExpression_eval (g : ι → ι → R) {n : ℕ} (a : A) (f : TensorPolynomial R A n) (x : ℕ → ι) :
    embed (evalTensor g (polynomialExpression a f) (fun k => x k.val))=polynomialValue f x := by
  induction f with
  | nil => simp [polynomialExpression,sumExpressionList,zeroExpression_eval,polynomialValue]
  | cons t f ih =>
    simp only [polynomialExpression,List.map_cons,sumExpressionList,evalTensor,map_add,
      termExpression_eval,polynomialValue,List.sum_cons]
    exact congrArg (fun z => termValue t x+z) ih

def constantPolynomial (r : R) : TensorPolynomial R A 0 :=
  [⟨[],rfl,Equiv.refl _,r⟩]

def fieldPolynomial (a : A) : TensorPolynomial R A 0 :=
  [⟨[.field a],rfl,Equiv.refl _,1⟩]

def firstPolynomial (a : A) : TensorPolynomial R A 1 :=
  [⟨[.first a],rfl,Equiv.refl _,1⟩]

def secondPolynomial (a : A) : TensorPolynomial R A 2 :=
  [⟨[.second a],rfl,Equiv.refl _,1⟩]

omit [Fintype ι] in
theorem primitivePolynomial_values (r : R) (a : A) (x : ℕ → ι) :
    polynomialValue (constantPolynomial (A := A) r) x=MvPolynomial.C r ∧
    polynomialValue (fieldPolynomial (R := R) a) x=phi a ∧
    polynomialValue (firstPolynomial (R := R) a) x=v a (x 0) ∧
    polynomialValue (secondPolynomial (R := R) a) x=w a (x 0) (x 1) := by
  simp [polynomialValue,constantPolynomial,fieldPolynomial,firstPolynomial,secondPolynomial,
    termValue,wordValue,permutedStream]

omit [Fintype ι] in
@[simp] theorem constantPolynomial_value (r : R) (x : ℕ → ι) :
    polynomialValue (constantPolynomial (A := A) r) x=MvPolynomial.C r := by
  simp [polynomialValue,constantPolynomial,termValue,wordValue]

omit [Fintype ι] in
@[simp] theorem fieldPolynomial_value (a : A) (x : ℕ → ι) :
    polynomialValue (fieldPolynomial (R := R) a) x=phi a := (primitivePolynomial_values 1 a x).2.1

omit [Fintype ι] in
@[simp] theorem firstPolynomial_value (a : A) (x : ℕ → ι) :
    polynomialValue (firstPolynomial (R := R) a) x=v a (x 0) := (primitivePolynomial_values 1 a x).2.2.1

omit [Fintype ι] in
@[simp] theorem secondPolynomial_value (a : A) (x : ℕ → ι) :
    polynomialValue (secondPolynomial (R := R) a) x=w a (x 0) (x 1) := (primitivePolynomial_values 1 a x).2.2.2

section TensorMatrices

variable {c : Type*} [Fintype c]

local instance : DecidableEq c := Classical.decEq c

abbrev MatrixTensorPolynomial (R c : Type*) (n : ℕ) := c → c → TensorPolynomial R (c×c) n

def matrixPolynomialValue {n : ℕ} (f : MatrixTensorPolynomial R c n) (x : ℕ → ι) : FieldMatrix (R := R) (c := c) (ι := ι) :=
  Matrix.of fun a b => polynomialValue (f a b) x

def matrixPolynomialScale {n : ℕ} (r : R) (f : MatrixTensorPolynomial R c n) : MatrixTensorPolynomial R c n :=
  fun a b => polynomialScale r (f a b)

def matrixPolynomialAdd {n : ℕ} (f h : MatrixTensorPolynomial R c n) : MatrixTensorPolynomial R c n :=
  fun a b => f a b++h a b

def matrixPolynomialPermute {n : ℕ} (p : Fin n ≃ Fin n) (f : MatrixTensorPolynomial R c n) : MatrixTensorPolynomial R c n :=
  fun a b => polynomialPermute p (f a b)

def matrixPolynomialProduct {n m : ℕ} (f : MatrixTensorPolynomial R c n) (h : MatrixTensorPolynomial R c m) : MatrixTensorPolynomial R c (n+m) :=
  fun a b => polynomialSum Finset.univ fun k => polynomialProduct (f a k) (h k b)

def matrixPolynomialSum {β : Type*} {n : ℕ} (s : Finset β) (f : β → MatrixTensorPolynomial R c n) : MatrixTensorPolynomial R c n :=
  fun a b => polynomialSum s fun z => f z a b

omit [Fintype ι] [Fintype c] in
theorem matrixPolynomialScale_value {n : ℕ} (r : R) (f : MatrixTensorPolynomial R c n) (x : ℕ → ι) :
    matrixPolynomialValue (matrixPolynomialScale r f) x=r • matrixPolynomialValue f x := by
  apply Matrix.ext
  intro a b
  simp only [matrixPolynomialValue,matrixPolynomialScale,polynomialScale_value,Matrix.of_apply,
    Matrix.smul_apply,Algebra.smul_def,MvPolynomial.algebraMap_eq]

omit [Fintype ι] [Fintype c] in
theorem matrixPolynomialAdd_value {n : ℕ} (f h : MatrixTensorPolynomial R c n) (x : ℕ → ι) :
    matrixPolynomialValue (matrixPolynomialAdd f h) x=matrixPolynomialValue f x+matrixPolynomialValue h x := by
  apply Matrix.ext
  intro a b
  exact polynomialValue_append _ _ _

omit [Fintype ι] [Fintype c] in
theorem matrixPolynomialPermute_value {n : ℕ} (p : Fin n ≃ Fin n) (f : MatrixTensorPolynomial R c n) (x : ℕ → ι) :
    matrixPolynomialValue (matrixPolynomialPermute p f) x=matrixPolynomialValue f (permutedStream p x) := by
  apply Matrix.ext
  intro a b
  exact polynomialPermute_value _ _ _

omit [Fintype ι] in
theorem matrixPolynomialProduct_value {n m : ℕ} (f : MatrixTensorPolynomial R c n) (h : MatrixTensorPolynomial R c m) (x : ℕ → ι) :
    matrixPolynomialValue (matrixPolynomialProduct f h) x=matrixPolynomialValue f x*matrixPolynomialValue h (fun k => x (k+n)) := by
  apply Matrix.ext
  intro a b
  simp only [matrixPolynomialValue,matrixPolynomialProduct,Matrix.of_apply,Matrix.mul_apply,
    polynomialSum_value,polynomialProduct_value]

omit [Fintype ι] [Fintype c] in
theorem matrixPolynomialSum_value {β : Type*} {n : ℕ} (s : Finset β) (f : β → MatrixTensorPolynomial R c n) (x : ℕ → ι) :
    matrixPolynomialValue (matrixPolynomialSum s f) x=∑ b ∈ s, matrixPolynomialValue (f b) x := by
  apply Matrix.ext
  intro a b
  simp only [matrixPolynomialValue,matrixPolynomialSum,Matrix.of_apply,Matrix.sum_apply,polynomialSum_value]

def zeroMatrixPolynomial (n : ℕ) : MatrixTensorPolynomial R c n := fun _ _ => []

def identityPolynomial : MatrixTensorPolynomial R c 0 := fun a b => constantPolynomial (if a=b then 1 else 0)

def pionPolynomial : MatrixTensorPolynomial R c 0 := fun a b => fieldPolynomial (a,b)

def firstMatrixPolynomial : MatrixTensorPolynomial R c 1 := fun a b => firstPolynomial (a,b)

def secondMatrixPolynomial : MatrixTensorPolynomial R c 2 := fun a b => secondPolynomial (a,b)

omit [Fintype ι] [Fintype c] in
theorem zeroMatrixPolynomial_value (n : ℕ) (x : ℕ → ι) :
    matrixPolynomialValue (zeroMatrixPolynomial (R := R) (c := c) n) x=0 := by
  apply Matrix.ext
  intro a b
  rfl

omit [Fintype ι] [Fintype c] in
theorem identityPolynomial_value (x : ℕ → ι) :
    matrixPolynomialValue (identityPolynomial (R := R) (c := c)) x=1 := by
  apply Matrix.ext
  intro a b
  simp [matrixPolynomialValue,identityPolynomial,Matrix.one_apply]

omit [Fintype ι] [Fintype c] in
theorem pionPolynomial_value (x : ℕ → ι) :
    matrixPolynomialValue (pionPolynomial (R := R) (c := c)) x=pionMatrix := by
  apply Matrix.ext
  intro a b
  exact fieldPolynomial_value _ _

omit [Fintype ι] [Fintype c] in
theorem firstMatrixPolynomial_value (x : ℕ → ι) :
    matrixPolynomialValue (firstMatrixPolynomial (R := R) (c := c)) x=firstMatrix (x 0) := by
  apply Matrix.ext
  intro a b
  exact firstPolynomial_value _ _

omit [Fintype ι] [Fintype c] in
theorem secondMatrixPolynomial_value (x : ℕ → ι) :
    matrixPolynomialValue (secondMatrixPolynomial (R := R) (c := c)) x=secondMatrix (x 0) (x 1) := by
  apply Matrix.ext
  intro a b
  exact secondPolynomial_value _ _

def pionPowerPolynomial : ℕ → MatrixTensorPolynomial R c 0
  | 0 => identityPolynomial
  | n+1 => matrixPolynomialProduct (pionPowerPolynomial n) pionPolynomial

omit [Fintype ι] in
theorem pionPowerPolynomial_value (n : ℕ) (x : ℕ → ι) :
    matrixPolynomialValue (pionPowerPolynomial (R := R) (c := c) n) x=pionMatrix^n := by
  induction n with
  | zero => rw [pionPowerPolynomial,identityPolynomial_value,pow_zero]
  | succ n ih => rw [pionPowerPolynomial,matrixPolynomialProduct_value,ih,pionPolynomial_value,pow_succ]

def powerResponsePolynomial : ℕ → MatrixTensorPolynomial R c 1
  | 0 => zeroMatrixPolynomial 1
  | n+1 => matrixPolynomialAdd (matrixPolynomialProduct (powerResponsePolynomial n) pionPolynomial)
      (matrixPolynomialProduct (pionPowerPolynomial n) firstMatrixPolynomial)

omit [Fintype ι] in
theorem powerResponsePolynomial_value (n : ℕ) (x : ℕ → ι) :
    matrixPolynomialValue (powerResponsePolynomial (R := R) (c := c) n) x=powerResponse pionMatrix (firstMatrix (x 0)) n := by
  induction n with
  | zero => rw [powerResponsePolynomial,zeroMatrixPolynomial_value]; rfl
  | succ n ih =>
    simp only [powerResponsePolynomial,matrixPolynomialAdd_value,matrixPolynomialProduct_value,
      ih,pionPolynomial_value,pionPowerPolynomial_value,firstMatrixPolynomial_value,powerResponse,Nat.zero_add]

def currentPolynomial (ii : R) (n : ℕ) : MatrixTensorPolynomial R c 1 :=
  matrixPolynomialSum (Finset.antidiagonal n) fun kl => matrixPolynomialScale ((-ii)^kl.1*ii^kl.2)
    (matrixPolynomialProduct (matrixPolynomialProduct (pionPowerPolynomial kl.1) firstMatrixPolynomial) (pionPowerPolynomial kl.2))

omit [Fintype ι] in
theorem currentPolynomial_value (ii : R) (n : ℕ) (x : ℕ → ι) :
    matrixPolynomialValue (currentPolynomial (c := c) ii n) x=currentCoefficient ii n (x 0) := by
  simp only [currentPolynomial,matrixPolynomialSum_value,matrixPolynomialScale_value,
    matrixPolynomialProduct_value,pionPowerPolynomial_value,firstMatrixPolynomial_value,currentCoefficient,Nat.add_zero]

def fullCurrentPolynomial (ii : R) : ℕ → MatrixTensorPolynomial R c 1
  | 0 => zeroMatrixPolynomial 1
  | n+1 => currentPolynomial ii n

omit [Fintype ι] in
theorem fullCurrentPolynomial_value (ii : R) (n : ℕ) (x : ℕ → ι) :
    matrixPolynomialValue (fullCurrentPolynomial (c := c) ii n) x=fullCurrentCoefficient ii n (x 0) := by
  cases n with
  | zero => rw [fullCurrentPolynomial,zeroMatrixPolynomial_value]; rfl
  | succ n => exact currentPolynomial_value ii n x

def swapTwo : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

def derivativeCurrentPolynomial (ii : R) : ℕ → MatrixTensorPolynomial R c 2
  | 0 => zeroMatrixPolynomial 2
  | n+1 => matrixPolynomialSum (Finset.antidiagonal n) fun kl => matrixPolynomialScale ((-ii)^kl.1*ii^kl.2)
      (matrixPolynomialAdd
        (matrixPolynomialAdd
          (matrixPolynomialProduct (matrixPolynomialProduct (powerResponsePolynomial kl.1) firstMatrixPolynomial) (pionPowerPolynomial kl.2))
          (matrixPolynomialProduct (matrixPolynomialProduct (pionPowerPolynomial kl.1) secondMatrixPolynomial) (pionPowerPolynomial kl.2)))
        (matrixPolynomialPermute swapTwo
          (matrixPolynomialProduct (matrixPolynomialProduct (pionPowerPolynomial kl.1) firstMatrixPolynomial) (powerResponsePolynomial kl.2))))

omit [Fintype ι] in
theorem derivativeCurrentPolynomial_value (ii : R) (n : ℕ) (x : ℕ → ι) :
    matrixPolynomialValue (derivativeCurrentPolynomial (c := c) ii n) x=
      derivativeCurrentCoefficient ii n (x 0) (x 1) := by
  cases n with
  | zero => rw [derivativeCurrentPolynomial,zeroMatrixPolynomial_value]; rfl
  | succ n =>
    rw [derivativeCurrentPolynomial,matrixPolynomialSum_value]
    apply Finset.sum_congr rfl
    intro kl _
    rw [matrixPolynomialScale_value]
    simp only [matrixPolynomialAdd_value,matrixPolynomialProduct_value,matrixPolynomialPermute_value,
      powerResponsePolynomial_value,pionPowerPolynomial_value,firstMatrixPolynomial_value,secondMatrixPolynomial_value,
      Nat.add_zero,Nat.zero_add]
    simp [permutedStream,swapTwo,smul_add,add_mul,mul_assoc]

def covariantCurrentPolynomial (ii : R) (n : ℕ) : MatrixTensorPolynomial R c 2 :=
  matrixPolynomialAdd (derivativeCurrentPolynomial ii n) (matrixPolynomialScale ii
    (matrixPolynomialSum (Finset.antidiagonal n) fun kl =>
      matrixPolynomialAdd
        (matrixPolynomialProduct (fullCurrentPolynomial ii kl.1) (fullCurrentPolynomial ii kl.2))
        (matrixPolynomialScale (-1)
          (matrixPolynomialPermute swapTwo (matrixPolynomialProduct (fullCurrentPolynomial ii kl.1) (fullCurrentPolynomial ii kl.2))))))

omit [Fintype ι] in
theorem covariantCurrentPolynomial_value (ii : R) (n : ℕ) (x : ℕ → ι) :
    matrixPolynomialValue (covariantCurrentPolynomial (c := c) ii n) x=
      covariantCurrentCoefficient ii n (x 0) (x 1) := by
  simp only [covariantCurrentPolynomial,matrixPolynomialAdd_value,matrixPolynomialScale_value,
    matrixPolynomialSum_value,matrixPolynomialProduct_value,matrixPolynomialPermute_value,
    fullCurrentPolynomial_value,derivativeCurrentPolynomial_value,covariantCurrentCoefficient,Nat.zero_add,
    neg_smul,one_smul,sub_eq_add_neg]
  simp [permutedStream,swapTwo]

abbrev MatrixTensorSeries (R c : Type*) (n : ℕ) := ℕ → MatrixTensorPolynomial R c n

def tensorSeriesProduct {n m : ℕ} (f : MatrixTensorSeries R c n) (h : MatrixTensorSeries R c m) : MatrixTensorSeries R c (n+m) :=
  fun degree => matrixPolynomialSum (Finset.antidiagonal degree) fun kl => matrixPolynomialProduct (f kl.1) (h kl.2)

omit [Fintype ι] in
theorem tensorSeriesProduct_value {n m : ℕ} (f : MatrixTensorSeries R c n) (h : MatrixTensorSeries R c m)
    (ff hh : (ℕ → ι) → FieldSeries (R := R) (c := c) (ι := ι))
    (hf : ∀ degree x, matrixPolynomialValue (f degree) x=PowerSeries.coeff degree (ff x))
    (hhyp : ∀ degree x, matrixPolynomialValue (h degree) x=PowerSeries.coeff degree (hh x))
    (degree : ℕ) (x : ℕ → ι) :
    matrixPolynomialValue (tensorSeriesProduct f h degree) x=
      PowerSeries.coeff degree (ff x*hh (fun k => x (k+n))) := by
  rw [tensorSeriesProduct,matrixPolynomialSum_value,PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro kl _
  rw [matrixPolynomialProduct_value,hf,hhyp]

omit [Fintype ι] in
theorem actual_current_polynomial_series (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (x : ℕ → ι) : matrixPolynomialValue (fullCurrentPolynomial (c := c) ii n) x=
      PowerSeries.coeff n (actualCurrent ii half (x 0)) := by
  rw [fullCurrentPolynomial_value,actual_current_coefficient_all ii half hii hhalf]

omit [Fintype ι] in
theorem actual_dj_polynomial_series (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (x : ℕ → ι) : matrixPolynomialValue (covariantCurrentPolynomial (c := c) ii n) x=
      PowerSeries.coeff n (actualCovariantCurrent ii half (x 0) (x 1)) := by
  rw [covariantCurrentPolynomial_value,actual_secondjet_coefficient ii half hii hhalf]

def jjSeries (ii : R) : MatrixTensorSeries R c 2 :=
  tensorSeriesProduct (fullCurrentPolynomial ii) (fullCurrentPolynomial ii)

def ddSeries (ii : R) : MatrixTensorSeries R c 4 :=
  tensorSeriesProduct (covariantCurrentPolynomial ii) (covariantCurrentPolynomial ii)

def ddjSeries (ii : R) : MatrixTensorSeries R c 5 :=
  tensorSeriesProduct (ddSeries ii) (fullCurrentPolynomial ii)

def ddjjSeries (ii : R) : MatrixTensorSeries R c 6 :=
  tensorSeriesProduct (ddjSeries ii) (fullCurrentPolynomial ii)

def jjjSeries (ii : R) : MatrixTensorSeries R c 3 :=
  tensorSeriesProduct (jjSeries ii) (fullCurrentPolynomial ii)

def jjjjSeries (ii : R) : MatrixTensorSeries R c 4 :=
  tensorSeriesProduct (jjjSeries ii) (fullCurrentPolynomial ii)

def jjjjjSeries (ii : R) : MatrixTensorSeries R c 5 :=
  tensorSeriesProduct (jjjjSeries ii) (fullCurrentPolynomial ii)

def sixJSeries (ii : R) : MatrixTensorSeries R c 6 :=
  tensorSeriesProduct (jjjjjSeries ii) (fullCurrentPolynomial ii)

omit [Fintype ι] in
theorem jjSeries_value (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (x : ℕ → ι) : matrixPolynomialValue (jjSeries (c := c) ii n) x=
      PowerSeries.coeff n (actualCurrent ii half (x 0)*actualCurrent ii half (x 1)) :=
  tensorSeriesProduct_value _ _ _ _ (actual_current_polynomial_series ii half hii hhalf)
    (actual_current_polynomial_series ii half hii hhalf) n x

omit [Fintype ι] in
theorem ddSeries_value (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (x : ℕ → ι) : matrixPolynomialValue (ddSeries (c := c) ii n) x=
      PowerSeries.coeff n (actualCovariantCurrent ii half (x 0) (x 1)*actualCovariantCurrent ii half (x 2) (x 3)) :=
  tensorSeriesProduct_value _ _ _ _ (actual_dj_polynomial_series ii half hii hhalf)
    (actual_dj_polynomial_series ii half hii hhalf) n x

omit [Fintype ι] in
theorem ddjSeries_value (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (x : ℕ → ι) : matrixPolynomialValue (ddjSeries (c := c) ii n) x=
      PowerSeries.coeff n (actualCovariantCurrent ii half (x 0) (x 1)*actualCovariantCurrent ii half (x 2) (x 3)*
        actualCurrent ii half (x 4)) :=
  tensorSeriesProduct_value _ _ _ _ (ddSeries_value ii half hii hhalf)
    (actual_current_polynomial_series ii half hii hhalf) n x

omit [Fintype ι] in
theorem ddjjSeries_value (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (x : ℕ → ι) : matrixPolynomialValue (ddjjSeries (c := c) ii n) x=
      PowerSeries.coeff n (actualCovariantCurrent ii half (x 0) (x 1)*actualCovariantCurrent ii half (x 2) (x 3)*
        actualCurrent ii half (x 4)*actualCurrent ii half (x 5)) :=
  tensorSeriesProduct_value _ _ _ _ (ddjSeries_value ii half hii hhalf)
    (actual_current_polynomial_series ii half hii hhalf) n x

omit [Fintype ι] in
theorem jjjSeries_value (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (x : ℕ → ι) : matrixPolynomialValue (jjjSeries (c := c) ii n) x=
      PowerSeries.coeff n (actualCurrent ii half (x 0)*actualCurrent ii half (x 1)*actualCurrent ii half (x 2)) :=
  tensorSeriesProduct_value _ _ _ _ (jjSeries_value ii half hii hhalf)
    (actual_current_polynomial_series ii half hii hhalf) n x

omit [Fintype ι] in
theorem jjjjSeries_value (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (x : ℕ → ι) : matrixPolynomialValue (jjjjSeries (c := c) ii n) x=
      PowerSeries.coeff n (actualCurrent ii half (x 0)*actualCurrent ii half (x 1)*actualCurrent ii half (x 2)*
        actualCurrent ii half (x 3)) :=
  tensorSeriesProduct_value _ _ _ _ (jjjSeries_value ii half hii hhalf)
    (actual_current_polynomial_series ii half hii hhalf) n x

omit [Fintype ι] in
theorem jjjjjSeries_value (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (x : ℕ → ι) : matrixPolynomialValue (jjjjjSeries (c := c) ii n) x=
      PowerSeries.coeff n (actualCurrent ii half (x 0)*actualCurrent ii half (x 1)*actualCurrent ii half (x 2)*
        actualCurrent ii half (x 3)*actualCurrent ii half (x 4)) :=
  tensorSeriesProduct_value _ _ _ _ (jjjjSeries_value ii half hii hhalf)
    (actual_current_polynomial_series ii half hii hhalf) n x

omit [Fintype ι] in
theorem sixJSeries_value (ii half : R) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (n : ℕ) (x : ℕ → ι) : matrixPolynomialValue (sixJSeries (c := c) ii n) x=
      PowerSeries.coeff n (actualCurrent ii half (x 0)*actualCurrent ii half (x 1)*actualCurrent ii half (x 2)*
        actualCurrent ii half (x 3)*actualCurrent ii half (x 4)*actualCurrent ii half (x 5)) :=
  tensorSeriesProduct_value _ _ _ _ (jjjjjSeries_value ii half hii hhalf)
    (actual_current_polynomial_series ii half hii hhalf) n x

end TensorMatrices

def scalarExpressionSum : List (ContractionExpr R A 0) → ContractionExpr R A 0
  | [] => .constant 0
  | e::es => .add e (scalarExpressionSum es)

theorem scalarExpressionSum_eval (g : ι → ι → R) (es : List (ContractionExpr R A 0)) :
    generatedLagrangian g (scalarExpressionSum es)=(es.map (generatedLagrangian g)).sum := by
  induction es with
  | nil => simp [generatedLagrangian,scalarExpressionSum,evalTensor]
  | cons e es ih =>
    change generatedLagrangian g e+generatedLagrangian g (scalarExpressionSum es)=_
    rw [ih]
    rfl

def scalarExpressionFinSum {β : Type*} (s : Finset β) (f : β → ContractionExpr R A 0) : ContractionExpr R A 0 :=
  scalarExpressionSum (s.toList.map f)

theorem scalarExpressionFinSum_eval {β : Type*} (g : ι → ι → R) (s : Finset β)
    (f : β → ContractionExpr R A 0) :
    generatedLagrangian g (scalarExpressionFinSum s f)=∑ z ∈ s, generatedLagrangian g (f z) := by
  rw [scalarExpressionFinSum,scalarExpressionSum_eval,List.map_map,Finset.sum_map_toList]
  rfl

def pairStream (mu nu : ι) : ℕ → ι
  | 0 => mu
  | _+1 => nu

omit [Fintype ι] in
theorem pairFrame_eq (mu nu : ι) :
    Fin.cons mu (Fin.cons nu Fin.elim0)=(fun k : Fin 2 => pairStream mu nu k.val) := by
  funext k
  fin_cases k <;> rfl

def sixStream (a b c d e f : ι) : ℕ → ι
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

omit [Fintype ι] in
theorem sixFrame_eq (a b c d e f : ι) :
    Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e (Fin.cons f Fin.elim0)))))=
      (fun k : Fin 6 => sixStream a b c d e f k.val) := by
  funext k
  fin_cases k <;> rfl

theorem permutedPolynomialExpression_eval (g : ι → ι → R) {n : ℕ} (p : Fin n ≃ Fin n)
    (a : A) (f : TensorPolynomial R A n) (x : ℕ → ι) :
    embed (evalTensor g (.permute p (polynomialExpression a f)) (fun k => x k.val))=
      polynomialValue f (permutedStream p x) := by
  simp only [evalTensor]
  have he : ((fun k : Fin n => x k.val) ∘ p)=(fun k : Fin n => permutedStream p x k.val) := by
    funext k
    simp [permutedStream,k.isLt]
  rw [he,polynomialExpression_eval]

def pairContractionExpression (a : A) (f : TensorPolynomial R A 2) : ContractionExpr R A 0 :=
  .contract (polynomialExpression a f)

theorem pairContractionExpression_eval (g : ι → ι → R) (a : A) (f : TensorPolynomial R A 2) :
    embed (generatedLagrangian g (pairContractionExpression a f))=
      ∑ mu, ∑ nu, MvPolynomial.C (g mu nu)*polynomialValue f (pairStream mu nu) := by
  simp only [generatedLagrangian,pairContractionExpression,evalTensor,contractTensor,map_sum,map_mul,embed_C]
  apply Finset.sum_congr rfl
  intro mu _
  apply Finset.sum_congr rfl
  intro nu _
  rw [pairFrame_eq,polynomialExpression_eval]

def sixContractionExpression (p : Fin 6 ≃ Fin 6) (a : A) (f : TensorPolynomial R A 6) : ContractionExpr R A 0 :=
  .contract (.contract (.contract (.permute p (polynomialExpression a f))))

theorem sixContractionExpression_eval (g : ι → ι → R) (p : Fin 6 ≃ Fin 6)
    (a : A) (f : TensorPolynomial R A 6) :
    embed (generatedLagrangian g (sixContractionExpression p a f))=
      ∑ mu, ∑ alpha, ∑ nu, ∑ beta, ∑ rho, ∑ gamma,
        MvPolynomial.C (g mu alpha*g nu beta*g rho gamma)*
          polynomialValue f (permutedStream p (sixStream rho gamma nu beta mu alpha)) := by
  simp only [generatedLagrangian,sixContractionExpression,evalTensor,contractTensor,map_sum,map_mul,embed_C,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mu _
  apply Finset.sum_congr rfl
  intro alpha _
  apply Finset.sum_congr rfl
  intro nu _
  apply Finset.sum_congr rfl
  intro beta _
  apply Finset.sum_congr rfl
  intro rho _
  apply Finset.sum_congr rfl
  intro gamma _
  change MvPolynomial.C (g mu alpha)*(MvPolynomial.C (g nu beta)*(MvPolynomial.C (g rho gamma)*
    embed (evalTensor g (.permute p (polynomialExpression a f))
      (Fin.cons rho (Fin.cons gamma (Fin.cons nu (Fin.cons beta (Fin.cons mu (Fin.cons alpha Fin.elim0)))))))))=_
  rw [sixFrame_eq,permutedPolynomialExpression_eval]
  simp only [mul_assoc]

section ScalarTraces

variable {c : Type*} [Fintype c]

local instance : DecidableEq c := Classical.decEq c

def tracePairExpression (f : MatrixTensorPolynomial R c 2) : ContractionExpr R (c×c) 0 :=
  scalarExpressionFinSum Finset.univ fun a => pairContractionExpression (a,a) (f a a)

theorem tracePairExpression_eval (g : ι → ι → R) (f : MatrixTensorPolynomial R c 2) :
    embed (generatedLagrangian g (tracePairExpression f))=
      ∑ mu, ∑ nu, MvPolynomial.C (g mu nu)*Matrix.trace (matrixPolynomialValue f (pairStream mu nu)) := by
  rw [tracePairExpression,scalarExpressionFinSum_eval,map_sum]
  simp only [pairContractionExpression_eval]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro mu _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro nu _
  rw [← Finset.mul_sum]
  rfl

def traceSixExpression (p : Fin 6 ≃ Fin 6) (f : MatrixTensorPolynomial R c 6) : ContractionExpr R (c×c) 0 :=
  scalarExpressionFinSum Finset.univ fun a => sixContractionExpression p (a,a) (f a a)

theorem traceSixExpression_eval (g : ι → ι → R) (p : Fin 6 ≃ Fin 6) (f : MatrixTensorPolynomial R c 6) :
    embed (generatedLagrangian g (traceSixExpression p f))=
      ∑ mu, ∑ alpha, ∑ nu, ∑ beta, ∑ rho, ∑ gamma,
        MvPolynomial.C (g mu alpha*g nu beta*g rho gamma)*
          Matrix.trace (matrixPolynomialValue f (permutedStream p (sixStream rho gamma nu beta mu alpha))) := by
  rw [traceSixExpression,scalarExpressionFinSum_eval,map_sum]
  simp only [sixContractionExpression_eval]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro mu _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro alpha _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro nu _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro beta _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro rho _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro gamma _
  rw [← Finset.mul_sum]
  rfl

def layoutC1 : Fin 6 ≃ Fin 6 where
  toFun := ![4,2,5,3,0,1]
  invFun := ![4,5,1,3,0,2]
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

def layoutC2 : Fin 6 ≃ Fin 6 where
  toFun := ![4,2,5,0,3,1]
  invFun := ![3,5,1,4,0,2]
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

def layoutT2 : Fin 6 ≃ Fin 6 where
  toFun := ![4,5,2,0,3,1]
  invFun := ![3,5,2,4,0,1]
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

def layoutT3 : Fin 6 ≃ Fin 6 where
  toFun := ![4,5,2,0,1,3]
  invFun := ![3,4,2,5,0,1]
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

def layoutT4 : Fin 6 ≃ Fin 6 := layoutC2

def layoutT5 : Fin 6 ≃ Fin 6 where
  toFun := ![4,2,0,5,3,1]
  invFun := ![2,5,1,4,0,3]
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

def kineticExpression (ii half : R) (n : ℕ) : ContractionExpr R (c×c) 0 :=
  scaleExpression half (tracePairExpression (jjSeries ii n))

def c1Expression (ii : R) (n : ℕ) : ContractionExpr R (c×c) 0 :=
  traceSixExpression layoutC1 (ddjjSeries ii n)

def c2Expression (ii : R) (n : ℕ) : ContractionExpr R (c×c) 0 :=
  traceSixExpression layoutC2 (ddjjSeries ii n)

def t2Expression (ii : R) (n : ℕ) : ContractionExpr R (c×c) 0 :=
  traceSixExpression layoutT2 (sixJSeries ii n)

def t3Expression (ii : R) (n : ℕ) : ContractionExpr R (c×c) 0 :=
  traceSixExpression layoutT3 (sixJSeries ii n)

def t4Expression (ii : R) (n : ℕ) : ContractionExpr R (c×c) 0 :=
  traceSixExpression layoutT4 (sixJSeries ii n)

def t5Expression (ii : R) (n : ℕ) : ContractionExpr R (c×c) 0 :=
  traceSixExpression layoutT5 (sixJSeries ii n)

def l6Expression (ii third : R) (n : ℕ) : ContractionExpr R (c×c) 0 :=
  .add (.add (.add (.add
    (scaleExpression (-(4*third)) (.add (c1Expression ii n) (scaleExpression (-1) (c2Expression ii n))))
    (scaleExpression (-4) (t2Expression ii n)))
    (scaleExpression (8*third) (t3Expression ii n)))
    (scaleExpression (8*third) (t4Expression ii n)))
    (scaleExpression (-(4*third)) (t5Expression ii n))

theorem embed_generated_add (g : ι → ι → R) (e f : ContractionExpr R A 0) :
    embed (generatedLagrangian g (.add e f))=
      embed (generatedLagrangian g e)+embed (generatedLagrangian g f) := map_add embed _ _

theorem embed_generated_scale (g : ι → ι → R) (r : R) (e : ContractionExpr R A 0) :
    embed (generatedLagrangian g (scaleExpression r e))=
      MvPolynomial.C r*embed (generatedLagrangian g e) := by
  simp only [generatedLagrangian,scaleExpression_eval,map_mul,embed_C]

theorem contractedSixSlots_coeff (g : ι → ι → R)
    (f : ι → ι → ι → ι → ι → ι → FieldSeries (R := R) (c := c) (ι := ι)) (n : ℕ) :
    PowerSeries.coeff n (contractedSixSlots g f)=
      ∑ mu, ∑ alpha, ∑ nu, ∑ beta, ∑ rho, ∑ gamma,
        MvPolynomial.C (g mu alpha*g nu beta*g rho gamma)*Matrix.trace (PowerSeries.coeff n (f mu alpha nu beta rho gamma)) := by
  simp only [contractedSixSlots,map_sum,PowerSeries.coeff_smul,traceSeries_coeff]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]

theorem actual_kinetic_density_evaluation (g : ι → ι → R) (ii half : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (n : ℕ) :
    embed (generatedLagrangian g (kineticExpression (c := c) ii half n))=
      PowerSeries.coeff n (literalKinetic ii half g) := by
  rw [kineticExpression,embed_generated_scale,tracePairExpression_eval]
  simp only [jjSeries_value ii half hii hhalf,literalKinetic,PowerSeries.coeff_smul,map_sum,traceSeries_coeff]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  simp only [pairStream]

theorem actual_c1_density_evaluation (g : ι → ι → R) (ii half : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (n : ℕ) :
    embed (generatedLagrangian g (c1Expression (c := c) ii n))=
      PowerSeries.coeff n (literalC1 ii half g) := by
  rw [c1Expression,traceSixExpression_eval,literalC1,contractedSixSlots_coeff]
  simp only [ddjjSeries_value ii half hii hhalf]
  simp [permutedStream,layoutC1,sixStream]

theorem actual_c2_density_evaluation (g : ι → ι → R) (ii half : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (n : ℕ) :
    embed (generatedLagrangian g (c2Expression (c := c) ii n))=
      PowerSeries.coeff n (literalC2 ii half g) := by
  rw [c2Expression,traceSixExpression_eval,literalC2,contractedSixSlots_coeff]
  simp only [ddjjSeries_value ii half hii hhalf]
  simp [permutedStream,layoutC2,sixStream]

theorem actual_t2_density_evaluation (g : ι → ι → R) (ii half : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (n : ℕ) :
    embed (generatedLagrangian g (t2Expression (c := c) ii n))=
      PowerSeries.coeff n (literalT2 ii half g) := by
  rw [t2Expression,traceSixExpression_eval,literalT2,contractedSixSlots_coeff]
  simp only [sixJSeries_value ii half hii hhalf]
  simp [permutedStream,layoutT2,sixStream]

theorem actual_t3_density_evaluation (g : ι → ι → R) (ii half : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (n : ℕ) :
    embed (generatedLagrangian g (t3Expression (c := c) ii n))=
      PowerSeries.coeff n (literalT3 ii half g) := by
  rw [t3Expression,traceSixExpression_eval,literalT3,contractedSixSlots_coeff]
  simp only [sixJSeries_value ii half hii hhalf]
  simp [permutedStream,layoutT3,sixStream]

theorem actual_t4_density_evaluation (g : ι → ι → R) (ii half : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (n : ℕ) :
    embed (generatedLagrangian g (t4Expression (c := c) ii n))=
      PowerSeries.coeff n (literalT4 ii half g) := by
  rw [t4Expression,traceSixExpression_eval,literalT4,contractedSixSlots_coeff]
  simp only [sixJSeries_value ii half hii hhalf]
  simp [permutedStream,layoutT4,layoutC2,sixStream]

theorem actual_t5_density_evaluation (g : ι → ι → R) (ii half : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (n : ℕ) :
    embed (generatedLagrangian g (t5Expression (c := c) ii n))=
      PowerSeries.coeff n (literalT5 ii half g) := by
  rw [t5Expression,traceSixExpression_eval,literalT5,contractedSixSlots_coeff]
  simp only [sixJSeries_value ii half hii hhalf]
  simp [permutedStream,layoutT5,sixStream]

theorem actual_l6_density_evaluation (g : ι → ι → R) (ii half third : R)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (n : ℕ) :
    embed (generatedLagrangian g (l6Expression (c := c) ii third n))=
      PowerSeries.coeff n (literalL6 ii half third g) := by
  simp only [l6Expression,embed_generated_add,embed_generated_scale,
    actual_c1_density_evaluation g ii half hii hhalf,
    actual_c2_density_evaluation g ii half hii hhalf,
    actual_t2_density_evaluation g ii half hii hhalf,
    actual_t3_density_evaluation g ii half hii hhalf,
    actual_t4_density_evaluation g ii half hii hhalf,
    actual_t5_density_evaluation g ii half hii hhalf,
    literalL6,map_sub,map_add,PowerSeries.coeff_smul,map_nsmul]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_neg,map_one,map_ofNat]
  ring1

end ScalarTraces

end

end YMEYM.CayleyDensityContractions20261014

