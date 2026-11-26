import YMEYM.CayleyCurrentWords20261014
import YMEYM.CayleyContractedDensity20261014
import YMEYM.CayleyDensityContractions20261014
import YMEYM.CayleyKineticQuadratic20261014
import YMEYM.CayleyLowOrders20261014
import YMEYM.CayleyWordMatrix20261014
import YMEYM.TraceOpenEuler20261014
import YMEYM.TraceWordPDeriv20261014
import YMEYM.TwoClosedInvariantHilbert20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyTraceWordAdapter20261014.lean`.
Original SHA-256 `dbd6b1615133545565b3695f5de1382b52a7cd5cd76e05ab5e87d3a07d08f727`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CayleyTraceWordAdapter20261014

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TwoClosedInvariantHilbert20261014
open YMEYM.CayleyDensityContractions20261014
open YMEYM.CayleyContractedDensity20261014
open YMEYM.CayleyKineticQuadratic20261014
open YMEYM.CayleyLowOrders20261014
open YMEYM.TraceWordPDeriv20261014
open YMEYM.TraceOpenEuler20261014
open YMEYM.CayleyWordMatrix20261014
open YMEYM.CayleyCurrentWords20261014

noncomputable section

variable {R c ι : Type*} [CommRing R] [Fintype c] [Fintype ι]

local notation "L" => Low (R := R) (A := c×c) (ι := ι)

local notation "J" => Jet (R := R) (A := c×c) (ι := ι)

local notation "JM" => Matrix c c J

omit [Fintype ι] in
theorem finiteTrace_append (f h : Words R ι) :
    finiteTraceDensity (c := c) (f++h)=finiteTraceDensity f+finiteTraceDensity h := by
  simp [finiteTraceDensity]

omit [Fintype ι] in
theorem finiteTrace_scale (r : R) (f : Words R ι) :
    finiteTraceDensity (c := c) (scaleWords r f)=C r*finiteTraceDensity f := by
  induction f with
  | nil => simp [scaleWords,finiteTraceDensity]
  | cons t f ih =>
    change traceDensity (r*t.1) t.2+finiteTraceDensity (scaleWords r f)=
      C r*(traceDensity t.1 t.2+finiteTraceDensity f)
    rw [ih]
    simp only [traceDensity,map_mul]
    ring

omit [Fintype ι] in
theorem wordMatrix_trace (f : Words R ι) : Matrix.trace (wordMatrix (c := c) f)=finiteTraceDensity f := by
  induction f with
  | nil => simp [wordMatrix,finiteTraceDensity]
  | cons t f ih =>
    change Matrix.trace ((C t.1 : L) • lowProduct t.2+wordMatrix f)=traceDensity t.1 t.2+finiteTraceDensity f
    rw [Matrix.trace_add,Matrix.trace_smul,ih]
    rfl

theorem finiteTrace_flatMap {β : Type*} (bs : List β) (f : β → Words R ι) :
    finiteTraceDensity (c := c) (bs.flatMap f)=(bs.map (fun b => finiteTraceDensity (f b))).sum := by
  induction bs with
  | nil => simp [finiteTraceDensity]
  | cons b bs ih => simp only [List.flatMap_cons,finiteTrace_append,List.map_cons,List.sum_cons,ih]

def contractedWords {β : Type*} (s : Finset β) (weight : β → R)
    (frame : β → ℕ → ι) (words : WordTensor R ι) : Words R ι :=
  s.toList.flatMap (fun z => scaleWords (weight z) (words (frame z)))

theorem contractedWords_value {β : Type*} (s : Finset β) (weight : β → R)
    (frame : β → ℕ → ι) (words : WordTensor R ι) :
    finiteTraceDensity (c := c) (contractedWords s weight frame words)=
      ∑ z∈s, C (weight z)*Matrix.trace (wordMatrix (words (frame z))) := by
  rw [contractedWords,finiteTrace_flatMap]
  simp only [finiteTrace_scale]
  simp only [← wordMatrix_trace]
  exact Finset.sum_map_toList s (fun z => (C (weight z) : L)*Matrix.trace (wordMatrix (words (frame z))))

def pairTraceWords (g : ι → ι → R) (words : WordTensor R ι) : Words R ι :=
  contractedWords Finset.univ (fun z : ι×ι => g z.1 z.2) (fun z => pairStream z.1 z.2) words

def sixTraceWords (g : ι → ι → R) (p : Fin 6 ≃ Fin 6) (words : WordTensor R ι) : Words R ι :=
  contractedWords Finset.univ
    (fun z : ι×ι×ι×ι×ι×ι => match z with
      | (mu,alpha,nu,beta,rho,gamma) => g mu alpha*g nu beta*g rho gamma)
    (fun (mu,alpha,nu,beta,rho,gamma) => permutedStream p (sixStream rho gamma nu beta mu alpha)) words

theorem pairTraceWords_value (g : ι → ι → R) (words : WordTensor R ι) :
    finiteTraceDensity (c := c) (pairTraceWords g words)=
      ∑ mu, ∑ nu, C (g mu nu)*Matrix.trace (wordMatrix (words (pairStream mu nu))) := by
  rw [pairTraceWords,contractedWords_value]
  simp only [Fintype.sum_prod_type]

theorem sixTraceWords_value (g : ι → ι → R) (p : Fin 6 ≃ Fin 6) (words : WordTensor R ι) :
    finiteTraceDensity (c := c) (sixTraceWords g p words)=
      ∑ mu, ∑ alpha, ∑ nu, ∑ beta, ∑ rho, ∑ gamma,
        C (g mu alpha*g nu beta*g rho gamma)*
          Matrix.trace (wordMatrix (words (permutedStream p (sixStream rho gamma nu beta mu alpha)))) := by
  rw [sixTraceWords,contractedWords_value]
  simp only [Fintype.sum_prod_type]

theorem permutedPolynomialExpression_low_eval {A : Type*} {r : ℕ} (g : ι → ι → R)
    (p : Fin r ≃ Fin r) (a : A) (f : TensorPolynomial R A r) (x : ℕ → ι) :
    evalTensor g (.permute p (polynomialExpression a f)) (fun k => x k.val)=
      lowPolynomialValue f (permutedStream p x) := by
  simp only [evalTensor]
  have he : ((fun k : Fin r => x k.val) ∘ p)=(fun k : Fin r => permutedStream p x k.val) := by
    funext k
    simp [permutedStream,k.isLt]
  rw [he,polynomialExpression_low_eval]

theorem sixContraction_low_eval {A : Type*} (g : ι → ι → R) (p : Fin 6 ≃ Fin 6)
    (a : A) (f : TensorPolynomial R A 6) :
    generatedLagrangian g (sixContractionExpression p a f)=
      ∑ mu, ∑ alpha, ∑ nu, ∑ beta, ∑ rho, ∑ gamma,
        C (g mu alpha*g nu beta*g rho gamma)*
          lowPolynomialValue f (permutedStream p (sixStream rho gamma nu beta mu alpha)) := by
  simp only [generatedLagrangian,sixContractionExpression,evalTensor,contractTensor,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro mu _
  apply Finset.sum_congr rfl; intro alpha _
  apply Finset.sum_congr rfl; intro nu _
  apply Finset.sum_congr rfl; intro beta _
  apply Finset.sum_congr rfl; intro rho _
  apply Finset.sum_congr rfl; intro gamma _
  change C (g mu alpha)*(C (g nu beta)*(C (g rho gamma)*
    evalTensor g (.permute p (polynomialExpression a f))
      (Fin.cons rho (Fin.cons gamma (Fin.cons nu (Fin.cons beta (Fin.cons mu (Fin.cons alpha Fin.elim0))))))))=_
  rw [sixFrame_eq,permutedPolynomialExpression_low_eval]
  simp only [map_mul,mul_assoc]

theorem traceSix_low_eval (g : ι → ι → R) (p : Fin 6 ≃ Fin 6) (f : MatrixTensorPolynomial R c 6) :
    generatedLagrangian g (traceSixExpression p f)=
      ∑ mu, ∑ alpha, ∑ nu, ∑ beta, ∑ rho, ∑ gamma,
        C (g mu alpha*g nu beta*g rho gamma)*
          Matrix.trace (lowMatrixValue f (permutedStream p (sixStream rho gamma nu beta mu alpha))) := by
  rw [traceSixExpression,scalarExpressionFinSum_eval]
  simp only [sixContraction_low_eval]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro mu _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro alpha _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro nu _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro beta _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro rho _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro gamma _
  rw [← Finset.mul_sum]
  rfl

theorem represents_tracePair (g : ι → ι → R) (f : MatrixTensorPolynomial R c 2)
    (words : WordTensor R ι) (hf : Represents f words) :
    generatedLagrangian g (tracePairExpression f)=finiteTraceDensity (pairTraceWords g words) := by
  rw [tracePair_low_eval,pairTraceWords_value]
  apply Finset.sum_congr rfl; intro mu _
  apply Finset.sum_congr rfl; intro nu _
  rw [hf]

theorem represents_traceSix (g : ι → ι → R) (p : Fin 6 ≃ Fin 6) (f : MatrixTensorPolynomial R c 6)
    (words : WordTensor R ι) (hf : Represents f words) :
    generatedLagrangian g (traceSixExpression p f)=finiteTraceDensity (sixTraceWords g p words) := by
  rw [traceSix_low_eval,sixTraceWords_value]
  apply Finset.sum_congr rfl; intro mu _
  apply Finset.sum_congr rfl; intro alpha _
  apply Finset.sum_congr rfl; intro nu _
  apply Finset.sum_congr rfl; intro beta _
  apply Finset.sum_congr rfl; intro rho _
  apply Finset.sum_congr rfl; intro gamma _
  rw [hf]

def kineticTraceWords (g : ι → ι → R) (ii half : R) (n : ℕ) : Words R ι :=
  scaleWords half (pairTraceWords g (jjWords ii n))

def l6TraceWords (g : ι → ι → R) (ii third : R) (n : ℕ) : Words R ι :=
  scaleWords (-(4*third)) (sixTraceWords g layoutC1 (ddjjWords ii n)++
    scaleWords (-1) (sixTraceWords g layoutC2 (ddjjWords ii n)))++
  scaleWords (-4) (sixTraceWords g layoutT2 (sixJWords ii n))++
  scaleWords (8*third) (sixTraceWords g layoutT3 (sixJWords ii n))++
  scaleWords (8*third) (sixTraceWords g layoutT4 (sixJWords ii n))++
  scaleWords (-(4*third)) (sixTraceWords g layoutT5 (sixJWords ii n))

theorem actual_kinetic_trace_words (g : ι → ι → R) (ii half : R) (n : ℕ) :
    generatedLagrangian g (kineticExpression (c := c) ii half n)=
      finiteTraceDensity (kineticTraceWords g ii half n) := by
  rw [kineticExpression,generated_scale]
  rw [represents_tracePair g _ _ (actual_jj_words ii n)]
  exact (finiteTrace_scale half _).symm

theorem actual_l6_trace_words (g : ι → ι → R) (ii third : R) (n : ℕ) :
    generatedLagrangian g (l6Expression (c := c) ii third n)=finiteTraceDensity (l6TraceWords g ii third n) := by
  have hc1 : generatedLagrangian g (c1Expression (c := c) ii n)=
      finiteTraceDensity (sixTraceWords g layoutC1 (ddjjWords ii n)) :=
    represents_traceSix g layoutC1 _ _ (actual_ddjj_words ii n)
  have hc2 : generatedLagrangian g (c2Expression (c := c) ii n)=
      finiteTraceDensity (sixTraceWords g layoutC2 (ddjjWords ii n)) :=
    represents_traceSix g layoutC2 _ _ (actual_ddjj_words ii n)
  have ht2 : generatedLagrangian g (t2Expression (c := c) ii n)=
      finiteTraceDensity (sixTraceWords g layoutT2 (sixJWords ii n)) :=
    represents_traceSix g layoutT2 _ _ (actual_sixj_words ii n)
  have ht3 : generatedLagrangian g (t3Expression (c := c) ii n)=
      finiteTraceDensity (sixTraceWords g layoutT3 (sixJWords ii n)) :=
    represents_traceSix g layoutT3 _ _ (actual_sixj_words ii n)
  have ht4 : generatedLagrangian g (t4Expression (c := c) ii n)=
      finiteTraceDensity (sixTraceWords g layoutT4 (sixJWords ii n)) :=
    represents_traceSix g layoutT4 _ _ (actual_sixj_words ii n)
  have ht5 : generatedLagrangian g (t5Expression (c := c) ii n)=
      finiteTraceDensity (sixTraceWords g layoutT5 (sixJWords ii n)) :=
    represents_traceSix g layoutT5 _ _ (actual_sixj_words ii n)
  rw [l6Expression]
  simp only [generated_add,generated_scale]
  rw [hc1,hc2,ht2,ht3,ht4,ht5]
  simp only [l6TraceWords,finiteTrace_append,finiteTrace_scale]

def openWordValue (ss : List (Slot ι)) : JM :=
  ((cyclicCuts [] ss).map (fun cut => rootDerivative cut.1 (jetProduct cut.2))).sum

end

end YMEYM.CayleyTraceWordAdapter20261014

