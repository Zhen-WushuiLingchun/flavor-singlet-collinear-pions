import YMEYM.TraceWordPDeriv20261014

/-! Actual025 Euler of real phi/v/w matrix words is the transpose entry of
the cyclic open-word derivative, with literal 0/1/2 root derivatives. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open MvPolynomial
namespace YMEYM.TraceOpenEuler20261014
noncomputable section
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TraceWordPDeriv20261014
variable {R c ι : Type*} [CommRing R] [Fintype c]
local notation "L" => Low (R := R) (A := c×c) (ι := ι)
local notation "J" => Jet (R := R) (A := c×c) (ι := ι)
local notation "LM" => Matrix c c L
local notation "JM" => Matrix c c J

def embedMatrix (M : LM) : JM := Matrix.of fun a b => embed (M a b)
theorem embedMatrix_mul (M N : LM) : embedMatrix (M*N)=embedMatrix M*embedMatrix N := by
  ext a b
  simp only [embedMatrix,Matrix.of_apply,Matrix.mul_apply,map_sum,map_mul]
theorem embedMatrix_add (M N : LM) : embedMatrix (M+N)=embedMatrix M+embedMatrix N := by
  ext a b
  simp only [embedMatrix,Matrix.of_apply,Matrix.add_apply,map_add]
theorem embedMatrix_one : embedMatrix (1 : LM)=(1 : JM) := by
  ext a b
  simp [embedMatrix,Matrix.one_apply]
theorem embedMatrix_zero : embedMatrix (0 : LM)=(0 : JM) := by
  ext a b
  simp [embedMatrix]

def jetMatrix : Slot ι → JM
  | .field => Matrix.of fun a b => phi (a,b)
  | .first mu => Matrix.of fun a b => v (a,b) mu
  | .second mu nu => Matrix.of fun a b => w (a,b) mu nu
def jetProduct : List (Slot ι) → JM
  | [] => 1
  | s::ss => jetMatrix s*jetProduct ss
theorem embedMatrix_slot (s : Slot ι) : embedMatrix (lowMatrix (R := R) (c := c) s)=jetMatrix s := by
  ext a b
  cases s <;> simp only [embedMatrix,lowMatrix,jetMatrix,Matrix.of_apply,embed_X,slotVar,lowJet]
theorem embedMatrix_product (ss : List (Slot ι)) : embedMatrix (lowProduct (R := R) (c := c) ss)=jetProduct ss := by
  induction ss with
  | nil => exact embedMatrix_one
  | cons s ss ih => rw [lowProduct,jetProduct,embedMatrix_mul,embedMatrix_slot,ih]

def jetOpenPartial (tag : Slot ι) (pref : JM) : List (Slot ι) → JM
  | [] => 0
  | s::ss => (if s=tag then jetProduct ss*pref else 0)+
      jetOpenPartial tag (pref*jetMatrix s) ss
theorem embedMatrix_open (tag : Slot ι) (P : LM) (ss : List (Slot ι)) :
    embedMatrix (lowOpenPartial tag P ss)=jetOpenPartial tag (embedMatrix P) ss := by
  induction ss generalizing P with
  | nil => exact embedMatrix_zero
  | cons s ss ih =>
    rw [lowOpenPartial,jetOpenPartial,embedMatrix_add]
    by_cases h : s=tag <;> simp only [h,ite_true,ite_false,embedMatrix_mul,
      embedMatrix_product,embedMatrix_slot,embedMatrix_zero,ih]

theorem actual_embedded_partial (tag : Slot ι) (a b : c) (ss : List (Slot ι)) :
    embed (pderiv (slotVar tag a b) (Matrix.trace (lowProduct (R := R) ss)))=jetOpenPartial tag 1 ss b a := by
  rw [actual_trace_word_partial]
  change embedMatrix (lowOpenPartial tag (1 : LM) ss) b a=_
  rw [embedMatrix_open,embedMatrix_one]

def matrixTotal (mu : ι) (M : JM) : JM := Matrix.of fun a b => total mu (M a b)
def rootDerivative : Slot ι → JM → JM
  | .field, M => M
  | .first mu, M => -matrixTotal mu M
  | .second mu nu, M => matrixTotal mu (matrixTotal nu M)

def openEuler (pref : JM) : List (Slot ι) → JM
  | [] => 0
  | s::ss => rootDerivative s (jetProduct ss*pref)+openEuler (pref*jetMatrix s) ss

theorem total_coeff_mul (mu : ι) (r : R) (f : J) : total mu (C r*f)=C r*total mu f := by
  rw [total_mul]
  simp

variable [Fintype ι]
theorem actual_Euler_ordered_second (half : R) (hhalf : 2*half=1) (lag : L) (a : c×c) :
    euler half lag a=lphi lag a-(∑ mu, total mu (p lag a mu))+
      ∑ mu, ∑ nu, total mu (total nu (rawQ lag a mu nu)) := by
  have hq : (∑ mu, ∑ nu, total mu (total nu (q half lag a mu nu)))=
      ∑ mu, ∑ nu, total mu (total nu (rawQ lag a mu nu)) := by
    simp only [q,map_add,total_coeff_mul]
    have hs : (∑ mu, ∑ nu, total mu (total nu (rawQ lag a nu mu)))=
        ∑ mu, ∑ nu, total mu (total nu (rawQ lag a mu nu)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro mu _
      apply Finset.sum_congr rfl
      intro nu _
      exact total_commute nu mu _
    calc
      _ = C half*((∑ mu, ∑ nu, total mu (total nu (rawQ lag a mu nu)))+
          (∑ mu, ∑ nu, total mu (total nu (rawQ lag a nu mu)))) := by
        simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
      _ = _ := by rw [hs,half_double half hhalf]
  simp only [euler,momentum,map_sub,map_sum,Finset.sum_sub_distrib]
  rw [hq]
  abel

theorem conditional_entry_zero (h : Prop) [Decidable h] (M : JM) (a b : c) :
    (if h then M else 0) a b=if h then M a b else 0 := by
  by_cases hh : h <;> simp [hh]

theorem total_conditional_zero (h : Prop) [Decidable h] (f : J) (mu : ι) :
    total mu (if h then f else 0)=if h then total mu f else 0 := by
  by_cases hh : h <;> simp [hh]

theorem openEuler_components (P : JM) (ss : List (Slot ι)) (a b : c) :
    openEuler P ss b a=jetOpenPartial .field P ss b a-
      (∑ mu, total mu (jetOpenPartial (.first mu) P ss b a))+
      ∑ mu, ∑ nu, total mu (total nu (jetOpenPartial (.second mu nu) P ss b a)) := by
  induction ss generalizing P with
  | nil => simp [openEuler,jetOpenPartial]
  | cons s ss ih =>
    simp only [openEuler,jetOpenPartial,Matrix.add_apply,map_add,Finset.sum_add_distrib,ih]
    cases s with
    | field => simp [rootDerivative]; abel
    | first rho => simp [rootDerivative,matrixTotal,conditional_entry_zero,total_conditional_zero,ite_and]; abel
    | second rho sigma => simp [rootDerivative,matrixTotal,conditional_entry_zero,total_conditional_zero,ite_and]; abel

/-- Literal original025 entry Euler, not a definition of Euler by the target. -/
theorem actual_trace_word_Euler (half : R) (hhalf : 2*half=1) (ss : List (Slot ι)) (a b : c) :
    euler half (Matrix.trace (lowProduct (R := R) ss)) (a,b)=openEuler (1 : JM) ss b a := by
  have hf : lphi (Matrix.trace (lowProduct (R := R) ss)) (a,b)=jetOpenPartial .field 1 ss b a :=
    actual_embedded_partial .field a b ss
  have hv (mu : ι) : p (Matrix.trace (lowProduct (R := R) ss)) (a,b) mu=jetOpenPartial (.first mu) 1 ss b a :=
    actual_embedded_partial (.first mu) a b ss
  have hw (mu nu : ι) : rawQ (Matrix.trace (lowProduct (R := R) ss)) (a,b) mu nu=jetOpenPartial (.second mu nu) 1 ss b a :=
    actual_embedded_partial (.second mu nu) a b ss
  rw [actual_Euler_ordered_second half hhalf,openEuler_components,hf]
  simp only [hv,hw]

theorem jetProduct_append (ss tt : List (Slot ι)) :
    jetProduct (R := R) (c := c) (ss++tt)=jetProduct ss*jetProduct tt := by
  induction ss with
  | nil => simp [jetProduct]
  | cons s ss ih => simp only [List.cons_append,jetProduct,ih,Matrix.mul_assoc]

def cyclicCuts (before : List (Slot ι)) : List (Slot ι) → List (Slot ι × List (Slot ι))
  | [] => []
  | s::ss => (s,ss++before)::cyclicCuts (before++[s]) ss

theorem openEuler_cyclic_cuts (before ss : List (Slot ι)) :
    openEuler (jetProduct (R := R) (c := c) before) ss=
      ((cyclicCuts before ss).map (fun cut => rootDerivative cut.1 (jetProduct cut.2))).sum := by
  induction ss generalizing before with
  | nil => rfl
  | cons s ss ih =>
    rw [openEuler,cyclicCuts,List.map_cons,List.sum_cons,jetProduct_append]
    have hp : jetProduct (R := R) (c := c) before*jetMatrix s=jetProduct (before++[s]) := by
      rw [jetProduct_append]
      simp [jetProduct]
    rw [hp,ih]

theorem actual_trace_word_density (ss : List (Slot ι)) :
    embed (Matrix.trace (lowProduct (R := R) (c := c) ss))=Matrix.trace (jetProduct ss) := by
  calc
    _ = Matrix.trace (embedMatrix (lowProduct (R := R) (c := c) ss)) := by
      simp only [Matrix.trace,Matrix.diag,embedMatrix,Matrix.of_apply,map_sum]
    _ = _ := congrArg Matrix.trace (embedMatrix_product ss)

/-- Each list position is retained, including repeated slots. The remaining
actual matrix word is exactly after that position followed by before it. -/
theorem actual_trace_word_Euler_cut_sum (half : R) (hhalf : 2*half=1)
    (ss : List (Slot ι)) (a b : c) :
    euler half (Matrix.trace (lowProduct (R := R) ss)) (a,b)=
      (((cyclicCuts [] ss).map (fun cut => rootDerivative cut.1 (jetProduct cut.2))).sum) b a := by
  rw [actual_trace_word_Euler half hhalf]
  exact congrArg (fun M : JM => M b a) (openEuler_cyclic_cuts [] ss)

theorem actual_Euler_add (half : R) (hhalf : 2*half=1) (f g : L) (a : c×c) :
    euler half (f+g) a=euler half f a+euler half g a := by
  rw [actual_Euler_ordered_second half hhalf,actual_Euler_ordered_second half hhalf,
    actual_Euler_ordered_second half hhalf]
  simp only [lphi,p,rawQ,map_add,Finset.sum_add_distrib]
  abel

theorem actual_Euler_coeff (half r : R) (hhalf : 2*half=1) (f : L) (a : c×c) :
    euler half (C r*f) a=C r*euler half f a := by
  have hp (x : LowVar (c×c) ι) : pderiv x (C r*f)=C r*pderiv x f := by
    simp [pderiv_mul]
  rw [actual_Euler_ordered_second half hhalf,actual_Euler_ordered_second half hhalf]
  simp only [lphi,p,rawQ,hp,map_mul,embed_C,total_coeff_mul,← Finset.mul_sum]
  ring

def traceDensity (r : R) (ss : List (Slot ι)) : L := C r*Matrix.trace (lowProduct ss)

theorem actual_weighted_trace_word_Euler (half r : R) (hhalf : 2*half=1)
    (ss : List (Slot ι)) (a b : c) :
    euler half (traceDensity r ss) (a,b)=C r*openEuler (1 : JM) ss b a := by
  rw [traceDensity,actual_Euler_coeff half r hhalf,actual_trace_word_Euler half hhalf]

def finiteTraceDensity (terms : List (R×List (Slot ι))) : L :=
  (terms.map (fun term => traceDensity term.1 term.2)).sum

theorem actual_finite_trace_Euler (half : R) (hhalf : 2*half=1)
    (terms : List (R×List (Slot ι))) (a b : c) :
    euler half (finiteTraceDensity terms) (a,b)=
      (terms.map (fun term => C term.1*openEuler (1 : JM) term.2 b a)).sum := by
  induction terms with
  | nil => simp [finiteTraceDensity,euler,lphi,momentum,p,q,rawQ]
  | cons t ts ih =>
    change euler half (traceDensity t.1 t.2+finiteTraceDensity ts) (a,b)=
      C t.1*openEuler (1 : JM) t.2 b a+(ts.map (fun term => C term.1*openEuler (1 : JM) term.2 b a)).sum
    rw [actual_Euler_add half hhalf,actual_weighted_trace_word_Euler half t.1 hhalf,ih]

end
end YMEYM.TraceOpenEuler20261014
