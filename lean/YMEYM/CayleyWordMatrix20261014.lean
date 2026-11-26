import YMEYM.CayleyKineticQuadratic20261014
import YMEYM.TraceOpenEuler20261014
import YMEYM.CayleyDensityContractions20261014
import YMEYM.TraceWordPDeriv20261014
import YMEYM.TwoClosedInvariantHilbert20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyWordMatrix20261014.lean`.
Original SHA-256 `edd2d2a1bf0a411d808c3fcd7270a677f3ca5d7a0088724ba4bbb11f02ccb3ab`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CayleyWordMatrix20261014

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TwoClosedInvariantHilbert20261014
open YMEYM.CayleyDensityContractions20261014
open YMEYM.CayleyKineticQuadratic20261014
open YMEYM.TraceWordPDeriv20261014

noncomputable section

variable {R c ι : Type*} [CommRing R] [Fintype c] [Fintype ι]

local notation "L" => Low (R := R) (A := c×c) (ι := ι)

local notation "LM" => Matrix c c L

abbrev Words (R ι : Type*) := List (R×List (Slot ι))

abbrev WordTensor (R ι : Type*) := (ℕ → ι) → Words R ι

def wordMatrix (words : Words R ι) : LM :=
  (words.map (fun term => (C term.1 : L) • lowProduct term.2)).sum

def scaleWords (r : R) (words : Words R ι) : Words R ι :=
  words.map (fun term => (r*term.1,term.2))

def productWords (f h : Words R ι) : Words R ι :=
  f.flatMap (fun t => h.map (fun u => (t.1*u.1,t.2++u.2)))

def wordScale (r : R) (f : WordTensor R ι) : WordTensor R ι := fun x => scaleWords r (f x)

def wordAdd (f h : WordTensor R ι) : WordTensor R ι := fun x => f x++h x

def wordProduct (r : ℕ) (f h : WordTensor R ι) : WordTensor R ι :=
  fun x => productWords (f x) (h (fun k => x (k+r)))

def wordPermute {r : ℕ} (p : Fin r ≃ Fin r) (f : WordTensor R ι) : WordTensor R ι :=
  fun x => f (permutedStream p x)

def wordSum {β : Type*} (s : Finset β) (f : β → WordTensor R ι) : WordTensor R ι :=
  fun x => s.toList.flatMap (fun b => f b x)

theorem lowProduct_append (ss tt : List (Slot ι)) :
    lowProduct (R := R) (c := c) (ss++tt)=lowProduct ss*lowProduct tt := by
  induction ss with
  | nil => simp [lowProduct]
  | cons s ss ih => simp only [List.cons_append,lowProduct,ih,Matrix.mul_assoc]

theorem wordMatrix_append (f h : Words R ι) : wordMatrix (c := c) (f++h)=wordMatrix f+wordMatrix h := by
  simp [wordMatrix]

theorem wordMatrix_scale (r : R) (f : Words R ι) :
    wordMatrix (c := c) (scaleWords r f)=(C r : L) • wordMatrix f := by
  induction f with
  | nil => simp [wordMatrix,scaleWords]
  | cons t f ih =>
    change (C (r*t.1) : L) • lowProduct t.2+wordMatrix (scaleWords r f)=
      (C r : L) • ((C t.1 : L) • lowProduct t.2+wordMatrix f)
    rw [ih,smul_add,map_mul,smul_smul]

theorem wordMatrix_term_product (t : R×List (Slot ι)) (h : Words R ι) :
    wordMatrix (c := c) (h.map (fun u => (t.1*u.1,t.2++u.2)))=
      ((C t.1 : L) • lowProduct t.2)*wordMatrix h := by
  induction h with
  | nil => simp [wordMatrix]
  | cons u h ih =>
    change (C (t.1*u.1) : L) • lowProduct (t.2++u.2)+
      wordMatrix (h.map (fun v => (t.1*v.1,t.2++v.2)))=
      (C t.1 : L) • lowProduct t.2*((C u.1 : L) • lowProduct u.2+wordMatrix h)
    rw [ih,Matrix.mul_add,lowProduct_append,map_mul]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm (C u.1 : L) (C t.1 : L)]

theorem wordMatrix_product (f h : Words R ι) :
    wordMatrix (c := c) (productWords f h)=wordMatrix f*wordMatrix h := by
  induction f with
  | nil => simp [productWords,wordMatrix]
  | cons t f ih =>
    change wordMatrix ((h.map (fun u => (t.1*u.1,t.2++u.2)))++productWords f h)=
      ((C t.1 : L) • lowProduct t.2+wordMatrix f)*wordMatrix h
    rw [wordMatrix_append,wordMatrix_term_product,ih,Matrix.add_mul]

theorem wordMatrix_flatMap {β : Type*} (bs : List β) (f : β → Words R ι) :
    wordMatrix (c := c) (bs.flatMap f)=(bs.map (fun b => wordMatrix (f b))).sum := by
  induction bs with
  | nil => simp [wordMatrix]
  | cons b bs ih => simp only [List.flatMap_cons,wordMatrix_append,List.map_cons,List.sum_cons,ih]

theorem wordSum_value {β : Type*} (s : Finset β) (f : β → WordTensor R ι) (x : ℕ → ι) :
    wordMatrix (c := c) (wordSum s f x)=∑ b∈s, wordMatrix (f b x) := by
  rw [wordSum,wordMatrix_flatMap]
  exact Finset.sum_map_toList s _

theorem low_term_permute {A : Type*} {r : ℕ} (p : Fin r ≃ Fin r)
    (t : TensorTerm R A r) (x : ℕ → ι) :
    lowTermValue (termPermute p t) x=lowTermValue t (permutedStream p x) := by
  simp only [lowTermValue,termPermute]
  congr 1
  apply low_word_congr
  intro k hk
  have hkr : k<r := by simpa [t.rank_eq] using hk
  simp [permutedStream,hkr,(t.layout ⟨k,hkr⟩).isLt]

theorem low_polynomial_permute {A : Type*} {r : ℕ} (p : Fin r ≃ Fin r)
    (f : TensorPolynomial R A r) (x : ℕ → ι) :
    lowPolynomialValue (polynomialPermute p f) x=lowPolynomialValue f (permutedStream p x) := by
  induction f with
  | nil => simp [polynomialPermute,lowPolynomialValue]
  | cons t f ih =>
    change lowTermValue (termPermute p t) x+lowPolynomialValue (polynomialPermute p f) x=
      lowTermValue t (permutedStream p x)+lowPolynomialValue f (permutedStream p x)
    rw [low_term_permute,ih]

theorem low_matrix_permute {r : ℕ} (p : Fin r ≃ Fin r) (f : MatrixTensorPolynomial R c r) (x : ℕ → ι) :
    lowMatrixValue (matrixPolynomialPermute p f) x=lowMatrixValue f (permutedStream p x) := by
  apply Matrix.ext
  intro a b
  exact low_polynomial_permute p _ x

theorem low_matrix_add {r : ℕ} (f h : MatrixTensorPolynomial R c r) (x : ℕ → ι) :
    lowMatrixValue (matrixPolynomialAdd f h) x=lowMatrixValue f x+lowMatrixValue h x := by
  apply Matrix.ext
  intro a b
  exact low_polynomial_append _ _ x

def Represents {r : ℕ} (f : MatrixTensorPolynomial R c r) (words : WordTensor R ι) : Prop :=
  ∀ x, lowMatrixValue f x=wordMatrix (words x)

theorem represents_add {r : ℕ} {f h : MatrixTensorPolynomial R c r} {ff hh : WordTensor R ι}
    (hf : Represents f ff) (hhyp : Represents h hh) : Represents (matrixPolynomialAdd f h) (wordAdd ff hh) := by
  intro x
  rw [low_matrix_add,hf,hhyp]
  exact (wordMatrix_append _ _).symm

theorem represents_scale {r : ℕ} (s : R) {f : MatrixTensorPolynomial R c r} {ff : WordTensor R ι}
    (hf : Represents f ff) : Represents (matrixPolynomialScale s f) (wordScale s ff) := by
  intro x
  rw [low_matrix_scale,hf]
  exact (wordMatrix_scale _ _).symm

theorem represents_product {r s : ℕ} {f : MatrixTensorPolynomial R c r} {h : MatrixTensorPolynomial R c s}
    {ff hh : WordTensor R ι} (hf : Represents f ff) (hhyp : Represents h hh) :
    Represents (matrixPolynomialProduct f h) (wordProduct r ff hh) := by
  intro x
  rw [low_matrix_product,hf,hhyp]
  exact (wordMatrix_product _ _).symm

theorem represents_permute {r : ℕ} (p : Fin r ≃ Fin r) {f : MatrixTensorPolynomial R c r} {ff : WordTensor R ι}
    (hf : Represents f ff) : Represents (matrixPolynomialPermute p f) (wordPermute p ff) := by
  intro x
  rw [low_matrix_permute,hf]
  rfl

theorem represents_sum {β : Type*} {r : ℕ} (s : Finset β)
    (f : β → MatrixTensorPolynomial R c r) (ff : β → WordTensor R ι) (hf : ∀ b∈s, Represents (f b) (ff b)) :
    Represents (matrixPolynomialSum s f) (wordSum s ff) := by
  intro x
  rw [low_matrix_sum,wordSum_value]
  exact Finset.sum_congr rfl (fun b hb => hf b hb x)

def identityWords : WordTensor R ι := fun _ => [(1,[])]

def pionWords : WordTensor R ι := fun _ => [(1,[.field])]

def firstWords : WordTensor R ι := fun x => [(1,[.first (x 0)])]

def secondWords : WordTensor R ι := fun x => [(1,[.second (x 0) (x 1)])]

theorem represents_identity : Represents (ι := ι) (identityPolynomial (R := R) (c := c)) identityWords := by
  intro x
  rw [low_identity]
  simp [identityWords,wordMatrix,lowProduct]

theorem represents_pion : Represents (ι := ι) (pionPolynomial (R := R) (c := c)) pionWords := by
  intro x
  apply Matrix.ext
  intro a b
  simp [lowMatrixValue,pionPolynomial,lowPolynomialValue,fieldPolynomial,lowTermValue,
    lowWordValue,permutedStream,pionWords,wordMatrix,lowProduct,lowMatrix,slotVar,fieldX]

theorem represents_first : Represents (ι := ι) (firstMatrixPolynomial (R := R) (c := c)) firstWords := by
  intro x
  rw [low_first_matrix]
  simp [firstWords,wordMatrix,lowProduct,lowFirstMatrix,lowMatrix,slotVar,firstX]

theorem represents_second : Represents (ι := ι) (secondMatrixPolynomial (R := R) (c := c)) secondWords := by
  intro x
  apply Matrix.ext
  intro a b
  simp [lowMatrixValue,secondMatrixPolynomial,lowPolynomialValue,secondPolynomial,lowTermValue,
    lowWordValue,permutedStream,secondWords,wordMatrix,lowProduct,lowMatrix,slotVar,secondX]

theorem represents_zero (r : ℕ) : Represents (ι := ι) (zeroMatrixPolynomial (R := R) (c := c) r) (fun _ => []) := by
  intro x
  rfl

end

end YMEYM.CayleyWordMatrix20261014

