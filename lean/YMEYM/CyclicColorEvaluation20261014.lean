import Mathlib

/-! Actual weighted cycle matrices and arbitrary finite free-word polynomials.
No trace coefficient identity is built into the universal evaluator. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
namespace YMEYM.CyclicColorEvaluation20261014
open Matrix MvPolynomial
open scoped BigOperators
open scoped Classical
open Fin.NatCast
noncomputable section
variable {K α : Type*} [CommRing K] {n : ℕ} [NeZero n]

abbrev ColorPoly (K α : Type*) [CommRing K] := MonoidAlgebra K (FreeMonoid α)
abbrev Variables (K : Type*) [CommRing K] (n : ℕ) := MvPolynomial (Fin n) K
abbrev positionCoeff (d : Fin n →₀ ℕ) (p : Variables K n) : K := p.coeff d

def advance (i : Fin n) (m : ℕ) : Fin n := i + (m : Fin n)
def pathWord (label : Fin n → α) (i : Fin n) (m : ℕ) : List α :=
  List.ofFn (fun k : Fin m => label (advance i k.val))
def pathDegree (i : Fin n) (m : ℕ) : Fin n →₀ ℕ :=
  ∑ k : Fin m, Finsupp.single (advance i k.val) 1
def allDegree (n : ℕ) : Fin n →₀ ℕ := ∑ j : Fin n, Finsupp.single j 1

@[simp] theorem allDegree_apply (n : ℕ) (j : Fin n) : allDegree n j = 1 := by
  classical
  simp [allDegree,Finsupp.finsetSum_apply,Finsupp.single_apply]

theorem product_all_variables (n : ℕ) :
    (∏ j : Fin n, (X j : Variables K n)) = monomial (allDegree n) (1 : K) := by
  classical
  have hd : allDegree n = Finsupp.indicator Finset.univ (fun _ _ => (1 : ℕ)) := by
    ext j
    simp
  rw [hd]
  simpa only [pow_one] using
    (MvPolynomial.prod_X_pow (R:=K) (fun _ : Fin n => 1) Finset.univ)

/-- A separate variable and a separate matrix unit for every position. -/
def cycleLetter (label : Fin n → α) (a : α) : Matrix (Fin n) (Fin n) (Variables K n) :=
  ∑ j : Fin n, if label j = a then Matrix.single j (advance j 1) (X j) else 0
def wordMatrix (label : Fin n → α) : FreeMonoid α →* Matrix (Fin n) (Fin n) (Variables K n) :=
  FreeMonoid.lift (cycleLetter label)
def evaluate (label : Fin n → α) : ColorPoly K α →ₐ[K] Matrix (Fin n) (Fin n) (Variables K n) :=
  MonoidAlgebra.lift K _ _ (wordMatrix label)

@[simp] theorem advance_zero (i : Fin n) : advance i 0 = i := by simp [advance]
theorem advance_add (i : Fin n) (a b : ℕ) : advance i (a+b) = advance (advance i a) b := by
  simp only [advance,Nat.cast_add,add_assoc]
@[simp] theorem advance_length (i : Fin n) : advance i n = i := by simp [advance]
@[simp] theorem advance_fin (i k : Fin n) : advance i k.val = i+k := by simp [advance]
@[simp] theorem pathWord_length (label : Fin n → α) (i : Fin n) (m : ℕ) :
    (pathWord label i m).length = m := by simp [pathWord]
@[simp] theorem pathWord_zero (label : Fin n → α) (i : Fin n) : pathWord label i 0 = [] := by
  simp [pathWord]
theorem pathWord_succ (label : Fin n → α) (i : Fin n) (m : ℕ) :
    pathWord label i (m+1) = label i :: pathWord label (advance i 1) m := by
  simp only [pathWord,List.ofFn_succ,Fin.val_zero,advance_zero,Fin.val_succ]
  congr 1
  apply congrArg List.ofFn
  funext k
  congr 1
  rw [Nat.add_comm k.val 1,advance_add]

@[simp] theorem pathDegree_zero (i : Fin n) : pathDegree i 0 = 0 := by simp [pathDegree]
theorem pathDegree_succ (i : Fin n) (m : ℕ) :
    pathDegree i (m+1) = Finsupp.single i 1 + pathDegree (advance i 1) m := by
  simp only [pathDegree,Fin.sum_univ_succ,Fin.val_zero,advance_zero,Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_comm k.val 1,advance_add]

theorem pathDegree_total (i : Fin n) (m : ℕ) : ∑ j : Fin n, pathDegree i m j = m := by
  classical
  simp only [pathDegree,Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

theorem allDegree_total (n : ℕ) : ∑ j : Fin n, allDegree n j = n := by
  classical
  simp only [allDegree,Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

theorem pathDegree_full (i : Fin n) : pathDegree i n = allDegree n := by
  classical
  unfold pathDegree allDegree
  simp only [advance_fin]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j : Fin n => Finsupp.single j (1 : ℕ))

theorem pathDegree_eq_all_iff (i : Fin n) (m : ℕ) : pathDegree i m = allDegree n ↔ m=n := by
  constructor
  · intro h
    have hs := congrArg (fun d : Fin n →₀ ℕ => ∑ j : Fin n, d j) h
    simpa only [pathDegree_total,allDegree_total] using hs
  · rintro rfl
    exact pathDegree_full i

theorem cycleLetter_mul_entry (label : Fin n → α) (a : α)
    (A : Matrix (Fin n) (Fin n) (Variables K n)) (i j : Fin n) :
    (cycleLetter (K:=K) label a * A) i j = if label i = a then X i * A (advance i 1) j else 0 := by
  classical
  unfold cycleLetter
  rw [Matrix.sum_mul]
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : label i = a
    · simp only [h,ite_true,Matrix.single_mul_apply_same]
    · simp [h]
  · intro k _ hk
    by_cases h : label k = a
    · simp only [h,ite_true]
      exact Matrix.single_mul_apply_of_ne _ k (advance k 1) i j (Ne.symm hk) A
    · simp [h]
  · simp

/-- Literal matrix-unit multiplication gives the unique forward path. -/
theorem wordMatrix_entry (label : Fin n → α) (u : List α) (i j : Fin n) :
    wordMatrix (K:=K) label (FreeMonoid.ofList u) i j =
      if u = pathWord label i u.length ∧ j = advance i u.length
      then monomial (pathDegree i u.length) (1 : K) else 0 := by
  classical
  induction u generalizing i with
  | nil => simp [wordMatrix,Matrix.one_apply,eq_comm]
  | cons a u ih =>
    rw [FreeMonoid.ofList_cons,map_mul]
    change (cycleLetter (K:=K) label a * wordMatrix (K:=K) label (FreeMonoid.ofList u)) i j = _
    rw [cycleLetter_mul_entry,ih]
    simp only [List.length_cons,pathWord_succ,pathDegree_succ,List.cons.injEq]
    have ha : advance i (u.length+1) = advance (advance i 1) u.length := by
      rw [Nat.add_comm u.length 1,advance_add]
    rw [ha]
    have hc : ((a = label i ∧ u = pathWord label (advance i 1) u.length) ∧
        j = advance (advance i 1) u.length) ↔
        (label i = a ∧ (u = pathWord label (advance i 1) u.length ∧
          j = advance (advance i 1) u.length)) := by
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨h1.symm,h2,h3⟩
      · rintro ⟨h1,h2,h3⟩; exact ⟨⟨h1.symm,h2⟩,h3⟩
    simp only [hc]
    by_cases h1 : label i = a
    · simp only [h1,ite_true,true_and]
      split_ifs
      · rw [MvPolynomial.X,MvPolynomial.monomial_mul_monomial,one_mul]
      · exact mul_zero _
    · simp only [h1,ite_false,false_and]

/-- The position monomial can occur only at precisely one full circuit. -/
theorem coefficient_word_diagonal (label : Fin n → α) (u : List α) (i : Fin n) :
    (wordMatrix (K:=K) label (FreeMonoid.ofList u) i i).coeff (allDegree n) =
      if u = pathWord label i n then (1 : K) else 0 := by
  classical
  rw [wordMatrix_entry]
  by_cases hl : u.length = n
  · simp only [hl,advance_length,pathDegree_full,and_true]
    split_ifs <;> simp
  · have hd : pathDegree i u.length ≠ allDegree n :=
      (pathDegree_eq_all_iff i u.length).not.mpr hl
    have hu : u ≠ pathWord label i n := by
      intro h
      apply hl
      simpa using congrArg List.length h
    rw [ite_eq_right hu]
    split_ifs <;> simp [MvPolynomial.coeff_monomial,hd]

theorem coefficient_word_trace (label : Fin n → α) (u : List α) :
    (Matrix.trace (wordMatrix (K:=K) label (FreeMonoid.ofList u))).coeff (allDegree n) =
      ∑ i : Fin n, if u = pathWord label i n then (1 : K) else 0 := by
  classical
  simp only [Matrix.trace,diag,MvPolynomial.coeff_sum,coefficient_word_diagonal]

/-- The core all-word theorem, with positional rotational multiplicities. -/
theorem coefficient_evaluate_trace (label : Fin n → α) (f : ColorPoly K α) :
    (Matrix.trace (evaluate label f)).coeff (allDegree n) =
      ∑ i : Fin n, f.coeff (FreeMonoid.ofList (pathWord label i n)) := by
  classical
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add,Matrix.trace_add,AddMonoidAlgebra.coeff_add,
      MonoidAlgebra.coeff_add,Finsupp.add_apply,Finset.sum_add_distrib,hf,hg]
  | single m c =>
    rw [evaluate,MonoidAlgebra.lift_single]
    simp only [Matrix.trace_smul,MvPolynomial.coeff_smul,smul_eq_mul]
    rw [← FreeMonoid.ofList_toList m,coefficient_word_trace]
    simp only [MonoidAlgebra.coeff_single,Finsupp.single_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : m.toList = pathWord label i n
    · have he : m = FreeMonoid.ofList (pathWord label i n) := by
        rw [← h]
        exact (FreeMonoid.ofList_toList m).symm
      simp [he]
    · have he : FreeMonoid.ofList (pathWord label i n) ≠ m := by
        intro h'
        apply h
        simpa using congrArg FreeMonoid.toList h'.symm
      simp [h,Ne.symm he]

end
end YMEYM.CyclicColorEvaluation20261014
