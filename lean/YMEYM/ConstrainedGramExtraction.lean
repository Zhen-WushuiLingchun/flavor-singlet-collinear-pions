import YMEYM.ConstrainedGramActual

/-!
# Concrete column extraction and the original shell generators

Pins and source provenance are stated in ConstrainedGramActual.lean.

The operators are defined by coefficients of the actual component polynomial
ring, not by an assumed inverse to the Gram map.  The missing recurrence and
factorial identities are recorded in README.md, not made axioms or
hypotheses of a purported final theorem.
-/

namespace YMEYM.ConstrainedGramExtraction
set_option autoImplicit false
noncomputable section
open MvPolynomial

variable {K ι σ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]

/-- Formal scalar products of retained vectors, including diagonal products. -/
abbrev UpperPair (ι : Type*) [LinearOrder ι] := {p : ι × ι // p.1 ≤ p.2}
abbrev Gram := MvPolynomial (UpperPair ι) K
abbrev Components := MvPolynomial (ι × σ) K

def entry (i j : ι) : Gram (K:=K) (ι:=ι) :=
  if h : i ≤ j then X ⟨(i,j),h⟩ else X ⟨(j,i),le_of_lt (lt_of_not_ge h)⟩

def theta (G : Matrix σ σ K) :
    Gram (K:=K) (ι:=ι) →ₐ[K] Components (K:=K) (ι:=ι) (σ:=σ) :=
  aeval (fun e => ConstrainedGramActual.componentBilin G
    (ConstrainedGramActual.hard e.1.1) (ConstrainedGramActual.hard e.1.2))

theorem theta_entry (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x) (i j : ι) :
    theta (ι:=ι) G (entry i j) = ConstrainedGramActual.componentBilin G
      (ConstrainedGramActual.hard i) (ConstrainedGramActual.hard j) := by
  by_cases h : i ≤ j
  · simp [entry,theta,h]
  · simp only [entry,h,↓reduceDIte,theta,aeval_X]
    exact ConstrainedGramActual.componentBilin_symm G hs _ _

/-- Precisely the Gram-linear equations for the retained shells and final shell. -/
def shellLinear : Option ι → Gram (K:=K) (ι:=ι)
  | some i => entry i i
  | none => ∑ i, ∑ j, entry i j

def linearShellIdeal : Ideal (Gram (K:=K) (ι:=ι)) :=
  Ideal.span (Set.range (shellLinear (K:=K) (ι:=ι)))

/-- Exact normalization dictionary: theta(ell_i)=k_i^2,
theta(ell_final)=(sum k_i)^2, with the SAME baseline ideal. -/
theorem theta_shellLinear (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x) (i : Option ι) :
    theta (ι:=ι) G (shellLinear i) =
      FixedSumJacobian.constraint (ι:=ι) G (0 : σ → K) i := by
  cases i with
  | some i =>
      rw [shellLinear,theta_entry G hs]
      rfl
  | none =>
      simp only [shellLinear,map_sum,theta_entry G hs]
      change _ = ConstrainedGramActual.componentBilin G
        (ConstrainedGramActual.momentum (K:=K) (ι:=ι) none)
        (ConstrainedGramActual.momentum (K:=K) (ι:=ι) none)
      simp only [ConstrainedGramActual.momentum_none,map_neg,LinearMap.neg_apply,
        neg_neg,map_sum,LinearMap.sum_apply]
      simp only [Finset.sum_neg_distrib,neg_neg]
      exact Finset.sum_comm

/-- Scheme-level image-ideal identity. This is NOT an assertion about its
contraction; no invariant-theory exactness is used here. -/
theorem map_linearShellIdeal (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x) :
    Ideal.map (theta (ι:=ι) G).toRingHom (linearShellIdeal (K:=K) (ι:=ι)) =
      FixedSumJacobian.ideal (ι:=ι) G (0 : σ → K) := by
  rw [linearShellIdeal,Ideal.map_span]
  unfold FixedSumJacobian.ideal
  congr 1
  ext p
  constructor
  · rintro ⟨v,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(theta_shellLinear G hs i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨shellLinear i,⟨i,rfl⟩,theta_shellLinear G hs i⟩

/-- Exponent of a monomial containing exactly one quadratic pair in each
selected coordinate, and no variables in any other coordinate. -/
def pattern (C : Finset σ) (r : C → UpperPair ι) : (ι × σ) →₀ ℕ :=
  ∑ c : C,
    (Finsupp.single ((r c).1.1,(c : σ)) 1 +
      Finsupp.single ((r c).1.2,(c : σ)) 1)

/-- Forget the selected coordinate names, retaining only the Gram factors. -/
def word (C : Finset σ) (r : C → UpperPair ι) : Gram (K:=K) (ι:=ι) :=
  ∏ c : C, X (r c)

/-- A completely explicit, finite coefficient formula for E_C. -/
def extractValue (C : Finset σ) (h : Components (K:=K) (ι:=ι) (σ:=σ)) :
    Gram (K:=K) (ι:=ι) :=
  ∑ r : C → UpperPair ι, (h.coeff (pattern C r)) • word C r

@[simp] theorem extractValue_zero (C : Finset σ) :
    extractValue (K:=K) (ι:=ι) C 0 = 0 := by
  simp [extractValue]

theorem extractValue_add (C : Finset σ)
    (h h' : Components (K:=K) (ι:=ι) (σ:=σ)) :
    extractValue C (h+h') = extractValue C h + extractValue C h' := by
  simp [extractValue,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,add_smul,Finset.sum_add_distrib]

theorem extractValue_smul (C : Finset σ) (a : K)
    (h : Components (K:=K) (ι:=ι) (σ:=σ)) :
    extractValue C (a • h) = a • extractValue C h := by
  simp [extractValue,coeff_smul,smul_smul,Finset.smul_sum]

/-- E_C is a linear map obtained from actual coefficients, not a Reynolds map. -/
def extract (C : Finset σ) :
    Components (K:=K) (ι:=ι) (σ:=σ) →ₗ[K] Gram (K:=K) (ι:=ι) where
  toFun := extractValue C
  map_add' := extractValue_add C
  map_smul' := extractValue_smul C

@[simp] theorem extract_apply (C : Finset σ)
    (h : Components (K:=K) (ι:=ι) (σ:=σ)) :
    extract C h = ∑ r : C → UpperPair ι, (h.coeff (pattern C r)) • word C r := rfl

/-- The empty selected-coordinate set reads the constant coefficient. -/
theorem extract_empty (h : Components (K:=K) (ι:=ι) (σ:=σ)) :
    extract (∅ : Finset σ) h = MvPolynomial.C (h.coeff 0) := by
  change extractValue (∅ : Finset σ) h = _
  simp [extractValue,pattern,word,Algebra.smul_def]

/-- The homogeneous component used in the residual factorial identity,
defined explicitly so that its meaning does not depend on an imported alias. -/
def homogeneousPiece (d : ℕ) (f : Gram (K:=K) (ι:=ι)) : Gram (K:=K) (ι:=ι) :=
  ∑ a ∈ f.support.filter (fun a => a.degree = d), monomial a (f.coeff a)

/-- In the standard complex bilinear metric, this is exactly the Gram
substitution used in the coefficient-extraction argument. -/
theorem theta_identity_X (e : UpperPair ι) :
    theta (σ:=σ) (1 : Matrix σ σ K) (X e) =
      ∑ a : σ, X (e.1.1,a) * X (e.1.2,a) := by
  simp [theta,ConstrainedGramActual.componentBilin,ConstrainedGramActual.hard,
    Matrix.toBilin'_apply,Matrix.one_apply]

end
end YMEYM.ConstrainedGramExtraction
