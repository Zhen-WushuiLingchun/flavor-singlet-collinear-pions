import Mathlib
import YMEYM.FixedSumJacobian
import YMEYM.FixedSumThirdLegCoordinates
import YMEYM.GenericCutCancellation

/-!
# Actual conserved Mandelstam map

Derived from a user-supplied web proof candidate. The original submission
was NOT_RUN; this repaired source has a separate local kernel receipt.
The complete low-degree injection is not claimed by this module.

Research snapshot: 6c0c71d1b9f5e349c0c32e936f76caa0596b5213
Lean: leanprover/lean4:v4.33.0
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d

`none` denotes the eliminated final external leg.  `some i` denotes a retained
leg.  The order on `Option ι` is only used to choose one variable per unordered
pair; it does not prescribe the physical cyclic order.

This file constructs S_N -> A/J and its factor through the *actual* linear
conservation ideal.  It also proves generic vanishing -> membership in that
map's kernel, using the baseline's proved primeness, not a primeness premise.
It does NOT assert low-degree injectivity or a Gram-kernel equality.
-/

namespace YMEYM.ConstrainedGramActual

set_option autoImplicit false
noncomputable section
open MvPolynomial

/-- One variable per pair of distinct labels. -/
abbrev StrictPair (ν : Type*) [LinearOrder ν] :=
  { p : ν × ν // p.1 < p.2 }

section FormalEntries
variable {K ν R : Type*} [CommRing K] [LinearOrder ν]
variable [CommRing R] [Algebra K R]

/-- Symmetric off-diagonal Mandelstam entry; the diagonal is zero by definition. -/
def offEntry (i j : ν) : MvPolynomial (StrictPair ν) K :=
  if h : i < j then X ⟨(i,j),h⟩
  else if h : j < i then X ⟨(j,i),h⟩ else 0

@[simp] theorem offEntry_self (i : ν) : offEntry (K:=K) i i = 0 := by
  simp [offEntry]

/-- Evaluate the independent variables in a symmetric matrix. -/
def offEval (b : ν → ν → R) : MvPolynomial (StrictPair ν) K →ₐ[K] R :=
  aeval (fun e => b e.1.1 e.1.2)

theorem offEval_offEntry (b : ν → ν → R) (hb : ∀ i j, b i j = b j i)
    (i j : ν) :
    offEval (K:=K) b (offEntry i j) = b i j - if i=j then b i i else 0 := by
  rcases lt_trichotomy i j with h | h | h
  · simp [offEntry,offEval,h,ne_of_lt h]
  · subst j
    simp [offEntry,offEval]
  · simp [offEntry,offEval,h,not_lt_of_ge (le_of_lt h),ne_of_gt h,hb j i]

variable [Fintype ν]

def row (i : ν) : MvPolynomial (StrictPair ν) K := ∑ j, offEntry i j

def rowIdeal : Ideal (MvPolynomial (StrictPair ν) K) :=
  Ideal.span (Set.range (row (K:=K) (ν:=ν)))

/-- Removing the diagonal from a zero-row-sum symmetric matrix leaves minus
its diagonal. This fixes, in particular, the factor of two in the physical map. -/
theorem offEval_row (b : ν → ν → R) (hb : ∀ i j, b i j = b j i)
    (hz : ∀ i, ∑ j, b i j = 0) (i : ν) :
    offEval (K:=K) b (row i) = -b i i := by
  simp only [row,map_sum,offEval_offEntry b hb,Finset.sum_sub_distrib]
  simp [hz]

end FormalEntries

section Components
variable {K ι σ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]

local instance optionLinearOrder : LinearOrder (Option ι) :=
  inferInstanceAs (LinearOrder (WithBot ι))

abbrev Component := MvPolynomial (ι × σ) K
abbrev Mandelstam := MvPolynomial (StrictPair (Option ι)) K

/-- Actual retained component variables. -/
def hard (i : ι) : σ → Component (K:=K) (ι:=ι) (σ:=σ) := fun a => X (i,a)

/-- Actual eliminated last leg, definitionally using the baseline polynomial. -/
def momentum : Option ι → σ → Component (K:=K) (ι:=ι) (σ:=σ)
  | none => FixedSumJacobian.finalPolynomial (0 : σ → K)
  | some i => hard i

@[simp] theorem momentum_none :
    momentum (K:=K) (ι:=ι) (σ:=σ) none = -∑ i, hard i := by
  funext a
  simp [momentum,hard,FixedSumJacobian.finalPolynomial,Finset.sum_apply]

/-- Conservation is a polynomial identity before imposing any shell equation. -/
theorem momentum_sum :
    (∑ i, momentum (K:=K) (ι:=ι) (σ:=σ) i) = 0 := by
  rw [Fintype.sum_option,momentum_none]
  simp [momentum]

/-- The bilinear form over the actual component polynomial ring. -/
def componentBilin (G : Matrix σ σ K) :=
  Matrix.toBilin' (G.map (algebraMap K (Component (K:=K) (ι:=ι) (σ:=σ))))

/-- Symmetry is transferred by its matrix entries, not by a new assumption
on the extended coefficient ring. -/
theorem componentBilin_symm (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (p q : σ → Component (K:=K) (ι:=ι) (σ:=σ)) :
    componentBilin (ι:=ι) G p q = componentBilin G q p := by
  have hmat : ∀ a b, G a b = G b a := by
    intro a b
    simpa using hs (Pi.single a 1) (Pi.single b 1)
  simp only [componentBilin,Matrix.toBilin'_apply,Matrix.map_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hmat b a]
  ring

/-- Normalization: s_ij = 2 <k_i,k_j>, including the eliminated leg. -/
def physicalMatrix (G : Matrix σ σ K) (i j : Option ι) :
    Component (K:=K) (ι:=ι) (σ:=σ) :=
  2 * componentBilin G (momentum i) (momentum j)

theorem physicalMatrix_symm (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (i j : Option ι) : physicalMatrix (ι:=ι) G i j = physicalMatrix G j i := by
  unfold physicalMatrix
  congr 1
  exact componentBilin_symm G hs _ _

theorem physicalMatrix_rowSum (G : Matrix σ σ K) (i : Option ι) :
    (∑ j, physicalMatrix (ι:=ι) G i j) = 0 := by
  simp only [physicalMatrix,← Finset.mul_sum,← map_sum,momentum_sum,map_zero,mul_zero]

theorem physicalMatrix_diag (G : Matrix σ σ K) (i : Option ι) :
    physicalMatrix (ι:=ι) G i i =
      2 * FixedSumJacobian.constraint (ι:=ι) G (0 : σ → K) i := by
  cases i <;> rfl

/-- Raw polynomial pullback S_N -> A. -/
def raw (G : Matrix σ σ K) :
    Mandelstam (K:=K) (ι:=ι) →ₐ[K] Component (K:=K) (ι:=ι) (σ:=σ) :=
  offEval (physicalMatrix G)

/-- Exact pre-quotient identity. Conservation generators pull back to minus
twice the ORIGINAL mass-shell generators. -/
theorem raw_row (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x) (i : Option ι) :
    raw (ι:=ι) G (row i) =
      -2 * FixedSumJacobian.constraint (ι:=ι) G (0 : σ → K) i := by
  rw [raw,offEval_row _ (physicalMatrix_symm G hs) (physicalMatrix_rowSum G),
    physicalMatrix_diag]
  ring

/-- This is the original baseline ideal, not a radical or a substituted Gram ideal. -/
abbrev shellIdeal (G : Matrix σ σ K) : Ideal (Component (K:=K) (ι:=ι) (σ:=σ)) :=
  FixedSumJacobian.ideal (ι:=ι) G (0 : σ → K)

def physical (G : Matrix σ σ K) :
    Mandelstam (K:=K) (ι:=ι) →ₐ[K] Component (K:=K) (ι:=ι) (σ:=σ) ⧸ shellIdeal G :=
  (Ideal.Quotient.mkₐ K (shellIdeal G)).comp (raw G)

theorem physical_row_zero (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x) (i : Option ι) :
    physical (ι:=ι) G (row i) = 0 := by
  change Ideal.Quotient.mk (shellIdeal G) (raw G (row i)) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [raw_row G hs]
  exact (shellIdeal G).mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)

theorem rowIdeal_le_kernel (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x) :
    rowIdeal (K:=K) (ν:=Option ι) ≤ RingHom.ker (physical G).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact physical_row_zero G hs i

/-- THE ACTUAL requested homomorphism R_N -> A/J. -/
def constrained (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x) :
    (Mandelstam (K:=K) (ι:=ι) ⧸ rowIdeal (K:=K) (ν:=Option ι)) →ₐ[K]
      (Component (K:=K) (ι:=ι) (σ:=σ) ⧸ shellIdeal G) :=
  Ideal.Quotient.liftₐ _ (physical G) (fun p hp => rowIdeal_le_kernel G hs hp)

@[simp] theorem constrained_mk (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (f : Mandelstam (K:=K) (ι:=ι)) :
    constrained G hs (Ideal.Quotient.mk _ f) = physical G f := rfl

/-- Evaluation dictionary for every generator, including the final leg. -/
theorem aeval_raw_X (G : Matrix σ σ K) (x : ι × σ → K)
    (e : StrictPair (Option ι)) :
    aeval x (raw G (X e)) =
      2 * Matrix.toBilin' G
        (fun a => aeval x (momentum (K:=K) (ι:=ι) (σ:=σ) e.1.1 a))
        (fun a => aeval x (momentum (K:=K) (ι:=ι) (σ:=σ) e.1.2 a)) := by
  simp [raw,offEval,physicalMatrix,componentBilin,Matrix.toBilin'_apply]

variable [IsAlgClosed K]

/-- An unconditional use of the baseline's proven primeness. No kernel,
invariant exactness or low-degree faithfulness is assumed. -/
theorem generic_vanishing_mem_shell (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft)
    (hD : 4 ≤ Fintype.card σ) (hN : 4 ≤ Fintype.card ι + 1)
    {g : Component (K:=K) (ι:=ι) (σ:=σ)} (hg : g ∉ shellIdeal G)
    (f : Mandelstam (K:=K) (ι:=ι))
    (hvan : ∀ x : ι × σ → K, x ∈ zeroLocus K (shellIdeal G) →
      aeval x g ≠ 0 → aeval x (raw G f) = 0) : raw G f ∈ shellIdeal G := by
  letI := FixedSumThirdLegCoordinates.actual_ideal_isPrime G hs hG hD hN (0 : σ → K)
  exact GenericCutCancellation.mem_of_forall_aeval_eq_zero_on_regularLocus
    (shellIdeal G) hg hvan

/-- Generic physical vanishing reaches the actual constrained map's kernel.
The degree-dependent implication from this equality to f=0 is intentionally
NOT asserted in this candidate file. -/
theorem generic_vanishing_constrained_zero (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft)
    (hD : 4 ≤ Fintype.card σ) (hN : 4 ≤ Fintype.card ι + 1)
    {g : Component (K:=K) (ι:=ι) (σ:=σ)} (hg : g ∉ shellIdeal G)
    (f : Mandelstam (K:=K) (ι:=ι))
    (hvan : ∀ x : ι × σ → K, x ∈ zeroLocus K (shellIdeal G) →
      aeval x g ≠ 0 → aeval x (raw G f) = 0) :
    constrained G hs (Ideal.Quotient.mk _ f) = 0 := by
  change Ideal.Quotient.mk (shellIdeal G) (raw G f) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (generic_vanishing_mem_shell G hs hG hD hN hg f hvan)

end Components
end
end YMEYM.ConstrainedGramActual
