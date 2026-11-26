import YMEYM.ActualPeriodPoleRemoval20261008
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Exactly one relation: the sum of all independent finite pair entries is
zero. The extreme endpoint entry is explicitly eliminated. No additional row,
Gram, momentum-realization or physical-amplitude identity is imposed. -/
noncomputable section
namespace YMEYM.FinitePairQuotient20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualSubtreeClusters20261008
open YMEYM.ActualClusterDivisors20261008 YMEYM.LinearDivisorCriterion255

abbrev FreePair (m : ℕ) := {ab : CommonPair m // ab ≠ wholeFinitePair m}
abbrev FreePolynomial (m : ℕ) := MvPolynomial (FreePair m) ℂ
abbrev FreeParameter (m : ℕ) := FreePair m → ℂ

def totalSigma (m : ℕ) : PairPolynomial m := linForm (fun _ => 1)

def freeSection (m : ℕ) : FreePolynomial m →ₐ[ℂ] PairPolynomial m := rename Subtype.val

def substitutionGenerator {m : ℕ} (ab : CommonPair m) : FreePolynomial m :=
  if h : ab = wholeFinitePair m then -∑ b : FreePair m, X b else X ⟨ab, h⟩

def totalSubstitution (m : ℕ) : PairPolynomial m →ₐ[ℂ] FreePolynomial m :=
  aeval substitutionGenerator

theorem sum_pairs_split {m : ℕ} {A : Type*} [AddCommMonoid A] (f : CommonPair m → A) :
    (∑ ab, f ab) = f (wholeFinitePair m) + ∑ ab : FreePair m, f ab.val := by
  simpa [Fintype.sum_option, add_comm] using ((Equiv.optionSubtypeNe (wholeFinitePair m)).sum_comp f).symm

theorem freeSection_X {m : ℕ} (ab : FreePair m) : freeSection m (X ab) = X ab.val :=
  rename_X _ _

theorem freeSection_injective (m : ℕ) : Function.Injective (freeSection m) :=
  rename_injective Subtype.val Subtype.val_injective

theorem totalSubstitution_X {m : ℕ} (ab : CommonPair m) :
    totalSubstitution m (X ab) = substitutionGenerator ab := aeval_X _ _

theorem totalSubstitution_X_extreme (m : ℕ) :
    totalSubstitution m (X (wholeFinitePair m)) = -∑ ab : FreePair m, X ab := by
  simp [totalSubstitution_X, substitutionGenerator]

theorem totalSubstitution_X_free {m : ℕ} (ab : FreePair m) :
    totalSubstitution m (X ab.val) = X ab := by
  simp [totalSubstitution_X, substitutionGenerator, ab.property]

theorem totalSubstitution_freeSection (m : ℕ) :
    (totalSubstitution m).comp (freeSection m) = AlgHom.id ℂ (FreePolynomial m) := by
  apply MvPolynomial.algHom_ext
  intro ab
  simp [AlgHom.comp_apply, freeSection_X, totalSubstitution_X_free]

theorem totalSubstitution_freeSection_apply {m : ℕ} (P : FreePolynomial m) :
    totalSubstitution m (freeSection m P) = P :=
  DFunLike.congr_fun (totalSubstitution_freeSection m) P

theorem totalSigma_split (m : ℕ) :
    totalSigma m = X (wholeFinitePair m) + freeSection m (∑ ab : FreePair m, X ab) := by
  simp only [totalSigma, linForm, C_1, one_mul]
  rw [sum_pairs_split]
  simp only [map_sum, freeSection_X]

/-- The accepted linear hyperplane retraction is exactly section after elimination. -/
theorem freeSection_totalSubstitution (m : ℕ) :
    (freeSection m).comp (totalSubstitution m) = psi (fun _ => 1) (wholeFinitePair m) := by
  apply MvPolynomial.algHom_ext
  intro ab
  by_cases ha : ab = wholeFinitePair m
  · subst ab
    simp only [AlgHom.comp_apply, totalSubstitution_X_extreme, map_neg, map_sum,
      freeSection_X, psi_X, retr, inv_one, C_1, one_mul, ite_true]
    rw [← totalSigma, totalSigma_split]
    simp only [map_sum, freeSection_X]
    ring
  · simp [AlgHom.comp_apply, totalSubstitution_X, substitutionGenerator, ha,
      freeSection_X, psi_X, retr]

theorem totalSubstitution_eq_zero_iff {m : ℕ} (P : PairPolynomial m) :
    totalSubstitution m P = 0 ↔ totalSigma m ∣ P := by
  have he : freeSection m (totalSubstitution m P) = psi (fun _ => 1) (wholeFinitePair m) P :=
    DFunLike.congr_fun (freeSection_totalSubstitution m) P
  rw [← (freeSection_injective m).eq_iff, map_zero, he]
  exact (dvd_iff_psi_eq_zero (fun _ => (1 : ℂ)) (wholeFinitePair m) one_ne_zero P).symm

theorem totalSubstitution_kernel (m : ℕ) :
    RingHom.ker (totalSubstitution m).toRingHom = Ideal.span {totalSigma m} := by
  ext P
  rw [RingHom.mem_ker]
  change totalSubstitution m P = 0 ↔ P ∈ Ideal.span {totalSigma m}
  rw [totalSubstitution_eq_zero_iff, Ideal.mem_span_singleton]

def totalIdeal (m : ℕ) : Ideal (PairPolynomial m) := Ideal.span {totalSigma m}

/-- Explicit coordinate-ring isomorphism for the sole finite total-pair-zero relation. -/
def totalQuotientEquiv (m : ℕ) : (PairPolynomial m ⧸ totalIdeal m) ≃ₐ[ℂ] FreePolynomial m :=
  (Ideal.quotientEquivAlgOfEq ℂ (totalSubstitution_kernel m).symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (fun P => totalSubstitution_freeSection_apply P))

theorem totalQuotientEquiv_mk {m : ℕ} (P : PairPolynomial m) :
    totalQuotientEquiv m (Ideal.Quotient.mk (totalIdeal m) P) = totalSubstitution m P := by
  change (Ideal.quotientKerAlgEquivOfRightInverse (fun P => totalSubstitution_freeSection_apply P))
    ((Ideal.quotientEquivAlgOfEq ℂ (totalSubstitution_kernel m).symm)
      (Ideal.Quotient.mk (Ideal.span {totalSigma m}) P)) = _
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rfl

theorem totalQuotientEquiv_symm {m : ℕ} (P : FreePolynomial m) :
    (totalQuotientEquiv m).symm P = Ideal.Quotient.mk (totalIdeal m) (freeSection m P) := by
  apply (totalQuotientEquiv m).injective
  rw [AlgEquiv.apply_symm_apply, totalQuotientEquiv_mk, totalSubstitution_freeSection_apply]

def totalZeroTableMap (m : ℕ) : FreeParameter m →L[ℂ] CommonParameter m :=
  ContinuousLinearMap.pi (fun ab => if h : ab = wholeFinitePair m then
    -∑ b : FreePair m, ContinuousLinearMap.proj b else ContinuousLinearMap.proj ⟨ab, h⟩)

theorem totalZeroTableMap_extreme {m : ℕ} (q : FreeParameter m) :
    totalZeroTableMap m q (wholeFinitePair m) = -∑ ab, q ab := by
  simp [totalZeroTableMap]

theorem totalZeroTableMap_free {m : ℕ} (q : FreeParameter m) (ab : FreePair m) :
    totalZeroTableMap m q ab.val = q ab := by
  simp [totalZeroTableMap, ab.property]

theorem totalZeroTableMap_sum {m : ℕ} (q : FreeParameter m) :
    (∑ ab : CommonPair m, totalZeroTableMap m q ab) = 0 := by
  rw [sum_pairs_split, totalZeroTableMap_extreme]
  simp only [totalZeroTableMap_free, neg_add_cancel]

theorem totalZeroTableMap_exhausts {m : ℕ} (s : CommonParameter m) (hs : ∑ ab, s ab = 0) :
    totalZeroTableMap m (fun ab : FreePair m => s ab.val) = s := by
  funext ab
  by_cases ha : ab = wholeFinitePair m
  · subst ab
    rw [totalZeroTableMap_extreme]
    rw [sum_pairs_split] at hs
    linear_combination -hs
  · exact totalZeroTableMap_free _ ⟨ab, ha⟩

theorem totalSubstitution_eval {m : ℕ} (P : PairPolynomial m) (q : FreeParameter m) :
    eval q (totalSubstitution m P) = eval (totalZeroTableMap m q) P := by
  apply MvPolynomial.induction_on P
  · intro a
    simp [totalSubstitution]
  · intro P Q hP hQ
    simp only [map_add, hP, hQ]
  · intro P ab hP
    rw [map_mul, map_mul, totalSubstitution_X, hP]
    by_cases ha : ab = wholeFinitePair m
    · subst ab
      simp [substitutionGenerator, totalZeroTableMap_extreme]
    · simp [substitutionGenerator, ha, totalZeroTableMap]

theorem substitutionGenerator_homogeneous {m : ℕ} (ab : CommonPair m) :
    (substitutionGenerator ab).IsHomogeneous 1 := by
  unfold substitutionGenerator
  split_ifs
  · exact (IsHomogeneous.sum Finset.univ _ 1 (fun b _ => isHomogeneous_X ℂ b)).neg
  · exact isHomogeneous_X ℂ _

theorem totalSubstitution_homogeneous {m w : ℕ} (P : PairPolynomial m)
    (hP : P.IsHomogeneous w) : (totalSubstitution m P).IsHomogeneous w := by
  simpa only [totalSubstitution, one_mul] using hP.aeval substitutionGenerator substitutionGenerator_homogeneous

theorem freePair_zero_empty : IsEmpty (FreePair 0) := by
  refine ⟨fun ab => ?_⟩
  exact properCluster_zero_empty.false ⟨ab.val, (properCluster_iff_not_whole ab.val).mpr ab.property⟩

theorem totalSigma_zero : totalSigma 0 = X (wholeFinitePair 0) := by
  let : IsEmpty (FreePair 0) := freePair_zero_empty
  rw [totalSigma_split]
  simp

/-- Empty free-variable dimension is exactly the coefficient field. -/
def zeroDimQuotientEquiv : (PairPolynomial 0 ⧸ totalIdeal 0) ≃ₐ[ℂ] ℂ := by
  let : IsEmpty (FreePair 0) := freePair_zero_empty
  exact (totalQuotientEquiv 0).trans (MvPolynomial.isEmptyAlgEquiv ℂ (FreePair 0))

end YMEYM.FinitePairQuotient20261008
