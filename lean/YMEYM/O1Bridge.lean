import YMEYM.LinearDivisorCriterion255
import YMEYM.GramTableDeterminacy256
import YMEYM.EndgameFrame262

/-! Root wave-5 audit successor only. Proves definitional bridges to the
actual 009 objects; it does not prove C3, C4, or a paper amplitude statement. -/

set_option autoImplicit false

namespace YMEYM.RootWave5Contact20261001

noncomputable section

theorem strictPair_eq_009 (ν : Type*) [LinearOrder ν] :
    LinearDivisorCriterion255.StrictPair ν = ConstrainedGramActual.StrictPair ν := rfl

theorem offEntry_eq_009 (K ν : Type*) [Field K] [LinearOrder ν] (i j : ν) :
    LinearDivisorCriterion255.offEntry (K := K) i j =
      ConstrainedGramActual.offEntry (K := K) i j := rfl

theorem row_eq_009 (K ν : Type*) [Field K] [LinearOrder ν] [Fintype ν] (i : ν) :
    LinearDivisorCriterion255.row (K := K) i =
      ConstrainedGramActual.row (K := K) i := rfl

theorem rowIdeal_eq_009_generic (K ν : Type*) [Field K] [LinearOrder ν] [Fintype ν] :
    LinearDivisorCriterion255.rowIdeal (K := K) (ν := ν) =
      ConstrainedGramActual.rowIdeal (K := K) (ν := ν) := rfl

theorem optionOrder_eq_009 (h : ℕ) :
    LinearDivisorCriterion255.optionOrder h =
      ConstrainedGramActual.optionLinearOrder (ι := Fin h) := rfl

attribute [local instance] LinearDivisorCriterion255.optionOrder

theorem rowIdeal_eq_009 (K : Type*) [Field K] (h : ℕ) :
    LinearDivisorCriterion255.rowIdeal (K := K) (ν := Option (Fin h)) =
      ConstrainedGramActual.rowIdeal (K := K) (ν := Option (Fin h)) := rfl

theorem rowIdeal_isPrime_009 (K : Type*) [Field K] [CharZero K] (h : ℕ) (hh : 2 ≤ h) :
    (ConstrainedGramActual.rowIdeal (K := K) (ν := Option (Fin h))).IsPrime := by
  change (LinearDivisorCriterion255.rowIdeal (K := K) (ν := Option (Fin h))).IsPrime
  exact LinearDivisorCriterion255.rowIdeal_isPrime hh

theorem quotient_isDomain_009 (K : Type*) [Field K] [CharZero K] (h : ℕ) (hh : 2 ≤ h) :
    IsDomain (MvPolynomial (ConstrainedGramActual.StrictPair (Option (Fin h))) K ⧸
      ConstrainedGramActual.rowIdeal (K := K) (ν := Option (Fin h))) := by
  change IsDomain (MvPolynomial (LinearDivisorCriterion255.OPair h) K ⧸
    LinearDivisorCriterion255.rowIdeal (K := K) (ν := Option (Fin h)))
  exact LinearDivisorCriterion255.quotient_isDomain hh

theorem legOf_eq_262 {V : Type*} (k : ℕ → V) (P : V) (h : ℕ) :
    GramTableDeterminacy256.legOf k P h = EndgameFrame262.legOf k P h := rfl

theorem physTable_eq_262 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (h : ℕ) (leg : Option (Fin h) → V) :
    LinearDivisorCriterion255.physTable B leg = EndgameFrame262.physTable B leg := rfl

theorem physTable_parent_hard_twice_half {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (h : ℕ) (a : Fin h) :
    EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)
        ⟨(none, some a), by simp⟩ =
      2 * DiskSource.mandelstam B k P (h + 2) (h + 1) ((a : ℕ) + 1) := by
  rw [GramTableDeterminacy256.mandelstam_none_some]
  rfl

end

end YMEYM.RootWave5Contact20261001
