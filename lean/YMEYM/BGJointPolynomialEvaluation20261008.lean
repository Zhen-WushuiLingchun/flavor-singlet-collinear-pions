import YMEYM.BGAffineTransverse20261008

/-! Genuine C-to-Laurent transfer. The uniform actual recursion is evaluated
jointly at every regular complex table and at the given regular Laurent table.
Clearing Delta proves equality of the resulting polynomial and the frozen BG
representative; no complex pointwise rational identity is applied to Laurent. -/
noncomputable section
namespace YMEYM.BGJointPolynomialEvaluation20261008
set_option autoImplicit false
set_option maxHeartbeats 10000000
open scoped BigOperators
open MvPolynomial DiskPeriodBG BGAffineTransverse20261008 BGFieldTransport20261008
open ActualPeriodTransport20261007 ActualSubtreeClusters20261008 ActualClusterDivisors20261008
open FinitePairQuotient20261008 FinitePairChannelDivisors20261008
open BGCommonPairDictionary20261008 BGActualPolynomialNumerator20261008 BGCommonDenominator20261008
open BGProperIntervalProduct20261008 BGSquarefreeRecursion20261008
open BGActualReference20261008 BGRawPhase20261008

abbrev RegularFreeParameter (m : ℕ) := {q : FreeParameter m // eval q (freeDenominator m) ≠ 0}
abbrev JointPoint (m : ℕ) := Sum (RegularFreeParameter m) Unit

def jointEvaluation {m : ℕ} (u : FreePair m → LaurentSeries ℂ) (x : JointPoint m) :
    FreePolynomial m →+* LaurentSeries ℂ :=
  match x with
  | .inl q => constantLaurent.comp (eval q.val)
  | .inr _ => eval₂Hom constantLaurent u

def jointFamilyEvaluation {m : ℕ} (u : FreePair m → LaurentSeries ℂ) :
    FreePolynomial m →+* (JointPoint m → LaurentSeries ℂ) := RingHom.pi (jointEvaluation u)

def jointTable {m : ℕ} (u : FreePair m → LaurentSeries ℂ) (x : JointPoint m) :
    ℕ → ℕ → LaurentSeries ℂ := polynomialTable (jointEvaluation u x)

theorem jointFamilyEvaluation_apply {m : ℕ} (u : FreePair m → LaurentSeries ℂ)
    (P : FreePolynomial m) (x : JointPoint m) :
    jointFamilyEvaluation u P x = jointEvaluation u x P := rfl

theorem jointTable_complex {m : ℕ} (u : FreePair m → LaurentSeries ℂ)
    (q : RegularFreeParameter m) :
    jointTable u (.inl q) = fun i j => constantLaurent (bgTable (totalZeroTableMap m q.val) i j) := by
  funext i j
  change constantLaurent (eval q.val (freeEntry m i j)) = _
  rw [freeEntry_eval]

theorem jointTable_regular {m : ℕ} (u : FreePair m → LaurentSeries ℂ)
    (hD : eval₂Hom constantLaurent u (freeDenominator m) ≠ 0) (x : JointPoint m) :
    BGIntervalLocality172.ProperIntervalRegular (jointTable u x) (domainWord m) := by
  apply proper_regular_of_pden_ne_zero
  rw [jointTable,polynomialTable_denominator]
  cases x with
  | inl q =>
    change constantLaurent (eval q.val (freeDenominator m)) ≠ 0
    intro hz
    exact q.property (constantLaurent_injective (hz.trans (map_zero constantLaurent).symm))
  | inr _ => exact hD

/-- Uniform polynomials are DERIVED simultaneously at complex and Laurent
points by the original generic family recursion. -/
theorem joint_literal_polynomials {m : ℕ} (u : FreePair m → LaurentSeries ℂ)
    (hD : eval₂Hom constantLaurent u (freeDenominator m) ≠ 0) (B : List ℕ) :
    ∃ P₀ P₂ : FreePolynomial m,
      (∀ x : JointPoint m, jointEvaluation u x P₀ =
        (numer (jointTable u x) (domainWord m) B).1 * jointEvaluation u x (freeDenominator m)) ∧
      (∀ x : JointPoint m, jointEvaluation u x P₂ =
        (numer (jointTable u x) (domainWord m) B).2 * jointEvaluation u x (freeDenominator m)) := by
  let ss := jointTable u
  have hs (i j : ℕ) : (fun x : JointPoint m => ss x i j) ∈ (jointFamilyEvaluation u).range :=
    ⟨freeEntry m i j,rfl⟩
  have hn := (literal_numer_current_cleared (jointFamilyEvaluation u).range ss hs (domainWord m)).1
    (jointTable_regular u hD) B
  obtain ⟨P₀,hP₀⟩ := hn.1
  obtain ⟨P₂,hP₂⟩ := hn.2
  refine ⟨P₀,P₂,?_,?_⟩
  · intro x
    have hh := congrFun hP₀ x
    simpa only [jointFamilyEvaluation_apply,pden_apply,ss,jointTable,
      polynomialTable_denominator] using hh
  · intro x
    have hh := congrFun hP₂ x
    simpa only [jointFamilyEvaluation_apply,pden_apply,ss,jointTable,
      polynomialTable_denominator] using hh

def laurentRawCoefficient {m : ℕ} (s : ℕ → ℕ → LaurentSeries ℂ)
    (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) : LaurentSeries ℂ :=
  if w.val=0 then constantLaurent (rawPhase m) * (numer s (domainWord m) (integrandWord Q)).1
  else if w.val=1 then 0 else constantLaurent (riemannZeta 2 * rawPhase m) *
    (numer s (domainWord m) (integrandWord Q)).2

theorem freeBGNumerator_regular_eval {m : ℕ} (Q : Equiv.Perm (CommonPoint m))
    (w : Fin 3) (q : FreeParameter m) (hq : eval q (freeDenominator m) ≠ 0) :
    eval q (freeBGNumerator Q w) =
      rawBGCoefficient (totalZeroTableMap m q) Q w * eval q (freeDenominator m) := by
  exact ((eq_div_iff hq).mp (actual_BG_total_zero_common_denominator Q w q hq)).symm

/-- The frozen CHOSEN homogeneous numerator now has a proved Laurent-field
representation, by joint recursion and polynomial uniqueness over C. -/
theorem actual_BG_laurent_polynomial_representation {m : ℕ}
    (u : FreePair m → LaurentSeries ℂ)
    (hD : eval₂Hom constantLaurent u (freeDenominator m) ≠ 0)
    (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) :
    eval₂Hom constantLaurent u (freeBGNumerator Q w) =
      laurentRawCoefficient (polynomialTable (eval₂Hom constantLaurent u)) Q w *
        eval₂Hom constantLaurent u (freeDenominator m) := by
  obtain ⟨P₀,P₂,hP₀,hP₂⟩ := joint_literal_polynomials u hD (integrandWord Q)
  have hc₀ (q : FreeParameter m) (hq : eval q (freeDenominator m) ≠ 0) :
      eval q P₀ = (numer (bgTable (totalZeroTableMap m q)) (domainWord m) (integrandWord Q)).1 *
        eval q (freeDenominator m) := by
    apply constantLaurent_injective
    have hh := hP₀ (.inl ⟨q,hq⟩)
    rw [jointTable_complex,numer_map] at hh
    change constantLaurent (eval q P₀) =
      constantLaurent ((numer (bgTable (totalZeroTableMap m q)) (domainWord m) (integrandWord Q)).1) *
        constantLaurent (eval q (freeDenominator m)) at hh
    simpa only [map_mul] using hh
  have hc₂ (q : FreeParameter m) (hq : eval q (freeDenominator m) ≠ 0) :
      eval q P₂ = (numer (bgTable (totalZeroTableMap m q)) (domainWord m) (integrandWord Q)).2 *
        eval q (freeDenominator m) := by
    apply constantLaurent_injective
    have hh := hP₂ (.inl ⟨q,hq⟩)
    rw [jointTable_complex,numer_map] at hh
    change constantLaurent (eval q P₂) =
      constantLaurent ((numer (bgTable (totalZeroTableMap m q)) (domainWord m) (integrandWord Q)).2) *
        constantLaurent (eval q (freeDenominator m)) at hh
    simpa only [map_mul] using hh
  let N : FreePolynomial m := if w.val=0 then C (rawPhase m)*P₀ else
    if w.val=1 then 0 else C (riemannZeta 2 * rawPhase m)*P₂
  have hN : N=freeBGNumerator Q w := by
    apply polynomial_eq_of_regular_eval N _ (freeDenominator m) (freeDenominator_ne_zero m)
    intro q hq
    rw [freeBGNumerator_regular_eval Q w q hq,
      rawBGCoefficient_referenceJet,referenceJet]
    fin_cases w
    · simp only [N,ite_true,map_mul,eval_C]
      rw [hc₀ q hq]
      ring
    · simp [N]
    · simp only [N,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,
        ite_false,map_mul,eval_C]
      rw [hc₂ q hq]
      ring
  rw [← hN]
  have h0 := hP₀ (.inr ())
  have h2 := hP₂ (.inr ())
  fin_cases w
  · simp only [N,ite_true,map_mul,eval₂Hom_C,
      laurentRawCoefficient]
    have hh : eval₂Hom constantLaurent u P₀ =
        (numer (polynomialTable (eval₂Hom constantLaurent u))
          (domainWord m) (integrandWord Q)).1 * eval₂Hom constantLaurent u (freeDenominator m) := h0
    rw [hh]
    ring
  · simp [N,laurentRawCoefficient]
  · simp only [N,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,
      ite_false,map_mul,eval₂Hom_C,laurentRawCoefficient]
    have hh : eval₂Hom constantLaurent u P₂ =
        (numer (polynomialTable (eval₂Hom constantLaurent u))
          (domainWord m) (integrandWord Q)).2 * eval₂Hom constantLaurent u (freeDenominator m) := h2
    rw [hh]
    ring

end YMEYM.BGJointPolynomialEvaluation20261008
