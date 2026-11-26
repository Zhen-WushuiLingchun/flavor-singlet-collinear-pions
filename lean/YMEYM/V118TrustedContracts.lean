import YMEYM.Theorem1Composition270
import YMEYM.QTDSFiniteSource273
import YMEYM.ActualBGContactClosure20261008
import YMEYM.KLTPhysicalEndpoint20261008

/-!
# Explicit v1.18 review contracts

These signatures were written from the pinned manuscript statements and the
reviewed object dictionary. They are explicit propositions, not an inferred
alias of an implementation declaration. The accepted proof is only used after
the proposition has been specified. Definition meanings and all implicit
arguments are frozen separately by `ExportV118Contracts.lean`.

This module does not internalize the physical interpretation dictionaries.
Changing a signature, denominator predicate or semantic definition requires a
new reviewed baseline; a locally editable file is not an access-control system.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators

namespace YMEYM.V118TrustedContracts

universe u v

/-- T1, paper `thm:generic-d` and `eq:alln-conjecture`: all even n >= 6. -/
theorem t1_disk_source {K : Type u} [Field K] [CharZero K] {V : Type v}
    [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (n : ℕ) (hn : 6 ≤ n) (hpar : n % 2 = 0)
    (k : ℕ → V) (P : V) (hsymm : ∀ x y, B x y = B y x)
    (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0)
    (hreg : DiskSource.RegularChannels B k P n) :
    DiskSource.diskSource B k P n
      (DiskActualPeriodSpecialization.actualPeriod K n (DiskSource.mandelstam B k P n)) =
    ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1)) := by
  exact Theorem1Composition270.diskSource_actualPeriod_eq_treeSum
    B n hn hpar k P hsymm hnull hP hcons hreg

open CayleyTrees QTDSQuarticTreeSum237 QTDSPolarizedRoot QTDSFiniteSource273 QTDSSourceCoefficient272

/-- `prop:finite-source` / `eq:qtds-alln`: both global alternating assignments,
literal root sums 1/48 and 1/24, no parent-mass or Gram restriction. -/
theorem qtds_finite_source {K : Type u} [Field K] [CharZero K]
    {q : Type v} [Fintype q] [DecidableEq q]
    {g : Matrix q q K} (hg : g.IsSymm) {im : K} (him : im ^ 2 = -1)
    (w : List (q → K)) (h4 : 4 ≤ w.length) (heven : w.length % 2 = 0)
    (hmass : ∀ x ∈ w, Matrix.toBilin' g x x = 0)
    (hprop : ∀ j : ℕ, ∀ z : List (q → K), z <:+: w.rotate j →
      3 ≤ z.length → z.length % 2 = 1 → prop (Matrix.toBilin' g) z ≠ 0)
    (s : ℕ) (hs : s < 2) :
    (∀ s' : ℕ, s' < 2 → ChiralAction.treeSum (Matrix.toBilin' g) (-w.sum) w =
      quarticSourceTreeSum (Matrix.toBilin' g) (-w.sum)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s' w) ∧
    (1 / 48 : K) * ((List.range w.length).map fun j =>
      cayleyUpperRoot g im (-w.sum) s w j + cayleyLowerRoot g im (-w.sum) s w j).sum =
      ChiralAction.treeSum (Matrix.toBilin' g) (-w.sum) w ∧
    (1 / 24 : K) * ((List.range w.length).map fun j =>
      quarticRoot g im (-w.sum) (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s w j).sum =
      quarticSourceTreeSum (Matrix.toBilin' g) (-w.sum)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s w := by
  exact QTDSFiniteSource273.finite_source_actual_conserved hg him w h4 heven hmass hprop s hs

open MvPolynomial ActualPeriodTransport20261007 FinitePairQuotient20261008
  ActualBGContactUniqueness20261008 BGCommonDenominator20261008 BGRawPhase20261008
  ActualPeriodCoefficientPolynomials20261007 CornerDirectionalCoefficients20261005
  WorldsheetPeanoIdentities20261005 ActualPeriodAssembly20261007 ActualClusterDivisors20261008
  ActualPeriodPoleRemoval20261008

/-- All dimensions/orderings and weights 0,1,2: the cleared difference is zero. -/
theorem worldsheet_BG_polynomial (m : ℕ) (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) :
    actualBGDifference w Q = 0 := by
  exact ActualBGContactClosure20261008.actual_BG_difference_zero m Q w

/-- Rational coefficient equality on the actual complex regular slice. -/
theorem worldsheet_BG_regular (m : ℕ) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3)
    (htotal : (∑ ab : CommonPair m, s ab) = 0)
    (hD : eval s (commonDenominator m) ≠ 0) :
    actualCoefficient w s Q = rawBGCoefficient s Q w := by
  exact ActualBGContactClosure20261008.actual_BG_regular_original m s Q w htotal hD

/-- `eq:ordered-period-bg`: second-order right Peano coefficients, a>0 real.
The literal integral uses the original convergence cone; no all-order analytic
or singular integral evaluation claim is included. -/
theorem worldsheet_Peano (m : ℕ) (s : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m))
    (htotal : (∑ ab : CommonPair m, s ab) = 0)
    (hD : eval s (commonDenominator m) ≠ 0) (hcone : s ∈ convergenceCone m) :
    HasRightCoefficients2 (fun a : ℝ => (a : ℂ)^m * actualPeriod ((a : ℂ) • s) Q)
      (rawBGCoefficient s Q 0) 0 (rawBGCoefficient s Q 2) := by
  exact ActualBGContactClosure20261008.actual_normalized_period_BG_right_coefficients
    m s Q htotal hD hcone

open KLTPolynomialContinuation20261008 PhysicalEndpointPairAdapter20261008 DiskKernelRows

/-- Half invariants q=B: polynomial endpoint continuation, factor four. -/
theorem klt_half_endpoint {V : Type u} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (hm : 0 < m) (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (hard : ℕ → V) (P : V)
    (hHard : ∀ i, 1 ≤ i → i ≤ m+1 → B (hard i) (hard i) = 0)
    (hP : B P P = 0) (hconservation : (∑ i ∈ Finset.Icc 1 (m+1), hard i) + P = 0)
    (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) :
    4 * eval (fun ab : FreePair m => endpointParameter B hard P ab.val)
      (continuedPolynomial m β δ) =
    riemannZeta 2 * DiskActualPeriodSpecialization.actualPeriod ℂ (m+3)
      (DiskSource.mandelstam B hard P (m+3)) β δ := by
  exact KLTPhysicalEndpoint20261008.half_actual_KLT_equal_split_endpoint
    hm B hB hard P hHard hP hconservation β δ hβ hδ

/-- Full invariants S=2B: the same polynomial endpoint, no extra factor. -/
theorem klt_full_endpoint {V : Type u} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (hm : 0 < m) (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (hard : ℕ → V) (P : V)
    (hHard : ∀ i, 1 ≤ i → i ≤ m+1 → B (hard i) (hard i) = 0)
    (hP : B P P = 0) (hconservation : (∑ i ∈ Finset.Icc 1 (m+1), hard i) + P = 0)
    (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) :
    eval (fun ab : FreePair m => ((2:ℂ) • endpointParameter B hard P) ab.val)
      (continuedPolynomial m β δ) =
    riemannZeta 2 * DiskActualPeriodSpecialization.actualPeriod ℂ (m+3)
      (DiskSource.mandelstam B hard P (m+3)) β δ := by
  exact KLTPhysicalEndpoint20261008.full_actual_KLT_equal_split_endpoint
    hm B hB hard P hHard hP hconservation β δ hβ hδ

/-- Parameter dictionary a=2lambda, at the identical continued endpoint. -/
theorem klt_alpha_dictionary {V : Type u} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (hm : 0 < m) (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (hard : ℕ → V) (P : V)
    (hHard : ∀ i, 1 ≤ i → i ≤ m+1 → B (hard i) (hard i) = 0)
    (hP : B P P = 0) (hconservation : (∑ i ∈ Finset.Icc 1 (m+1), hard i) + P = 0)
    (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) (lambda : ℂ) :
    (2*lambda)^2 * eval (fun ab : FreePair m => endpointParameter B hard P ab.val)
      (continuedPolynomial m β δ) =
    lambda^2 * (riemannZeta 2 * DiskActualPeriodSpecialization.actualPeriod ℂ (m+3)
      (DiskSource.mandelstam B hard P (m+3)) β δ) := by
  exact KLTPhysicalEndpoint20261008.actual_KLT_equal_split_alpha_dictionary
    hm B hB hard P hHard hP hconservation β δ hβ hδ lambda

end YMEYM.V118TrustedContracts
