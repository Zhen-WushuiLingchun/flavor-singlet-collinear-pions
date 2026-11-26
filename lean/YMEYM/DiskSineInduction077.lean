import YMEYM.DiskSineForcedEquation077

/-! Arbitrary-length order-two Berends–Giele sine insertion identity for the
literal disk recursion. The only hypothesis is regularity of the second-word
subword channels used by the recursion; no monodromy identity is assumed. -/
set_option autoImplicit false
namespace YMEYM.DiskSineInduction077

open DiskPeriodBG DiskDomainCubic DiskDomainSine
open DiskDomainQuadratic
open DiskSineCandidate074 DiskSineActualEquation074
open DiskSineQuadraticMass077 DiskSineForcedEquation077
open DiskLeadingInsertion
open DiskWeightedInsertion DiskInsertionMoments DiskEndpointOperator
open DiskCosineEndpointCuts

variable {K : Type*} [Field K]

theorem sine_closed_aux (s : ℕ → ℕ → K) (x : ℕ) :
    ∀ n : ℕ, ∀ B : List ℕ, B.length = n → Regular s B →
      ∀ A : List ℕ,
        sineCurrent s (sp s x) x B A = sineClosed s x B A := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hn hr A
    by_cases hB : 2 ≤ B.length
    · have hs : ∀ U : List ℕ, U.Sublist B → U.length < B.length →
          sineCurrent s (sp s x) x U = sineClosed s x U := by
        intro U hu hl
        funext v
        exact ih U.length (by omega) U rfl
          (regular_sublist s hr hu) v
      have hq : ((decomp2 B).map fun p =>
          sineQuadraticClosed s x p.1 p.2 A).sum =
          ((decomp2 B).map fun p =>
            sineQuadraticCandidate s x p.1 p.2 A).sum := by
        congr 1
        apply List.map_congr_left
        intro p hp
        have he := (decomp2_spec _ _ hp).2.2
        have hC : p.1.Sublist B := by
          rw [← he]
          exact List.sublist_append_left _ _
        have hD : p.2.Sublist B := by
          rw [← he]
          exact List.sublist_append_right _ _
        exact actual_quadratic_candidate_if s x p.1 p.2 A
          (hs p.1 hC (decomp2_len hp).1)
          (hs p.2 hD (decomp2_len hp).2)
      have hm : sA s B * sineCurrent s (sp s x) x B A =
          sA s B * sineClosed s x B A := by
        rw [actual_sine_mass_closed s x B A hr,
          sine_closed_forced s x B A hr, hq]
      exact mul_left_cancel₀ (hr B (List.Sublist.refl B) hB) hm
    · rw [actual_sine_short s (sp s x) x B A (by omega),
        sine_closed_short s x B A (by omega)]

/-- For every word length, the actual order-two insertion current equals the
contact expression built from the actual BG leading and correction currents.
The statement is on `Regular s B`; it does not assert a root-zero
specialization or a polynomial Ward relation. -/
theorem sine_closed (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    sineCurrent s (sp s x) x B A = sineClosed s x B A :=
  sine_closed_aux s x B.length B rfl hr A

theorem endpoint_gradient2_commute (wt : ℕ → K) (x : ℕ)
    (f : List ℕ → List ℕ → K) (B A : List ℕ) :
    endpoint x (fun C => gradient2 wt (f C) A) B =
      gradient2 wt (edge f x B) A := by
  change endpoint x (fun C => (A.map wt).sum^2 * f C A) B =
    (A.map wt).sum^2 * endpoint x (fun C => f C A) B
  exact endpoint_mul x _ _ B

/-- Direct third-moment insertion formula for the actual order-two BG
current on regular second-word channels. -/
theorem sine_insertion_identity (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    weighted (sp s x) x (correctionCurrent s B) A =
      moment3 (sp s x) x (domainCurrent s B) A +
      endpoint x (fun C => correctionCurrent s C A) B -
      (A.map (sp s x)).sum^2 * edge (domainCurrent s) x B A +
      (A.map (sp s x)).sum * sineContact s x B A := by
  have hs := sine_closed s x B A hr
  unfold sineCurrent sineClosed sineLinear at hs
  rw [endpoint_gradient2_commute] at hs
  unfold gradient2 gradient at hs
  linear_combination hs

end YMEYM.DiskSineInduction077
