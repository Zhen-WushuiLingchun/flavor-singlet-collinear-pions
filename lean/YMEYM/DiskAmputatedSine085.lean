import YMEYM.DiskSineInduction077

/-! The actual order-two BG sine numerator is defined before dividing by the
root mass. Its proper-block recursion survives on a zero root, provided only
the strictly shorter second-word channels are regular. -/
set_option autoImplicit false
namespace YMEYM.DiskAmputatedSine085

open DiskPeriodBG DiskDomainCubic DiskDomainQuartic DiskDomainQuadratic
open DiskDomainSine DiskSineActualEquation074 DiskSineCandidate074
open DiskSineSource074 DiskSineQuadraticMass077 DiskSineInduction077
open DiskWeightedInsertion DiskInsertionMoments DiskLeadingInsertion

variable {K : Type*} [Field K]

/-- Regularity of every strictly shorter second-word sublist. Unlike
`Regular s B`, this makes no assertion about the mass of the whole word. -/
def ProperRegular (s : ℕ → ℕ → K) (B : List ℕ) : Prop :=
  ∀ U : List ℕ, U.Sublist B → U.length < B.length → Regular s U

theorem proper_regular_of_regular (s : ℕ → ℕ → K) (B : List ℕ)
    (hr : Regular s B) : ProperRegular s B := by
  intro U hU _
  exact regular_sublist s hr hU

theorem proper_regular_decomp2_left (s : ℕ → ℕ → K) (B : List ℕ)
    (hr : ProperRegular s B) (p : List ℕ × List ℕ)
    (hp : p ∈ decomp2 B) : Regular s p.1 := by
  have he := (decomp2_spec B p hp).2.2
  have hs : p.1.Sublist B := by
    rw [← he]
    exact List.sublist_append_left _ _
  exact hr p.1 hs (decomp2_len hp).1

theorem proper_regular_decomp2_right (s : ℕ → ℕ → K) (B : List ℕ)
    (hr : ProperRegular s B) (p : List ℕ × List ℕ)
    (hp : p ∈ decomp2 B) : Regular s p.2 := by
  have he := (decomp2_spec B p hp).2.2
  have hs : p.2.Sublist B := by
    rw [← he]
    exact List.sublist_append_right _ _
  exact hr p.2 hs (decomp2_len hp).2

theorem actual_quadratic_candidate_on_proper_cuts
    (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : ProperRegular s B) :
    ((decomp2 B).map fun p => sineQuadratic s (sp s x) x p.1 p.2 A).sum =
      ((decomp2 B).map fun p => sineQuadraticCandidate s x p.1 p.2 A).sum := by
  congr 1
  apply List.map_congr_left
  intro p hp
  have hC := proper_regular_decomp2_left s B hr p hp
  have hD := proper_regular_decomp2_right s B hr p hp
  rw [sine_quadratic_closed s x p.1 p.2 A hC hD]
  exact actual_quadratic_candidate_if s x p.1 p.2 A
    (funext (fun v => sine_closed s x p.1 v hC))
    (funext (fun v => sine_closed s x p.2 v hD))

/-- Literal numerator row, before the whole-word BG propagator is divided
out. It remains an actual BG object when the whole-word mass is zero. -/
def amputatedSine (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) : K :=
  weighted (sp s x) x (fun w => (numer s w B).2) A -
    moment3 (sp s x) x (fun w => (numer s w B).1) A

/-- Exact all-length recursion of the actual amputated order-two sine row.
Only proper second-word channels are required. In particular the theorem
applies when `sA s B = 0`, where `sine_closed` itself cannot be specialized. -/
theorem amputated_sine_source (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    amputatedSine s x B A =
      ((decomp2 B).map fun p => sineQuadraticCandidate s x p.1 p.2 A).sum +
      ((decomp3 B).map fun p => cubicSource s x p.1 p.2.1 p.2.2 A).sum +
      ((decomp4 B).map fun p =>
        quarticSource s x p.1 p.2.1 p.2.2.1 p.2.2.2 A).sum := by
  unfold amputatedSine
  rw [sine_numerator_recursion, actual_quadratic_candidate_on_proper_cuts s x B A hr,
    weighted_cubic_source, weighted_quartic_source]

/-- On a forced-zero whole-word root the actual amputated row is precisely
the surviving proper-current quadratic, cubic and quartic source. No
zero-Ward conclusion is inserted as a hypothesis. -/
theorem amputated_sine_on_zero_root (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) (_hroot : sA s B = 0) :
    amputatedSine s x B A =
      ((decomp2 B).map fun p => sineQuadraticCandidate s x p.1 p.2 A).sum +
      ((decomp3 B).map fun p => cubicSource s x p.1 p.2.1 p.2.2 A).sum +
      ((decomp4 B).map fun p =>
        quarticSource s x p.1 p.2.1 p.2.2.1 p.2.2.2 A).sum := by
  exact amputated_sine_source s x B A hr

theorem zero_root_not_regular (s : ℕ → ℕ → K) (B : List ℕ)
    (hB : 2 ≤ B.length) (hroot : sA s B = 0) : ¬ Regular s B := by
  intro hr
  exact (hr B (List.Sublist.refl B) hB) hroot

end YMEYM.DiskAmputatedSine085
