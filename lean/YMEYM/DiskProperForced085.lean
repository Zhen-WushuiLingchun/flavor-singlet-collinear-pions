import YMEYM.DiskProperSource085

/-! The candidate mass equation and literal BG source recursion agree before
root division. Consequently the actual amputated sine row vanishes on a
zero-mass root whenever every proper channel is regular. -/
set_option autoImplicit false
namespace YMEYM.DiskProperForced085

open DiskPeriodBG DiskDomainCubic DiskDomainQuadratic DiskDomainSine
open DiskCosineLocal DiskCosineOperators DiskCosineForcing
open DiskCosineEndpointCuts DiskCosineQuartic DiskCosineClosedEquation
open DiskSineCandidate074 DiskSineActualEquation074
open DiskSineContactMass077 DiskSineClosedMass077
open DiskSineSourceForcing077 DiskSineTripleForcing077
open DiskSineQuarticForcing077 DiskSineQuadraticCalculus077
open DiskSineQuadraticMass077 DiskSineForcedEquation077
open DiskProperEndpoint085 DiskProperSource085 DiskAmputatedSine085
open DiskWordConvolution DiskShufflePrimitive DiskWeightedInsertion
open DiskEndpointOperator DiskInsertionQuadratic DiskInsertionMoments
open DiskContactCuts DiskContactMulticuts DiskCorrectionContactCalculus
open DiskCorrectionInsertionRecursion DiskLeadingInsertion
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

theorem sine_closed_forced_allcuts_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B * sineClosed s x B A =
      cutSum (fun C D => sineQuadraticCandidate s x C D A) B +
      weighted (sp s x) x (fun w => cubPart s (phi s) w B) A +
      weighted (sp s x) x (fun w => quartPart (phi s) w B) A := by
  rw [sine_closed_mass_proper s x B A hr,
    endpoint_numer2_sources s x B A,
    endpoint_quadratic_part s x B A,
    endpoint_gradient2_leading s x B A,
    candidate_quadratic_allcuts s x B A,
    gradient_higher_split s x B A,
    bracket_sine_split s x B A,
    skew_cosine_split s x B A]
  have hs := actual_source_forcing_proper s x B A hr
  unfold tripleForcing at hs
  linear_combination -hs

theorem sine_closed_forced_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B * sineClosed s x B A =
      ((decomp2 B).map fun p =>
        sineQuadraticCandidate s x p.1 p.2 A).sum +
      ((decomp3 B).map fun p =>
        DiskSineSource074.cubicSource s x p.1 p.2.1 p.2.2 A).sum +
      ((decomp4 B).map fun p =>
        DiskSineSource074.quarticSource s x p.1 p.2.1 p.2.2.1 p.2.2.2 A).sum := by
  rw [sine_closed_forced_allcuts_proper s x B A hr,
    candidate_quadratic_decomp,
    DiskSineSource074.weighted_cubic_source,
    DiskSineSource074.weighted_quartic_source]

/-- No whole-root inverse occurs here. The left side is the literal order-two
BG numerator insertion row, the right side is the candidate multiplied by
the root mass. -/
theorem actual_amputated_sine_eq_root_mass_candidate (s : ℕ → ℕ → K)
    (x : ℕ) (B A : List ℕ) (hr : ProperRegular s B) :
    amputatedSine s x B A = sA s B * sineClosed s x B A := by
  rw [amputated_sine_source s x B A hr,
    sine_closed_forced_proper s x B A hr]

/-- Actual zero-root Ward identity for the amputated BG sine numerator.
This does not evaluate the totalized BG current at a zero denominator. -/
theorem actual_amputated_sine_zero (s : ℕ → ℕ → K)
    (x : ℕ) (B A : List ℕ) (hr : ProperRegular s B)
    (hroot : sA s B = 0) :
    amputatedSine s x B A = 0 := by
  rw [actual_amputated_sine_eq_root_mass_candidate s x B A hr,
    hroot, zero_mul]

end YMEYM.DiskProperForced085
