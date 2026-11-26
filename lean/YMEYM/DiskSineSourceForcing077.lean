import YMEYM.DiskSineQuarticForcing077

/-! The all-length 072 source identity, now for the literal order-two disk BG
vertices. Every source is the actual `cubPart` or `quartPart`; the right side
uses the accepted cosine contact and the proposed sine contact. -/
set_option autoImplicit false
namespace YMEYM.DiskSineSourceForcing077

open DiskPeriodBG DiskDomainCubic DiskCosineLocal DiskCosineOperators
open DiskCosineForcing DiskCosineEndpointCuts
open DiskSineCandidate074 DiskSineContactMass077
open DiskSineSourceGradient077 DiskSineTripleForcing077
open DiskSineQuarticForcing077
open DiskWeightedInsertion DiskEndpointOperator DiskLeadingInsertion
open DiskInsertionQuadratic DiskContactCuts

variable {K : Type*} [Field K]

theorem actual_source_forcing (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    (weighted (sp s x) x (fun w => cubPart s (phi s) w B) A +
      weighted (sp s x) x (fun w => quartPart (phi s) w B) A) -
    (endpoint x (fun Z => cubPart s (phi s) A Z) B +
      endpoint x (fun Z => quartPart (phi s) A Z) B) =
      gradient (sp s x) (fun v =>
        higherSineContact s x B v -
        bracketSum (domainCurrent s) (sineContact s x) B v -
        bracketSum (sineContact s x) (domainCurrent s) B v) A +
      gradient (sp s x) (crossSineContact s x B) A +
      tripleForcing s x B A +
      bracketSum (gradientCurrent s x) (sineContact s x) B A +
      bracketSum (sineContact s x) (gradientCurrent s x) B A -
      skewConvolution (gradientCurrent s x) (cosineContact s x) B A := by
  rw [actual_source_gradient_bridge s x B A hr,
    ← triple_forcing_allcuts s x B A,
    quartic_forcing_allcuts]
  ring

end YMEYM.DiskSineSourceForcing077
