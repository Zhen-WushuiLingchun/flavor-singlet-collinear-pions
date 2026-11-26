import YMEYM.DiskSineQuadraticCalculus077

/-! The actual quadratic numerator with the sine current replaced by the
candidate, and its exact all-cut operator form. The replacement is used only
for proper second-word blocks in the later induction. -/
set_option autoImplicit false
namespace YMEYM.DiskSineQuadraticMass077

open DiskPeriodBG DiskDomainCubic DiskDomainQuadratic DiskDomainSine
open DiskCosineLocal DiskCosineOperators DiskCosineForcing
open DiskCosineEndpointCuts DiskCosineQuartic
open DiskSineCandidate074 DiskSineActualEquation074
open DiskSineTripleForcing077 DiskSineQuadraticCalculus077
open DiskWordConvolution DiskShufflePrimitive DiskWeightedInsertion
open DiskEndpointOperator DiskInsertionQuadratic DiskInsertionMoments
open DiskContactCuts DiskContactMulticuts DiskCorrectionContactCalculus
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

def sineQuadraticCandidate (s : ℕ → ℕ → K) (x : ℕ)
    (C D A : List ℕ) : K :=
  commutator (domainCurrent s C) (sineClosed s x D) A +
  commutator (sineClosed s x C) (domainCurrent s D) A +
  commutator (edge (domainCurrent s) x C) (correctionCurrent s D) A +
  commutator (correctionCurrent s C) (edge (domainCurrent s) x D) A +
  convolution (gradient (sp s x) (domainCurrent s C))
    (cosineClosed s x D) A -
  convolution (gradient (sp s x) (domainCurrent s D))
    (cosineClosed s x C) A -
  3 * (convolution (gradient2 (sp s x) (domainCurrent s C))
      (edge (domainCurrent s) x D) A -
    convolution (gradient2 (sp s x) (domainCurrent s D))
      (edge (domainCurrent s) x C) A) +
  gradient (sp s x) (correctionCurrent s C) A * domainCurrent s D [x] -
  gradient (sp s x) (correctionCurrent s D) A * domainCurrent s C [x] -
  gradient3 (sp s x) (domainCurrent s C) A * domainCurrent s D [x] +
  gradient3 (sp s x) (domainCurrent s D) A * domainCurrent s C [x]

theorem actual_quadratic_candidate_if (s : ℕ → ℕ → K) (x : ℕ)
    (C D A : List ℕ)
    (hC : sineCurrent s (sp s x) x C = sineClosed s x C)
    (hD : sineCurrent s (sp s x) x D = sineClosed s x D) :
    sineQuadraticClosed s x C D A = sineQuadraticCandidate s x C D A := by
  unfold sineQuadraticClosed sineQuadraticCandidate
  rw [hC, hD]

theorem domain_singleton (s : ℕ → ℕ → K) (x : ℕ)
    (C : List ℕ) : domainCurrent s C [x] = letter x C :=
  DiskCosineQuartic.actual_singleton s x C

theorem endpoint_skew_scalar (x : ℕ) (f : List ℕ → K)
    (B : List ℕ) :
    cutSum (fun C D => f C * letter x D - f D * letter x C) B =
      endpoint x f B := by
  unfold endpoint convolution
  rw [← cutSum_sub]
  apply cutSum_congr
  intro C D _
  ring

theorem candidate_quadratic_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    cutSum (fun C D => sineQuadraticCandidate s x C D A) B =
      bracketSum (domainCurrent s) (sineClosed s x) B A +
      bracketSum (sineClosed s x) (domainCurrent s) B A +
      bracketSum (edge (domainCurrent s) x) (correctionCurrent s) B A +
      bracketSum (correctionCurrent s) (edge (domainCurrent s) x) B A +
      skewConvolution (gradientCurrent s x) (cosineClosed s x) B A -
      3 * skewConvolution (secondGradientCurrent s x)
        (edge (domainCurrent s) x) B A +
      endpoint x (fun C => gradient (sp s x)
        (correctionCurrent s C) A) B -
      endpoint x (fun C => gradient3 (sp s x)
        (domainCurrent s C) A) B := by
  unfold sineQuadraticCandidate
  simp only [cutSum_add, cutSum_sub,
    bracketSum_cut, skewConvolution]
  simp only [← endpoint_skew_scalar, domain_singleton]
  dsimp only [gradientCurrent, secondGradientCurrent]
  simp only [← cutSum_add, ← cutSum_sub, ← cutSum_smul]
  apply cutSum_congr
  intro C D _
  ring

theorem endpoint_quadratic_part (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    endpoint x (fun C => (quadPart (phi s) A C).2) B =
      bracketSum (edge (domainCurrent s) x)
        (correctionCurrent s) B A +
      bracketSum (domainCurrent s)
        (edge (correctionCurrent s) x) B A +
      bracketSum (edge (correctionCurrent s) x)
        (domainCurrent s) B A +
      bracketSum (correctionCurrent s)
        (edge (domainCurrent s) x) B A := by
  have hq : (fun C => (quadPart (phi s) A C).2) =
      fun C => bracketSum (domainCurrent s) (correctionCurrent s) C A +
        bracketSum (correctionCurrent s) (domainCurrent s) C A :=
    funext (fun C => quadratic_part_brackets s C A)
  rw [hq, endpoint_add, endpoint_bracketSum, endpoint_bracketSum]
  unfold edge
  ring

theorem endpoint_gradient2_leading (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    endpoint x (fun C => gradient2 (sp s x)
      (fun v => (numer s v C).1) A) B =
      bracketSum (edge (secondGradientCurrent s x) x)
        (domainCurrent s) B A +
      bracketSum (secondGradientCurrent s x)
        (edge (domainCurrent s) x) B A +
      2 * (bracketSum (edge (gradientCurrent s x) x)
        (gradientCurrent s x) B A +
        bracketSum (gradientCurrent s x)
        (edge (gradientCurrent s x) x) B A) +
      bracketSum (edge (domainCurrent s) x)
        (secondGradientCurrent s x) B A +
      bracketSum (domainCurrent s)
        (edge (secondGradientCurrent s x) x) B A := by
  have hn : (fun C => gradient2 (sp s x)
      (fun v => (numer s v C).1) A) =
      fun C => gradient2 (sp s x)
        (bracketSum (domainCurrent s) (domainCurrent s) C) A := by
    funext C
    congr 1
    funext v
    exact DiskCosineLinear.leading_numerator_bracket s C v
  rw [hn, endpoint_gradient2_bracket]
  unfold edge gradientCurrent secondGradientCurrent
  ring

theorem endpoint_numer2_sources (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    endpoint x (fun C => (numer s A C).2) B =
      endpoint x (fun C => (quadPart (phi s) A C).2) B +
      endpoint x (fun C => cubPart s (phi s) A C) B +
      endpoint x (fun C => quartPart (phi s) A C) B := by
  change endpoint x (fun C => (quadPart (phi s) A C).2 +
      cubPart s (phi s) A C + quartPart (phi s) A C) B = _
  rw [endpoint_add, endpoint_add]

end YMEYM.DiskSineQuadraticMass077
