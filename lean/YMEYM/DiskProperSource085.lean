import YMEYM.DiskProperQuartic085

/-! Source-side completion on proper-channel regularity. All algebraic
three- and four-cut identities from 077 remain unchanged; only the literal
vertex matching is re-proved without a nonzero whole-word root. -/
set_option autoImplicit false
namespace YMEYM.DiskProperSource085

open DiskPeriodBG DiskDomainCubic DiskDomainQuartic
open DiskSineCubicVertex077 DiskSineCubicTransport077
open DiskSineCubicThree077 DiskSineQuarticGradient077
open DiskSineQuarticVertex077 DiskSineQuarticAssembly077
open DiskSineSourceAssembly077 DiskSineSourceGradient077
open DiskSineTripleForcing077 DiskSineQuarticForcing077
open DiskSineContactMass077 DiskSineCandidate074
open DiskProperCubic085 DiskProperQuartic085 DiskAmputatedSine085
open DiskWeightedInsertion DiskEndpointOperator DiskContactCuts
open DiskContactMulticuts DiskContactQuartic DiskInsertionQuadratic
open DiskCosineLocal DiskCosineOperators DiskCosineQuartic
open DiskCosineForcing
open DiskWordConvolution DiskShufflePrimitive DiskLeadingInsertion
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

theorem cubic_source_defect_split_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    weighted (sp s x) x (fun w => cubPart s (phi s) w B) A -
      endpoint x (fun Z => cubPart s (phi s) A Z) B =
      cubicWeightedPart s x B A + cubicTransport s x B A := by
  rw [cubic_source_defect_proper s x B A hr]
  unfold cubicWeightedPart cubicTransport cubicDefectKernel
  rw [← triSum_add]
  congr 1
  funext C D E
  ring

theorem actual_quartic_mass_assembly_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    (weighted (sp s x) x (fun w => quartPart (phi s) w B) A -
      endpoint x (fun Z => quartPart (phi s) A Z) B) +
      cubicTransport s x B A =
      quadSum (fun C D E H => quarticMassKernel s x C D E H A) B := by
  rw [quartic_source_defect_proper s x B A hr,
    cubic_transport_expanded, ← DiskCosineQuartic.quadSum_add]
  congr 1
  funext C D E H
  exact quartic_local_assembly s x C D E H A

theorem actual_source_three_four_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    (weighted (sp s x) x (fun w => cubPart s (phi s) w B) A +
      weighted (sp s x) x (fun w => quartPart (phi s) w B) A) -
    (endpoint x (fun Z => cubPart s (phi s) A Z) B +
      endpoint x (fun Z => quartPart (phi s) A Z) B) =
      triSum (fun C D E =>
        scaledCross s x C D E A - 2 * g2Kernel s x C D E A -
        g3Kernel s x C D E A + 3 * t1Kernel s x C D E A +
        3 * t2Kernel s x C D E A) B +
      quadSum (fun C D E H => quarticMassKernel s x C D E H A) B := by
  have hc := cubic_source_defect_split_proper s x B A hr
  have hq := actual_quartic_mass_assembly_proper s x B A hr
  have ha : (weighted (sp s x) x (fun w => cubPart s (phi s) w B) A +
      weighted (sp s x) x (fun w => quartPart (phi s) w B) A) -
    (endpoint x (fun Z => cubPart s (phi s) A Z) B +
      endpoint x (fun Z => quartPart (phi s) A Z) B) =
      cubicWeightedPart s x B A +
      quadSum (fun C D E H => quarticMassKernel s x C D E H A) B := by
    linear_combination hc + hq
  rw [ha, cubic_weighted_part_expanded]

theorem actual_source_gradient_bridge_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    (weighted (sp s x) x (fun w => cubPart s (phi s) w B) A +
      weighted (sp s x) x (fun w => quartPart (phi s) w B) A) -
    (endpoint x (fun Z => cubPart s (phi s) A Z) B +
      endpoint x (fun Z => quartPart (phi s) A Z) B) =
      gradient (sp s x) (crossSineContact s x B) A +
      gradient (sp s x) (fun v =>
        higherSineContact s x B v -
        bracketSum (domainCurrent s) (sineContact s x) B v -
        bracketSum (sineContact s x) (domainCurrent s) B v) A +
      triSum (fun C D E =>
        -2 * g2Kernel s x C D E A - g3Kernel s x C D E A +
        3 * t1Kernel s x C D E A + 3 * t2Kernel s x C D E A) B +
      quadSum (fun C D E H => quarticCorrectionKernel s x C D E H A) B := by
  rw [actual_source_three_four_proper s x B A hr,
    gradient_crossSineContact, gradient_actual_higher_remainder]
  have ht : triSum (fun C D E =>
        scaledCross s x C D E A - 2 * g2Kernel s x C D E A -
        g3Kernel s x C D E A + 3 * t1Kernel s x C D E A +
        3 * t2Kernel s x C D E A) B =
      triSum (fun C D E => scaledCross s x C D E A) B +
      triSum (fun C D E => -2 * g2Kernel s x C D E A -
        g3Kernel s x C D E A + 3 * t1Kernel s x C D E A +
        3 * t2Kernel s x C D E A) B := by
    rw [← triSum_add]
    apply triSum_congr
    intro C D E _
    ring
  have hq : quadSum (fun C D E H => quarticMassKernel s x C D E H A) B =
      quadSum (fun C D E H => quarticGradeKernel s x C D E H A) B +
      quadSum (fun C D E H => quarticCorrectionKernel s x C D E H A) B := by
    rw [← DiskCosineQuartic.quadSum_add]
    apply quadSum_congr
    intro C D E H _
    unfold quarticCorrectionKernel
    ring
  rw [ht, hq]
  ring

theorem actual_source_forcing_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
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
  rw [actual_source_gradient_bridge_proper s x B A hr,
    ← triple_forcing_allcuts s x B A,
    quartic_forcing_allcuts]
  ring

end YMEYM.DiskProperSource085
