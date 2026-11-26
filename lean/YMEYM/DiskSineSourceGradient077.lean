import YMEYM.DiskSineQuarticGradient077

/-! The actual weighted source is separated into the gradient of the sine
contact mass remainder and the explicit lower-degree forcing kernels. -/
set_option autoImplicit false
namespace YMEYM.DiskSineSourceGradient077

open DiskPeriodBG DiskDomainCubic DiskCosineLocal DiskCosineOperators
open DiskSineContactMass077 DiskSineQuartic077 DiskSineCubicThree077
open DiskSineQuarticAssembly077 DiskSineQuarticGradient077
open DiskSineSourceAssembly077 DiskSineCubicTransport077
open DiskSineCandidate074 DiskSineQuarticVertex077
open DiskWordConvolution DiskShufflePrimitive DiskWeightedInsertion
open DiskEndpointOperator DiskLeadingInsertion DiskContactCuts
open DiskContactMulticuts DiskContactQuartic DiskInsertionQuadratic
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

theorem gradient_anti_grade (wt : ℕ → K)
    (f g : List ℕ → K) (a b : K) (A : List ℕ)
    (hf : gradient wt f = fun v => a * f v)
    (hg : gradient wt g = fun v => b * g v) :
    gradient wt (anti f g) A = (a+b) * anti f g A := by
  unfold anti
  rw [gradient_add,
    gradient_convolution_grade wt f g a b A hf hg,
    gradient_convolution_grade wt g f b a A hg hf]
  ring

def crossKernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : K :=
  letter x D * (kdot s C E + (C.map (sp s x)).sum +
    (E.map (sp s x)).sum) *
      anti (domainCurrent s C) (domainCurrent s E) A -
  letter x E * (kdot s C D + (C.map (sp s x)).sum +
    (D.map (sp s x)).sum) *
      convolution (domainCurrent s C) (domainCurrent s D) A -
  letter x C * (kdot s E D + (E.map (sp s x)).sum +
    (D.map (sp s x)).sum) *
      convolution (domainCurrent s E) (domainCurrent s D) A

theorem gradient_crossKernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) :
    gradient (sp s x) (crossKernel s x C D E) A =
      scaledCross s x C D E A := by
  have hC := funext (gradient_domain s x C)
  have hD := funext (gradient_domain s x D)
  have hE := funext (gradient_domain s x E)
  have h1 := gradient_anti_grade (sp s x)
    (domainCurrent s C) (domainCurrent s E)
    (C.map (sp s x)).sum (E.map (sp s x)).sum A hC hE
  have h2 := gradient_convolution_grade (sp s x)
    (domainCurrent s C) (domainCurrent s D)
    (C.map (sp s x)).sum (D.map (sp s x)).sum A hC hD
  have h3 := gradient_convolution_grade (sp s x)
    (domainCurrent s E) (domainCurrent s D)
    (E.map (sp s x)).sum (D.map (sp s x)).sum A hE hD
  unfold gradient at h1 h2 h3 ⊢
  unfold crossKernel scaledCross
  simp only [kdot_comm s E D]
  linear_combination
    (letter x D * (kdot s C E + (C.map (sp s x)).sum +
      (E.map (sp s x)).sum)) * h1 -
    (letter x E * (kdot s C D + (C.map (sp s x)).sum +
      (D.map (sp s x)).sum)) * h2 -
    (letter x C * (kdot s D E + (E.map (sp s x)).sum +
      (D.map (sp s x)).sum)) * h3

theorem gradient_crossSineContact (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    gradient (sp s x) (crossSineContact s x B) A =
      triSum (fun C D E => scaledCross s x C D E A) B := by
  change gradient (sp s x)
    (fun v => triSum (fun C D E => crossKernel s x C D E v) B) A = _
  rw [gradient_triSum]
  apply triSum_congr
  intro C D E _
  exact gradient_crossKernel s x C D E A

def quarticCorrectionKernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E H A : List ℕ) : K :=
  quarticMassKernel s x C D E H A - quarticGradeKernel s x C D E H A

theorem actual_quartic_gradient_bridge (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    (weighted (sp s x) x (fun w => quartPart (phi s) w B) A -
      endpoint x (fun Z => quartPart (phi s) A Z) B) +
      cubicTransport s x B A =
      gradient (sp s x) (fun v =>
        higherSineContact s x B v -
        bracketSum (domainCurrent s) (sineContact s x) B v -
        bracketSum (sineContact s x) (domainCurrent s) B v) A +
      quadSum (fun C D E H => quarticCorrectionKernel s x C D E H A) B := by
  rw [actual_quartic_mass_assembly s x B A hr,
    gradient_actual_higher_remainder]
  unfold quarticCorrectionKernel
  rw [← DiskCosineQuartic.quadSum_add]
  apply quadSum_congr
  intro C D E H _
  ring

theorem actual_source_gradient_bridge (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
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
  rw [actual_source_three_four s x B A hr,
    gradient_crossSineContact,
    gradient_actual_higher_remainder]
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

end YMEYM.DiskSineSourceGradient077
