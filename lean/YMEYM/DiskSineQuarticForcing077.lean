import YMEYM.DiskSineTripleForcing077

/-! Exact four-cut forcing: the residual quartic polynomial from the actual
vertex is the gradient bracket with the sine contact, minus the skew product
with the accepted cosine contact. -/
set_option autoImplicit false
namespace YMEYM.DiskSineQuarticForcing077

open DiskPeriodBG DiskDomainCubic DiskCosineLocal DiskCosineOperators
open DiskCosineForcing DiskCosineEndpointCuts DiskCosineCutAlgebra
open DiskCosineQuartic DiskSineQuartic077 DiskSineQuarticLocal077
open DiskSineQuarticAssembly077 DiskSineQuarticGradient077
open DiskSineSourceGradient077 DiskSineTripleForcing077
open DiskSineCandidate074 DiskSineContactMass077
open DiskWordConvolution DiskShufflePrimitive DiskWeightedInsertion
open DiskEndpointOperator DiskInsertionQuadratic DiskInsertionMoments
open DiskContactCuts DiskContactMulticuts DiskContactQuartic
open DiskCorrectionContactCalculus
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

def sineLocal (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : K :=
  letter x D * anti (domainCurrent s C) (domainCurrent s E) A -
  letter x E * convolution (domainCurrent s C) (domainCurrent s D) A -
  letter x C * convolution (domainCurrent s E) (domainCurrent s D) A

def cosineLocal (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : K :=
  2 * letter x D * anti (domainCurrent s C) (domainCurrent s E) A -
  letter x E * anti (domainCurrent s C) (domainCurrent s D) A -
  letter x C * anti (domainCurrent s D) (domainCurrent s E) A

theorem sine_contact_local (s : ℕ → ℕ → K) (x : ℕ) :
    sineContact s x = fun B A => triSum (fun C D E => sineLocal s x C D E A) B := rfl

theorem cosine_contact_local (s : ℕ → ℕ → K) (x : ℕ) :
    cosineContact s x = fun B A => triSum (fun C D E => cosineLocal s x C D E A) B := rfl

def bracketVKernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E H A : List ℕ) : K :=
  letter x E * commutator (gradientCurrent s x C)
    (anti (domainCurrent s D) (domainCurrent s H)) A -
  letter x H * commutator (gradientCurrent s x C)
    (convolution (domainCurrent s D) (domainCurrent s E)) A -
  letter x D * commutator (gradientCurrent s x C)
    (convolution (domainCurrent s H) (domainCurrent s E)) A +
  letter x D * commutator
    (anti (domainCurrent s C) (domainCurrent s E))
    (gradientCurrent s x H) A -
  letter x E * commutator
    (convolution (domainCurrent s C) (domainCurrent s D))
    (gradientCurrent s x H) A -
  letter x C * commutator
    (convolution (domainCurrent s E) (domainCurrent s D))
    (gradientCurrent s x H) A

theorem bracketV_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    bracketSum (gradientCurrent s x) (sineContact s x) B A +
      bracketSum (sineContact s x) (gradientCurrent s x) B A =
      quadSum (fun C D E H => bracketVKernel s x C D E H A) B := by
  rw [sine_contact_local]
  simp only [bracketSum_cut, commutator_triSum_right,
    commutator_triSum_left]
  rw [cutSum_tri_first]
  change quadSum (fun C D E H =>
      commutator (gradientCurrent s x C) (sineLocal s x D E H) A) B +
    quadSum (fun C D E H =>
      commutator (sineLocal s x C D E) (gradientCurrent s x H) A) B = _
  rw [← DiskCosineQuartic.quadSum_add]
  apply quadSum_congr
  intro C D E H _
  unfold bracketVKernel sineLocal
  simp only [commutator_sub_right, commutator_sub_left,
    commutator_smul_right, commutator_smul_left]
  ring

theorem convolution_triSum_right (f : List ℕ → K)
    (F : List ℕ → List ℕ → List ℕ → List ℕ → K)
    (B A : List ℕ) :
    convolution f (fun v => triSum (fun C D E => F C D E v) B) A =
      triSum (fun C D E => convolution f (F C D E) A) B := by
  simp only [triSum, convolution_cutSum_right]

theorem convolution_triSum_left
    (F : List ℕ → List ℕ → List ℕ → List ℕ → K)
    (f : List ℕ → K) (B A : List ℕ) :
    convolution (fun v => triSum (fun C D E => F C D E v) B) f A =
      triSum (fun C D E => convolution (F C D E) f A) B := by
  simp only [triSum, convolution_cutSum_left]

def skewCKernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E H A : List ℕ) : K :=
  2 * letter x E * convolution (gradientCurrent s x C)
    (anti (domainCurrent s D) (domainCurrent s H)) A -
  letter x H * convolution (gradientCurrent s x C)
    (anti (domainCurrent s D) (domainCurrent s E)) A -
  letter x D * convolution (gradientCurrent s x C)
    (anti (domainCurrent s E) (domainCurrent s H)) A -
  2 * letter x D * convolution (gradientCurrent s x H)
    (anti (domainCurrent s C) (domainCurrent s E)) A +
  letter x E * convolution (gradientCurrent s x H)
    (anti (domainCurrent s C) (domainCurrent s D)) A +
  letter x C * convolution (gradientCurrent s x H)
    (anti (domainCurrent s D) (domainCurrent s E)) A

theorem skewC_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    skewConvolution (gradientCurrent s x) (cosineContact s x) B A =
      quadSum (fun C D E H => skewCKernel s x C D E H A) B := by
  unfold skewConvolution
  rw [cosine_contact_local]
  simp only [cutSum_sub, convolution_triSum_right]
  rw [cutSum_tri_first]
  change quadSum (fun C D E H =>
      convolution (gradientCurrent s x C) (cosineLocal s x D E H) A) B -
    quadSum (fun C D E H =>
      convolution (gradientCurrent s x H) (cosineLocal s x C D E) A) B = _
  rw [← DiskCosineQuartic.quadSum_sub]
  apply quadSum_congr
  intro C D E H _
  unfold skewCKernel cosineLocal
  simp only [convolution_sub_right, convolution_smul_right]
  ring

theorem quartic_correction_local (s : ℕ → ℕ → K) (x : ℕ)
    (C D E H A : List ℕ) :
    quarticCorrectionKernel s x C D E H A =
      bracketVKernel s x C D E H A - skewCKernel s x C D E H A := by
  unfold quarticCorrectionKernel quarticMassKernel quarticGradeKernel
  unfold bracketVKernel skewCKernel kernel0 kernel1 kernel2 kernel3
  simp only [gradientCurrent_fun, commutator_smul_left,
    commutator_smul_right, convolution_smul_left]
  unfold anti DiskWordConvolution.commutator
  simp only [convolution_add_left, convolution_add_right,
    convolution_sub_left, convolution_sub_right, convolution_assoc]
  ring

theorem quartic_forcing_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    quadSum (fun C D E H => quarticCorrectionKernel s x C D E H A) B =
      bracketSum (gradientCurrent s x) (sineContact s x) B A +
      bracketSum (sineContact s x) (gradientCurrent s x) B A -
      skewConvolution (gradientCurrent s x) (cosineContact s x) B A := by
  rw [bracketV_allcuts, skewC_allcuts,
    ← DiskCosineQuartic.quadSum_sub]
  apply quadSum_congr
  intro C D E H _
  exact quartic_correction_local s x C D E H A

end YMEYM.DiskSineQuarticForcing077
