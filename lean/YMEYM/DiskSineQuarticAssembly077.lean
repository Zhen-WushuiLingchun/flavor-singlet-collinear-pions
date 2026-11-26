import YMEYM.DiskSineCubicTransport077

/-! The actual weighted quartic source and the momentum transport of the
actual cubic source assemble to the four-slot mass kernel. -/
set_option autoImplicit false
namespace YMEYM.DiskSineQuarticAssembly077

open DiskPeriodBG DiskDomainCubic DiskDomainQuartic DiskCosineLocal
open DiskSineQuarticLocal077 DiskSineQuarticVertex077
open DiskSineCubicVertex077 DiskSineCubicTransport077
open DiskCosineQuartic DiskSineQuartic077 DiskWeightedInsertion
open DiskEndpointOperator DiskCosineEndpointCuts DiskContactMulticuts
open DiskContactCuts
open DiskShufflePrimitive DiskWordConvolution DiskLeadingInsertion
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

def quarticWeightedKernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E H A : List ℕ) : K :=
  letter x C * weightedSlot0 (D.map (sp s x)).sum
    (E.map (sp s x)).sum (H.map (sp s x)).sum
    (domainCurrent s D) (domainCurrent s E) (domainCurrent s H) A +
  letter x D * weightedSlot1 (C.map (sp s x)).sum
    (E.map (sp s x)).sum (H.map (sp s x)).sum
    (domainCurrent s C) (domainCurrent s E) (domainCurrent s H) A +
  letter x E * weightedSlot2 (C.map (sp s x)).sum
    (D.map (sp s x)).sum (H.map (sp s x)).sum
    (domainCurrent s C) (domainCurrent s D) (domainCurrent s H) A +
  letter x H * weightedSlot3 (C.map (sp s x)).sum
    (D.map (sp s x)).sum (E.map (sp s x)).sum
    (domainCurrent s C) (domainCurrent s D) (domainCurrent s E) A

def quarticMassKernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E H A : List ℕ) : K :=
  letter x C *
    (((D.map (sp s x)).sum + (E.map (sp s x)).sum +
        (H.map (sp s x)).sum) *
        kernel0 (domainCurrent s D) (domainCurrent s E)
          (domainCurrent s H) A -
      (H.map (sp s x)).sum *
        commutator (convolution (domainCurrent s E) (domainCurrent s D))
          (domainCurrent s H) A -
      (H.map (sp s x)).sum *
        convolution (domainCurrent s H)
          (anti (domainCurrent s D) (domainCurrent s E)) A) +
  letter x D *
    (((C.map (sp s x)).sum + (E.map (sp s x)).sum +
        (H.map (sp s x)).sum) *
        kernel1 (domainCurrent s C) (domainCurrent s E)
          (domainCurrent s H) A -
      (C.map (sp s x)).sum *
        commutator (domainCurrent s C)
          (convolution (domainCurrent s H) (domainCurrent s E)) A +
      (H.map (sp s x)).sum *
        commutator (anti (domainCurrent s C) (domainCurrent s E))
          (domainCurrent s H) A +
      (C.map (sp s x)).sum *
        convolution (domainCurrent s C)
          (anti (domainCurrent s E) (domainCurrent s H)) A +
      2 * (H.map (sp s x)).sum *
        convolution (domainCurrent s H)
          (anti (domainCurrent s C) (domainCurrent s E)) A) +
  letter x E *
    (((C.map (sp s x)).sum + (D.map (sp s x)).sum +
        (H.map (sp s x)).sum) *
        kernel2 (domainCurrent s C) (domainCurrent s D)
          (domainCurrent s H) A +
      (C.map (sp s x)).sum *
        commutator (domainCurrent s C)
          (anti (domainCurrent s D) (domainCurrent s H)) A -
      (H.map (sp s x)).sum *
        commutator (convolution (domainCurrent s C) (domainCurrent s D))
          (domainCurrent s H) A -
      2 * (C.map (sp s x)).sum *
        convolution (domainCurrent s C)
          (anti (domainCurrent s D) (domainCurrent s H)) A -
      (H.map (sp s x)).sum *
        convolution (domainCurrent s H)
          (anti (domainCurrent s C) (domainCurrent s D)) A) +
  letter x H *
    (((C.map (sp s x)).sum + (D.map (sp s x)).sum +
        (E.map (sp s x)).sum) *
        kernel3 (domainCurrent s C) (domainCurrent s D)
          (domainCurrent s E) A -
      (C.map (sp s x)).sum *
        commutator (domainCurrent s C)
          (convolution (domainCurrent s D) (domainCurrent s E)) A +
      (C.map (sp s x)).sum *
        convolution (domainCurrent s C)
          (anti (domainCurrent s D) (domainCurrent s E)) A)

theorem quartic_local_assembly (s : ℕ → ℕ → K) (x : ℕ)
    (C D E H A : List ℕ) :
    quarticWeightedKernel s x C D E H A +
      cubicTransportKernel s x C D E H A =
      quarticMassKernel s x C D E H A := by
  have h0 := slot0_identity (D.map (sp s x)).sum
    (E.map (sp s x)).sum (H.map (sp s x)).sum
    (domainCurrent s D) (domainCurrent s E) (domainCurrent s H) A
  have h1 := slot1_identity (C.map (sp s x)).sum
    (E.map (sp s x)).sum (H.map (sp s x)).sum
    (domainCurrent s C) (domainCurrent s E) (domainCurrent s H) A
  have h2 := slot2_identity (C.map (sp s x)).sum
    (D.map (sp s x)).sum (H.map (sp s x)).sum
    (domainCurrent s C) (domainCurrent s D) (domainCurrent s H) A
  have h3 := slot3_identity (C.map (sp s x)).sum
    (D.map (sp s x)).sum (E.map (sp s x)).sum
    (domainCurrent s C) (domainCurrent s D) (domainCurrent s E) A
  unfold quarticWeightedKernel cubicTransportKernel quarticMassKernel
  linear_combination
    (letter x C) * h0 + (letter x D) * h1 +
    (letter x E) * h2 + (letter x H) * h3

theorem actual_quartic_mass_assembly (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    (weighted (sp s x) x (fun w => quartPart (phi s) w B) A -
      endpoint x (fun Z => quartPart (phi s) A Z) B) +
      cubicTransport s x B A =
      quadSum (fun C D E H => quarticMassKernel s x C D E H A) B := by
  rw [quartic_source_defect s x B A hr, cubic_transport_expanded,
    ← DiskCosineQuartic.quadSum_add]
  congr 1
  funext C D E H
  exact quartic_local_assembly s x C D E H A

end YMEYM.DiskSineQuarticAssembly077
