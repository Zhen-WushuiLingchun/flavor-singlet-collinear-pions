import YMEYM.DiskSineCubicVertex077

/-! Rebracket the exact cubic endpoint defect into its three-block weighted
part and its four-block momentum transport. -/
set_option autoImplicit false
namespace YMEYM.DiskSineCubicTransport077

open DiskPeriodBG DiskDomainCubic DiskCosineLocal DiskCosineOperators
open DiskSineCubicVertex077 DiskSineQuarticLocal077
open DiskWeightedInsertion DiskShufflePrimitive DiskWordConvolution
open DiskEndpointOperator DiskCosineEndpointCuts DiskContactCuts
open DiskContactMulticuts DiskCosineQuartic DiskLeadingInsertion
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

def cubicWeightedPart (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) : K :=
  triSum (fun C D E =>
    letter x C * weightedExtra0 (kdot s C E)
      (kdot s C D + kdot s D E) (D.map (sp s x)).sum
      (E.map (sp s x)).sum (domainCurrent s D) (domainCurrent s E) A +
    letter x D * weightedExtra1 (kdot s C E)
      (kdot s C D + kdot s D E) (C.map (sp s x)).sum
      (E.map (sp s x)).sum (domainCurrent s C) (domainCurrent s E) A +
    letter x E * weightedExtra2 (kdot s C E)
      (kdot s C D + kdot s D E) (C.map (sp s x)).sum
      (D.map (sp s x)).sum (domainCurrent s C) (domainCurrent s D) A) B

def cubicTransport (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) : K :=
  triSum (fun C D E =>
    (E.map (sp s x)).sum *
      cubicP (edge (domainCurrent s) x C) (domainCurrent s D)
        (domainCurrent s E) A -
    (D.map (sp s x)).sum *
      cubicQ (edge (domainCurrent s) x C) (domainCurrent s D)
        (domainCurrent s E) A -
    ((C.map (sp s x)).sum + (E.map (sp s x)).sum) *
      cubicQ (domainCurrent s C) (edge (domainCurrent s) x D)
        (domainCurrent s E) A +
    (C.map (sp s x)).sum *
      cubicP (domainCurrent s C) (domainCurrent s D)
        (edge (domainCurrent s) x E) A -
    (D.map (sp s x)).sum *
      cubicQ (domainCurrent s C) (domainCurrent s D)
        (edge (domainCurrent s) x E) A) B

theorem cubic_source_defect_split (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    weighted (sp s x) x (fun w => cubPart s (phi s) w B) A -
      endpoint x (fun Z => cubPart s (phi s) A Z) B =
      cubicWeightedPart s x B A + cubicTransport s x B A := by
  rw [cubic_source_defect s x B A hr]
  unfold cubicWeightedPart cubicTransport cubicDefectKernel
  rw [← triSum_add]
  congr 1
  funext C D E
  ring

def cubicTransportKernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E H A : List ℕ) : K :=
  letter x C *
    (-(H.map (sp s x)).sum *
        cubicP (domainCurrent s D) (domainCurrent s E)
          (domainCurrent s H) A +
      (E.map (sp s x)).sum *
        cubicQ (domainCurrent s D) (domainCurrent s E)
          (domainCurrent s H) A) +
  letter x D *
    ((H.map (sp s x)).sum *
        cubicP (domainCurrent s C) (domainCurrent s E)
          (domainCurrent s H) A +
      ((C.map (sp s x)).sum + (H.map (sp s x)).sum -
        (E.map (sp s x)).sum) *
        cubicQ (domainCurrent s C) (domainCurrent s E)
          (domainCurrent s H) A) +
  letter x E *
    (-(C.map (sp s x)).sum *
        cubicP (domainCurrent s C) (domainCurrent s D)
          (domainCurrent s H) A +
      ((D.map (sp s x)).sum - (C.map (sp s x)).sum -
        (H.map (sp s x)).sum) *
        cubicQ (domainCurrent s C) (domainCurrent s D)
          (domainCurrent s H) A) +
  letter x H *
    ((C.map (sp s x)).sum *
        cubicP (domainCurrent s C) (domainCurrent s D)
          (domainCurrent s E) A -
      (D.map (sp s x)).sum *
        cubicQ (domainCurrent s C) (domainCurrent s D)
          (domainCurrent s E) A)

theorem cubic_transport_expanded (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    cubicTransport s x B A =
      quadSum (fun C D E H => cubicTransportKernel s x C D E H A) B := by
  unfold cubicTransport
  simp only [triSum_add, triSum_sub,
    cubicP_edge_first, cubicQ_edge_first,
    cubicQ_edge_second, cubicP_edge_third, cubicQ_edge_third,
    ← cutSum_smul]
  rw [triSum_cut_first, triSum_cut_first, triSum_cut_middle,
    triSum_cut_last, triSum_cut_last]
  simp only [← DiskCosineQuartic.quadSum_add,
    ← DiskCosineQuartic.quadSum_sub]
  congr 1
  funext C D E H
  unfold cubicTransportKernel
  ring

end YMEYM.DiskSineCubicTransport077
