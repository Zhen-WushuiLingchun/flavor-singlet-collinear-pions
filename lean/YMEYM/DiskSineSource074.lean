import YMEYM.DiskSineProductInsertion

/-! Expand the literal cubic and quartic BG source under a prefix-weighted
first-word insertion.  This is an equality of actual word convolutions, with
the full sixteen-term quartic vertex of `DiskDomainQuartic`; it does not use a
monodromy identity or any assumption on the root mass. -/
set_option autoImplicit false
namespace YMEYM.DiskSineSource074

open DiskPeriodBG DiskDomainCubic DiskDomainQuartic DiskCosineLocal
open DiskSineProductInsertion DiskShufflePrimitive DiskWordConvolution
open DiskWeightedInsertion DiskContactCuts DiskCosineQuartic DiskEndpointOperator
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

theorem domain_singleton (s : ℕ → ℕ → K) (x : ℕ) (C : List ℕ) :
    domainCurrent s C [x] = letter x C := actual_singleton s x C

def weightedTripleContact (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : K :=
  tripleProduct (weighted (sp s x) x (domainCurrent s C))
    (domainCurrent s D) (domainCurrent s E) A +
  tripleProduct (domainCurrent s C)
    (weighted (sp s x) x (domainCurrent s D)) (domainCurrent s E) A +
  tripleProduct (domainCurrent s C) (domainCurrent s D)
    (weighted (sp s x) x (domainCurrent s E)) A +
  letter x D * convolution (gradient (sp s x) (domainCurrent s C))
    (domainCurrent s E) A +
  letter x E * convolution (gradient (sp s x) (domainCurrent s C))
    (domainCurrent s D) A +
  letter x E * convolution (domainCurrent s C)
    (gradient (sp s x) (domainCurrent s D)) A

theorem weighted_triple_actual (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) :
    weighted (sp s x) x (triple s C D E) A =
      weightedTripleContact s x C D E A := by
  change weighted (sp s x) x
    (tripleProduct (domainCurrent s C) (domainCurrent s D) (domainCurrent s E)) A = _
  rw [DiskSineProductInsertion.weighted_triple (sp s x) x
    (domainCurrent s C) (domainCurrent s D) (domainCurrent s E)
    (domainCurrent_primitive s D) (domainCurrent_primitive s E)]
  unfold weightedTripleContact
  simp only [domain_singleton]

def weightedQuadrupleContact (s : ℕ → ℕ → K) (x : ℕ)
    (C D E F A : List ℕ) : K :=
  convolution (weighted (sp s x) x (domainCurrent s C))
    (tripleProduct (domainCurrent s D) (domainCurrent s E) (domainCurrent s F)) A +
  convolution (domainCurrent s C)
    (tripleProduct (weighted (sp s x) x (domainCurrent s D))
      (domainCurrent s E) (domainCurrent s F)) A +
  convolution (domainCurrent s C)
    (tripleProduct (domainCurrent s D)
      (weighted (sp s x) x (domainCurrent s E)) (domainCurrent s F)) A +
  convolution (domainCurrent s C)
    (tripleProduct (domainCurrent s D) (domainCurrent s E)
      (weighted (sp s x) x (domainCurrent s F))) A +
  letter x D * tripleProduct (gradient (sp s x) (domainCurrent s C))
    (domainCurrent s E) (domainCurrent s F) A +
  letter x E * tripleProduct (gradient (sp s x) (domainCurrent s C))
    (domainCurrent s D) (domainCurrent s F) A +
  letter x E * tripleProduct (domainCurrent s C)
    (gradient (sp s x) (domainCurrent s D)) (domainCurrent s F) A +
  letter x F * tripleProduct (gradient (sp s x) (domainCurrent s C))
    (domainCurrent s D) (domainCurrent s E) A +
  letter x F * tripleProduct (domainCurrent s C)
    (gradient (sp s x) (domainCurrent s D)) (domainCurrent s E) A +
  letter x F * tripleProduct (domainCurrent s C) (domainCurrent s D)
    (gradient (sp s x) (domainCurrent s E)) A

theorem weighted_quadruple_actual (s : ℕ → ℕ → K) (x : ℕ)
    (C D E F A : List ℕ) :
    weighted (sp s x) x (quadruple s C D E F) A =
      weightedQuadrupleContact s x C D E F A := by
  change weighted (sp s x) x
    (convolution (domainCurrent s C)
      (tripleProduct (domainCurrent s D) (domainCurrent s E) (domainCurrent s F))) A = _
  rw [DiskSineProductInsertion.weighted_four (sp s x) x
    (domainCurrent s C) (domainCurrent s D) (domainCurrent s E)
    (domainCurrent s F) (domainCurrent_primitive s D)
    (domainCurrent_primitive s E) (domainCurrent_primitive s F)]
  unfold weightedQuadrupleContact
  simp only [domain_singleton]

def cubicSource (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : K :=
  kdot s C E * (weightedTripleContact s x C E D A +
    weightedTripleContact s x E C D A +
    weightedTripleContact s x D C E A +
    weightedTripleContact s x D E C A) -
  (kdot s C D + kdot s D E) *
    (weightedTripleContact s x C D E A +
      weightedTripleContact s x E D C A)

theorem weighted_cubic_vertex (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) :
    weighted (sp s x) x (cubicDomainVertex s C D E) A =
      cubicSource s x C D E A := by
  unfold cubicDomainVertex cubicSource
  simp only [weighted_sub, weighted_mul, weighted_add, weighted_triple_actual]

def quarticSource (s : ℕ → ℕ → K) (x : ℕ)
    (C D E F A : List ℕ) : K :=
  weightedQuadrupleContact s x C D F E A -
  weightedQuadrupleContact s x C D E F A +
  weightedQuadrupleContact s x C E D F A -
  weightedQuadrupleContact s x C F D E A +
  weightedQuadrupleContact s x D C E F A -
  weightedQuadrupleContact s x D C F E A -
  weightedQuadrupleContact s x D E C F A +
  weightedQuadrupleContact s x D F C E A -
  weightedQuadrupleContact s x E C F D A +
  weightedQuadrupleContact s x E D F C A +
  weightedQuadrupleContact s x E F C D A -
  weightedQuadrupleContact s x E F D C A +
  weightedQuadrupleContact s x F C E D A -
  weightedQuadrupleContact s x F D E C A -
  weightedQuadrupleContact s x F E C D A +
  weightedQuadrupleContact s x F E D C A

theorem weighted_quartic_vertex (s : ℕ → ℕ → K) (x : ℕ)
    (C D E F A : List ℕ) :
    weighted (sp s x) x (quarticDomainVertex s C D E F) A =
      quarticSource s x C D E F A := by
  unfold quarticDomainVertex quarticSource
  simp only [weighted_add, weighted_sub, weighted_quadruple_actual]

theorem weighted_cubic_source (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    weighted (sp s x) x (fun w => cubPart s (phi s) w B) A =
      ((decomp3 B).map fun p => cubicSource s x p.1 p.2.1 p.2.2 A).sum := by
  have hc : (fun w => cubPart s (phi s) w B) =
      (fun w => ((decomp3 B).map fun p =>
        cubicDomainVertex s p.1 p.2.1 p.2.2 w).sum) :=
    funext (fun w => cubic_domain s w B)
  rw [hc, DiskLeadingEquation.weighted_list_sum]
  congr 1
  apply List.map_congr_left
  intro p _
  exact weighted_cubic_vertex s x p.1 p.2.1 p.2.2 A

theorem weighted_quartic_source (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    weighted (sp s x) x (fun w => quartPart (phi s) w B) A =
      ((decomp4 B).map fun p =>
        quarticSource s x p.1 p.2.1 p.2.2.1 p.2.2.2 A).sum := by
  have hq : (fun w => quartPart (phi s) w B) =
      (fun w => ((decomp4 B).map fun p =>
        quarticDomainVertex s p.1 p.2.1 p.2.2.1 p.2.2.2 w).sum) :=
    funext (fun w => quartic_domain s w B)
  rw [hq, DiskLeadingEquation.weighted_list_sum]
  congr 1
  apply List.map_congr_left
  intro p _
  exact weighted_quartic_vertex s x p.1 p.2.1 p.2.2.1 p.2.2.2 A

end YMEYM.DiskSineSource074
