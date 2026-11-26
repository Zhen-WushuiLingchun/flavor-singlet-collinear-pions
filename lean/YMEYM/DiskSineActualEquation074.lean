import YMEYM.DiskSineSource074

/-! The actual order-two BG sine current has a mass equation whose cubic
and quartic sources are the prefix-weighted literal vertices.  The quadratic
term uses the proved all-length cosine expression of 065 on proper second-word
subwords.  Regularity is retained explicitly; no root-zero specialization is
asserted. -/
set_option autoImplicit false
namespace YMEYM.DiskSineActualEquation074

open DiskPeriodBG DiskDomainCubic DiskDomainQuartic DiskDomainQuadratic
open DiskDomainSine DiskDomainMass DiskCosineInduction DiskCosineOperators
open DiskCosineEndpointCuts DiskCosineForcing DiskSineSource074
open DiskWeightedInsertion DiskInsertionMoments DiskLeadingInsertion
open DiskShufflePrimitive DiskWordConvolution CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

def sineQuadraticClosed (s : ℕ → ℕ → K) (x : ℕ)
    (C D A : List ℕ) : K :=
  commutator (domainCurrent s C) (sineCurrent s (sp s x) x D) A +
  commutator (sineCurrent s (sp s x) x C) (domainCurrent s D) A +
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

theorem sine_quadratic_closed (s : ℕ → ℕ → K) (x : ℕ)
    (C D A : List ℕ) (hC : Regular s C) (hD : Regular s D) :
    sineQuadratic s (sp s x) x C D A = sineQuadraticClosed s x C D A := by
  have hwC : weighted (sp s x) x (domainCurrent s C) =
      edge (domainCurrent s) x C :=
    funext (fun v => weighted_domain s x C v hC)
  have hwD : weighted (sp s x) x (domainCurrent s D) =
      edge (domainCurrent s) x D :=
    funext (fun v => weighted_domain s x D v hD)
  have hcC : cosineCurrent s (sp s x) x C = cosineClosed s x C :=
    funext (fun v => cosine_closed s x C v hC)
  have hcD : cosineCurrent s (sp s x) x D = cosineClosed s x D :=
    funext (fun v => cosine_closed s x D v hD)
  unfold sineQuadratic sineQuadraticClosed
  rw [hwC, hwD, hcC, hcD]

theorem actual_sine_mass_closed (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    sA s B * sineCurrent s (sp s x) x B A =
      ((decomp2 B).map fun p => sineQuadraticClosed s x p.1 p.2 A).sum +
      ((decomp3 B).map fun p => cubicSource s x p.1 p.2.1 p.2.2 A).sum +
      ((decomp4 B).map fun p =>
        quarticSource s x p.1 p.2.1 p.2.2.1 p.2.2.2 A).sum := by
  have hq : ((decomp2 B).map fun p =>
      sineQuadratic s (sp s x) x p.1 p.2 A).sum =
      ((decomp2 B).map fun p => sineQuadraticClosed s x p.1 p.2 A).sum := by
    congr 1
    apply List.map_congr_left
    intro p hp
    have he := (decomp2_spec _ _ hp).2.2
    have hC : p.1.Sublist B := by rw [← he]; exact List.sublist_append_left _ _
    have hD : p.2.Sublist B := by rw [← he]; exact List.sublist_append_right _ _
    exact sine_quadratic_closed s x p.1 p.2 A
      (regular_sublist s hr hC) (regular_sublist s hr hD)
  rw [sine_current_recursion s (sp s x) x A B
    (hr B (List.Sublist.refl B)),
    weighted_cubic_source s x B A, weighted_quartic_source s x B A, hq]

end YMEYM.DiskSineActualEquation074
