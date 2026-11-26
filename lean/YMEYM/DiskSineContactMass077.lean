import YMEYM.DiskSineCandidate074

/-! Mass transport of the actual three-cut sine contact. The only denominator
assumption is `Regular s B`; no sine monodromy statement is used. -/
set_option autoImplicit false
namespace YMEYM.DiskSineContactMass077

open DiskPeriodBG DiskDomainCubic DiskCosineLocal DiskCosineOperators
open DiskCosineContactMass DiskCosineLinear DiskSineCandidate074
open DiskShufflePrimitive DiskWordConvolution DiskContactCuts DiskContactMulticuts
open DiskLeadingInsertion DiskInsertionQuadratic DiskEndpointOperator
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

def convMassPair (s : ℕ → ℕ → K) (x : ℕ) (C D A : List ℕ) : K :=
  convolution (bracketSum (domainCurrent s) (domainCurrent s) C)
    (domainCurrent s D) A +
  convolution (domainCurrent s C)
    (bracketSum (domainCurrent s) (domainCurrent s) D) A +
  (kdot s C D + (C.map (sp s x)).sum + (D.map (sp s x)).sum) *
    convolution (domainCurrent s C) (domainCurrent s D) A

theorem pair_mass_conv (s : ℕ → ℕ → K) (x : ℕ) (C D A : List ℕ)
    (hC : 2 ≤ C.length → sA s C ≠ 0) (hD : 2 ≤ D.length → sA s D ≠ 0) :
    pairMass s x C D * convolution (domainCurrent s C) (domainCurrent s D) A =
      convMassPair s x C D A := by
  have hc : bracketSum (domainCurrent s) (domainCurrent s) C =
      (fun v => sA s C * domainCurrent s C v) := by
    funext v
    rw [← leading_numerator_bracket, DiskDomainMass.leading_mass_domain s v C hC]
  have hd : bracketSum (domainCurrent s) (domainCurrent s) D =
      (fun v => sA s D * domainCurrent s D v) := by
    funext v
    rw [← leading_numerator_bracket, DiskDomainMass.leading_mass_domain s v D hD]
  rw [convMassPair, hc, hd, convolution_smul_left, convolution_smul_right]
  unfold pairMass
  ring

def higherSineContact (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  triSum (fun C D E =>
    letter x D *
      (anti (bracketSum (domainCurrent s) (domainCurrent s) C)
        (domainCurrent s E) A +
       anti (domainCurrent s C)
        (bracketSum (domainCurrent s) (domainCurrent s) E) A) -
    letter x E *
      (convolution (bracketSum (domainCurrent s) (domainCurrent s) C)
        (domainCurrent s D) A +
       convolution (domainCurrent s C)
        (bracketSum (domainCurrent s) (domainCurrent s) D) A) -
    letter x C *
      (convolution (bracketSum (domainCurrent s) (domainCurrent s) E)
        (domainCurrent s D) A +
       convolution (domainCurrent s E)
        (bracketSum (domainCurrent s) (domainCurrent s) D) A)) B

def crossSineContact (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  triSum (fun C D E =>
    letter x D * (kdot s C E + (C.map (sp s x)).sum +
      (E.map (sp s x)).sum) * anti (domainCurrent s C) (domainCurrent s E) A -
    letter x E * (kdot s C D + (C.map (sp s x)).sum +
      (D.map (sp s x)).sum) * convolution (domainCurrent s C)
        (domainCurrent s D) A -
    letter x C * (kdot s E D + (E.map (sp s x)).sum +
      (D.map (sp s x)).sum) * convolution (domainCurrent s E)
        (domainCurrent s D) A) B

theorem sine_contact_mass (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : Regular s B) :
    sA s B * sineContact s x B A =
      triSum (fun C D E =>
        letter x D * contactMassPair s x C E A -
        letter x E * convMassPair s x C D A -
        letter x C * convMassPair s x E D A) B := by
  unfold sineContact
  rw [← triSum_smul]
  apply triSum_congr
  intro C D E he
  have hC : C.Sublist B := by
    rw [← he]
    exact (List.sublist_append_left C D).trans (List.sublist_append_left (C++D) E)
  have hD : D.Sublist B := by
    rw [← he]
    exact (List.sublist_append_right C D).trans (List.sublist_append_left (C++D) E)
  have hE : E.Sublist B := by
    rw [← he]
    exact List.sublist_append_right (C++D) E
  rw [← pair_mass_actual s x C E A (hr C hC) (hr E hE),
    ← pair_mass_conv s x C D A (hr C hC) (hr D hD),
    ← pair_mass_conv s x E D A (hr E hE) (hr D hD)]
  have hm1 := mass_letter_first s x C D E
  have hm2 := mass_letter_middle s x C D E
  have hm3 := mass_letter_last s x C D E
  rw [he] at hm1 hm2 hm3
  have hcomm : pairMass s x E D = pairMass s x D E := by
    unfold pairMass
    rw [kdot_comm s E D]
    ring
  rw [hcomm]
  linear_combination
    -(convolution (domainCurrent s E) (domainCurrent s D) A) * hm1 +
    (anti (domainCurrent s C) (domainCurrent s E) A) * hm2 -
    (convolution (domainCurrent s C) (domainCurrent s D) A) * hm3

theorem sine_contact_mass_split (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    sA s B * sineContact s x B A =
      higherSineContact s x B A + crossSineContact s x B A := by
  rw [sine_contact_mass s x B A hr]
  unfold higherSineContact crossSineContact
  rw [← triSum_add]
  congr 1
  funext C D E
  unfold contactMassPair convMassPair
  ring

end YMEYM.DiskSineContactMass077
