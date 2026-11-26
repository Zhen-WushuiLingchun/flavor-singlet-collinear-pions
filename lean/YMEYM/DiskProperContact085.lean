import YMEYM.DiskAmputatedSine085

/-! The three-cut sine contact mass needs only proper second-word
denominators. Empty-block all-cut terms are zero and are treated separately,
so a zero whole-word root is admissible. -/
set_option autoImplicit false
namespace YMEYM.DiskProperContact085

open DiskPeriodBG DiskDomainCubic DiskCosineLocal DiskCosineLinear
open DiskCosineContactMass DiskSineCandidate074 DiskSineContactMass077
open DiskAmputatedSine085 DiskContactCuts DiskContactMulticuts
open DiskShufflePrimitive DiskWordConvolution DiskInsertionQuadratic
open DiskWeightedInsertion DiskEndpointOperator DiskLeadingInsertion
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

theorem bracket_empty_current (s : ℕ → ℕ → K) :
    bracketSum (domainCurrent s) (domainCurrent s) [] =
      (fun _ => (0 : K)) := by
  funext A
  have hn : domainCurrent s [] = (fun _ => (0 : K)) :=
    funext (domain_empty s)
  simp [bracketSum, cuts_nil, DiskWordConvolution.commutator,
    hn, convolution_zero_right]

theorem sine_contact_mass_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B * sineContact s x B A =
      triSum (fun C D E =>
        letter x D * contactMassPair s x C E A -
        letter x E * convMassPair s x C D A -
        letter x C * convMassPair s x E D A) B := by
  unfold sineContact
  rw [← triSum_smul]
  apply triSum_congr
  intro C D E he
  have hn : domainCurrent s [] = (fun _ => (0 : K)) :=
    funext (domain_empty s)
  have hb := bracket_empty_current s
  by_cases hC0 : C = []
  · subst C
    simp [contactMassPair, convMassPair, hn, hb, anti,
       letter, convolution_zero_left, convolution_zero_right]
  by_cases hD0 : D = []
  · subst D
    simp [contactMassPair, convMassPair, hn, hb, anti,
       letter, convolution_zero_right]
  by_cases hE0 : E = []
  · subst E
    simp [contactMassPair, convMassPair, hn, hb, anti,
      letter, convolution_zero_left, convolution_zero_right]
  have hCsub : C.Sublist B := by
    rw [← he]
    exact (List.sublist_append_left C D).trans
      (List.sublist_append_left (C ++ D) E)
  have hDsub : D.Sublist B := by
    rw [← he]
    exact (List.sublist_append_right C D).trans
      (List.sublist_append_left (C ++ D) E)
  have hEsub : E.Sublist B := by
    rw [← he]
    exact List.sublist_append_right (C ++ D) E
  have hClen : C.length < B.length := by
    rw [← he]
    simp only [List.length_append]
    have hd : 0 < D.length := List.length_pos_iff.mpr hD0
    omega
  have hDlen : D.length < B.length := by
    rw [← he]
    simp only [List.length_append]
    have hc : 0 < C.length := List.length_pos_iff.mpr hC0
    omega
  have hElen : E.length < B.length := by
    rw [← he]
    simp only [List.length_append]
    have hc : 0 < C.length := List.length_pos_iff.mpr hC0
    omega
  have hC := hr C hCsub hClen
  have hD := hr D hDsub hDlen
  have hE := hr E hEsub hElen
  rw [← pair_mass_actual s x C E A
    (hC C (List.Sublist.refl C)) (hE E (List.Sublist.refl E)),
    ← pair_mass_conv s x C D A
      (hC C (List.Sublist.refl C)) (hD D (List.Sublist.refl D)),
    ← pair_mass_conv s x E D A
      (hE E (List.Sublist.refl E)) (hD D (List.Sublist.refl D))]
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

/-- Exact 077 contact mass split survives an identically zero whole-word
root. No sine-current identity at that root is used. -/
theorem sine_contact_mass_split_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B * sineContact s x B A =
      higherSineContact s x B A + crossSineContact s x B A := by
  rw [sine_contact_mass_proper s x B A hr]
  unfold higherSineContact crossSineContact
  rw [← triSum_add]
  congr 1
  funext C D E
  unfold contactMassPair convMassPair
  ring

end YMEYM.DiskProperContact085
