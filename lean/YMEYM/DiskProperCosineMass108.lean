import YMEYM.DiskProperEndpoint085

/-! The 065 cosine candidate's forced mass equation needs only regularity of
strictly shorter second-word channels. The full root is never divided out. -/
set_option autoImplicit false

namespace YMEYM.DiskProperCosineMass108

open DiskPeriodBG DiskLeadingDuality DiskLeadingInsertion DiskInsertionMass
open DiskInsertionQuadratic DiskInsertionMoments DiskDomainCubic
open DiskDomainQuadratic DiskDomainQuartic DiskDomainMass
open DiskCosineLocal DiskCosineOperators DiskCosineLinear DiskCosineContactMass
open DiskCosineCubic DiskCosineQuartic DiskCosineForcing DiskCosineClosedEquation
open DiskCosineEndpointCuts DiskAmputatedSine085 DiskProperEndpoint085
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion
open DiskEndpointOperator DiskContactCuts DiskContactMulticuts
open DiskCorrectionContactCalculus CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

theorem endpoint_mass_inner_gradient_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B * endpoint x (fun C => gradient (sp s x) (domainCurrent s C) A) B =
      endpoint x (fun C => gradient (sp s x) (fun v => (numer s v C).1) A) B +
      endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B := by
  have he := endpoint_mass s x (fun C => gradient (sp s x) (domainCurrent s C) A) B
  have hc : gradient (sp s x)
      (fun D => gradient (sp s x) (domainCurrent s D) A) =
      (fun C => gradient2 (sp s x) (domainCurrent s C) A) :=
    funext (fun C => gradient_cross_domain s x C A)
  rw [hc] at he
  have hm : endpoint x (fun C => sA s C * gradient (sp s x) (domainCurrent s C) A) B =
      endpoint x (fun C => gradient (sp s x) (fun v => (numer s v C).1) A) B := by
    apply endpoint_congr_proper
    intro C hC hlen
    unfold gradient
    dsimp only
    rw [← leading_mass_domain s A C (hr C hC hlen C (List.Sublist.refl C))]
    ring
  rw [hm] at he
  linear_combination -he

theorem linear_mass_expanded_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B * cosineLinear s x B A =
      -3 * (bracketSum
        (fun C v => endpoint x (fun D => gradient (sp s x) (domainCurrent s D) v) C)
        (domainCurrent s) B A +
      bracketSum (fun C => gradient (sp s x) (domainCurrent s C))
        (fun C v => endpoint x (fun D => domainCurrent s D v) C) B A +
      (bracketSum (fun C v => endpoint x (fun D => domainCurrent s D v) C)
        (fun C => gradient (sp s x) (domainCurrent s C)) B A +
      bracketSum (domainCurrent s)
        (fun C v => endpoint x (fun D => gradient (sp s x) (domainCurrent s D) v) C) B A)) -
      3 * endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B := by
  have hn : (fun C => gradient (sp s x) (fun v => (numer s v C).1) A) =
      (fun C => gradient (sp s x)
        (bracketSum (domainCurrent s) (domainCurrent s) C) A) := by
    funext C
    congr 1
    funext v
    exact leading_numerator_bracket s C v
  have h := endpoint_mass_inner_gradient_proper s x B A hr
  rw [hn] at h
  have he := endpoint_gradient_bracket (sp s x) x
    (domainCurrent s) (domainCurrent s) B A
  unfold cosineLinear
  rw [he] at h
  linear_combination -3 * h

theorem linear_remainder_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B*cosineLinear s x B A -
      bracketSum (domainCurrent s) (cosineLinear s x) B A -
      bracketSum (cosineLinear s x) (domainCurrent s) B A =
      -3*gradientCross s x B A -
      3*endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B := by
  have hl := linear_mass_expanded_proper s x B A hr
  rw [hl]
  have hf : cosineLinear s x = fun C v =>
      -3*endpoint x (fun D => gradient (sp s x) (domainCurrent s D) v) C := rfl
  rw [hf,bracket_smul_left,bracket_smul_right]
  unfold gradientCross gradientCurrent edge
  ring

theorem cosine_contact_mass_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B * cosineContact s x B A =
      triSum (fun C D E =>
        2 * letter x D * contactMassPair s x C E A -
        letter x E * contactMassPair s x C D A -
        letter x C * contactMassPair s x D E A) B := by
  unfold cosineContact
  rw [← triSum_smul]
  apply triSum_congr
  intro C D E he
  have hn : domainCurrent s [] = (fun _ => (0 : K)) :=
    funext (domain_empty s)
  have hb : bracketSum (domainCurrent s) (domainCurrent s) [] =
      (fun _ => (0 : K)) := DiskProperContact085.bracket_empty_current s
  by_cases hC0 : C = []
  · subst C
    simp [contactMassPair, hn, hb, anti, letter,
      convolution_zero_left, convolution_zero_right]
  by_cases hD0 : D = []
  · subst D
    simp [contactMassPair, hn, hb, anti, letter,
      convolution_zero_left, convolution_zero_right]
  by_cases hE0 : E = []
  · subst E
    simp [contactMassPair, hn, hb, anti, letter,
      convolution_zero_left, convolution_zero_right]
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
    ← pair_mass_actual s x C D A
    (hC C (List.Sublist.refl C)) (hD D (List.Sublist.refl D)),
    ← pair_mass_actual s x D E A
    (hD D (List.Sublist.refl D)) (hE E (List.Sublist.refl E))]
  have hm1 := mass_letter_first s x C D E
  have hm2 := mass_letter_middle s x C D E
  have hm3 := mass_letter_last s x C D E
  rw [he] at hm1 hm2 hm3
  linear_combination
    -(anti (domainCurrent s D) (domainCurrent s E) A) * hm1 +
    2 * (anti (domainCurrent s C) (domainCurrent s E) A) * hm2 -
    (anti (domainCurrent s C) (domainCurrent s D) A) * hm3

theorem contact_mass_split_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B*cosineContact s x B A = higherContact (domainCurrent s) x B A +
      triSum (fun C D E => contactCrossKernel s x C D E A) B := by
  rw [cosine_contact_mass_proper s x B A hr]
  unfold higherContact
  rw [← triSum_add]
  congr 1
  funext C D E
  unfold contactMassPair contactCrossKernel
  ring

theorem closed_mass_equation_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B*cosineClosed s x B A =
      bracketSum (domainCurrent s) (cosineClosed s x) B A +
      bracketSum (cosineClosed s x) (domainCurrent s) B A -
      6*quadraticCross s x B A -
      3*endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B +
      ((decomp3 B).map fun p => cubicDomainBoundary s x p.1 p.2.1 p.2.2 A).sum +
      ((decomp4 B).map fun p => quarticDomainBoundary s x p.1 p.2.1 p.2.2.1 p.2.2.2 A).sum := by
  have h1 := linear_remainder_proper s x B A hr
  have h2 := contact_mass_split_proper s x B A hr
  have h3 := actual_higherContact_identity s x B A
  have h4 := cubic_forcing s x B A
  have hc : cosineClosed s x = fun C v => cosineLinear s x C v+cosineContact s x C v := rfl
  rw [hc,bracket_add_left,bracket_add_right]
  dsimp only
  linear_combination h1+h2+h3+h4

end YMEYM.DiskProperCosineMass108
