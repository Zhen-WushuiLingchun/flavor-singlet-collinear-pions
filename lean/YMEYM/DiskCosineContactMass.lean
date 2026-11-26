import YMEYM.DiskCosineLinear

/-! Mass transport through the explicit three-block cosine contact. -/
set_option autoImplicit false
namespace YMEYM.DiskCosineContactMass
open DiskPeriodBG DiskLeadingDuality DiskLeadingInsertion DiskInsertionQuadratic
open DiskDomainCubic DiskDomainMass DiskCosineLocal DiskCosineOperators DiskCosineLinear
open DiskWeightedInsertion DiskWordConvolution DiskCorrectionContactCalculus DiskEndpointOperator
open DiskContactCuts DiskContactMulticuts CayleyRowIdentity CayleyShuffleSplits
variable {K : Type*} [Field K]

theorem kdot_append_left (s : ℕ → ℕ → K) (C D E : List ℕ) :
    kdot s (C++D) E = kdot s C E+kdot s D E := by
  simp only [kdot,List.map_append,List.sum_append]

theorem kdot_singleton_right (s : ℕ → ℕ → K) (x : ℕ) (C : List ℕ) :
    kdot s C [x] = (C.map (sp s x)).sum := by
  simp only [kdot,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  congr 1
  apply List.map_congr_left
  intro a _
  exact sp_comm s a x

theorem mass_three (s : ℕ → ℕ → K) (C D E : List ℕ) :
    sA s (C++D++E) = sA s C+sA s D+sA s E+
      kdot s C D+kdot s C E+kdot s D E := by
  rw [sA_append,sA_append,kdot_append_left]
  ring

def pairMass (s : ℕ → ℕ → K) (x : ℕ) (C D : List ℕ) : K :=
  sA s C+sA s D+kdot s C D+(C.map (sp s x)).sum+(D.map (sp s x)).sum

theorem mass_letter_first (s : ℕ → ℕ → K) (x : ℕ) (C D E : List ℕ) :
    sA s (C++D++E)*letter x C = letter x C*pairMass s x D E := by
  by_cases h : C=[x]
  · subst C
    simp only [letter,ite_true,mul_one,one_mul,pairMass,mass_three,sA,
      List.map_nil,List.sum_nil,add_zero,kdot,List.map_cons,List.sum_cons]
    ring
  · simp [letter,h]

theorem mass_letter_middle (s : ℕ → ℕ → K) (x : ℕ) (C D E : List ℕ) :
    sA s (C++D++E)*letter x D = letter x D*pairMass s x C E := by
  by_cases h : D=[x]
  · subst D
    simp only [letter,ite_true,mul_one,one_mul,pairMass,mass_three,sA,
      List.map_nil,List.sum_nil,add_zero,kdot_singleton_right]
    simp only [kdot,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    ring
  · simp [letter,h]

theorem mass_letter_last (s : ℕ → ℕ → K) (x : ℕ) (C D E : List ℕ) :
    sA s (C++D++E)*letter x E = letter x E*pairMass s x C D := by
  by_cases h : E=[x]
  · subst E
    simp only [letter,ite_true,mul_one,one_mul,pairMass,mass_three,sA,
      List.map_nil,List.sum_nil,add_zero,kdot_singleton_right]
  · simp [letter,h]

theorem anti_smul_left (c : K) (f g : List ℕ → K) (A : List ℕ) :
    anti (fun v => c*f v) g A = c*anti f g A := by
  simp only [anti,convolution_smul_left,convolution_smul_right]
  ring

theorem anti_smul_right (c : K) (f g : List ℕ → K) (A : List ℕ) :
    anti f (fun v => c*g v) A = c*anti f g A := by
  simp only [anti,convolution_smul_left,convolution_smul_right]
  ring

def contactMassPair (s : ℕ → ℕ → K) (x : ℕ) (C D A : List ℕ) : K :=
  anti (bracketSum (domainCurrent s) (domainCurrent s) C) (domainCurrent s D) A +
  anti (domainCurrent s C) (bracketSum (domainCurrent s) (domainCurrent s) D) A +
  (kdot s C D+(C.map (sp s x)).sum+(D.map (sp s x)).sum)*
    anti (domainCurrent s C) (domainCurrent s D) A

theorem pair_mass_actual (s : ℕ → ℕ → K) (x : ℕ) (C D A : List ℕ)
    (hC : 2 ≤ C.length → sA s C ≠ 0) (hD : 2 ≤ D.length → sA s D ≠ 0) :
    pairMass s x C D*anti (domainCurrent s C) (domainCurrent s D) A =
      contactMassPair s x C D A := by
  have hc : bracketSum (domainCurrent s) (domainCurrent s) C =
      (fun v => sA s C*domainCurrent s C v) := by
    funext v
    rw [← leading_numerator_bracket,leading_mass_domain s v C hC]
  have hd : bracketSum (domainCurrent s) (domainCurrent s) D =
      (fun v => sA s D*domainCurrent s D v) := by
    funext v
    rw [← leading_numerator_bracket,leading_mass_domain s v D hD]
  rw [contactMassPair,hc,hd,anti_smul_left,anti_smul_right]
  unfold pairMass
  ring

theorem contact_mass (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : Regular s B) :
    sA s B*cosineContact s x B A =
      triSum (fun C D E => 2*letter x D*contactMassPair s x C E A -
        letter x E*contactMassPair s x C D A -
        letter x C*contactMassPair s x D E A) B := by
  unfold cosineContact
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
    ← pair_mass_actual s x C D A (hr C hC) (hr D hD),
    ← pair_mass_actual s x D E A (hr D hD) (hr E hE)]
  have hm1 := mass_letter_first s x C D E
  have hm2 := mass_letter_middle s x C D E
  have hm3 := mass_letter_last s x C D E
  rw [he] at hm1 hm2 hm3
  linear_combination -anti (domainCurrent s D) (domainCurrent s E) A*hm1 +
    2*anti (domainCurrent s C) (domainCurrent s E) A*hm2 -
    anti (domainCurrent s C) (domainCurrent s D) A*hm3

end YMEYM.DiskCosineContactMass
