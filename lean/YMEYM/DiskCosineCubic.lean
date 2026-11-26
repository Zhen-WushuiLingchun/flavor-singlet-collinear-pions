import YMEYM.DiskCosineQuartic

/-! Actual three-block momentum coefficients for the cosine induction. -/
set_option autoImplicit false
namespace YMEYM.DiskCosineCubic
open DiskPeriodBG DiskDomainCubic DiskDomainQuadratic DiskCosineLocal DiskCosineQuartic
open DiskCosineOperators DiskCosineContactMass DiskCosineLinear DiskCosineCutAlgebra
open DiskEndpointOperator DiskWeightedInsertion DiskWordConvolution DiskInsertionQuadratic
open DiskContactCuts DiskContactMulticuts DiskCorrectionContactCalculus CayleyRowIdentity
variable {K : Type*} [Field K]

def cubicKernel (s : ℕ → ℕ → K) (x : ℕ) (C D E A : List ℕ) : K :=
  letter x C*(2*(E.map (sp s x)).sum-(D.map (sp s x)).sum-kdot s D E)*
    anti (domainCurrent s D) (domainCurrent s E) A +
  letter x D*(2*kdot s C E-(C.map (sp s x)).sum-(E.map (sp s x)).sum)*
    anti (domainCurrent s C) (domainCurrent s E) A +
  letter x E*(2*(C.map (sp s x)).sum-(D.map (sp s x)).sum-kdot s C D)*
    anti (domainCurrent s C) (domainCurrent s D) A

theorem cubicKernel_actual (s : ℕ → ℕ → K) (x : ℕ) (C D E A : List ℕ) :
    cubicDomainBoundary s x C D E A = cubicKernel s x C D E A := by
  unfold cubicDomainBoundary tripleBoundary cubicKernel anti
  simp only [actual_singleton]
  by_cases hC : C=[x] <;> by_cases hD : D=[x] <;> by_cases hE : E=[x]
  all_goals simp only [hC,hD,hE,letter,ite_true,if_false,one_mul,zero_mul,add_zero,
    zero_add,kdot_singleton_right]
  all_goals simp only [kdot,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  all_goals ring

def contactCrossKernel (s : ℕ → ℕ → K) (x : ℕ) (C D E A : List ℕ) : K :=
  2*letter x D*(kdot s C E+(C.map (sp s x)).sum+(E.map (sp s x)).sum)*
    anti (domainCurrent s C) (domainCurrent s E) A -
  letter x E*(kdot s C D+(C.map (sp s x)).sum+(D.map (sp s x)).sum)*
    anti (domainCurrent s C) (domainCurrent s D) A -
  letter x C*(kdot s D E+(D.map (sp s x)).sum+(E.map (sp s x)).sum)*
    anti (domainCurrent s D) (domainCurrent s E) A

theorem contact_mass_split (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : DiskLeadingInsertion.Regular s B) :
    sA s B*cosineContact s x B A = higherContact (domainCurrent s) x B A +
      triSum (fun C D E => contactCrossKernel s x C D E A) B := by
  rw [contact_mass s x B A hr]
  unfold higherContact
  rw [← triSum_add]
  congr 1
  funext C D E
  unfold contactMassPair contactCrossKernel
  ring

end YMEYM.DiskCosineCubic
