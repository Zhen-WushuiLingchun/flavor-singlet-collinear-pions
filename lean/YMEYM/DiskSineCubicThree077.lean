import YMEYM.DiskSineQuarticAssembly077

/-! Exact three-slot forcing left after transporting the actual cubic vertex.
The five terms match the moment and product terms in 072, with all ordered
convolutions retained. -/
set_option autoImplicit false
namespace YMEYM.DiskSineCubicThree077

open DiskPeriodBG DiskDomainCubic DiskCosineLocal DiskCosineOperators
open DiskSineCubicVertex077 DiskSineCubicTransport077
open DiskWeightedInsertion DiskShufflePrimitive DiskWordConvolution
open DiskEndpointOperator DiskCosineEndpointCuts DiskContactCuts
open DiskContactForcing DiskContactTransport DiskLeadingInsertion
open DiskCosineContactMass DiskContactMulticuts
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

def weightedThreeKernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : K :=
  letter x C * weightedExtra0 (kdot s C E)
    (kdot s C D + kdot s D E) (D.map (sp s x)).sum
    (E.map (sp s x)).sum (domainCurrent s D) (domainCurrent s E) A +
  letter x D * weightedExtra1 (kdot s C E)
    (kdot s C D + kdot s D E) (C.map (sp s x)).sum
    (E.map (sp s x)).sum (domainCurrent s C) (domainCurrent s E) A +
  letter x E * weightedExtra2 (kdot s C E)
    (kdot s C D + kdot s D E) (C.map (sp s x)).sum
    (D.map (sp s x)).sum (domainCurrent s C) (domainCurrent s D) A

def scaledCross (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : K :=
  -letter x C * ((D.map (sp s x)).sum + (E.map (sp s x)).sum) *
    (kdot s D E + (D.map (sp s x)).sum + (E.map (sp s x)).sum) *
      convolution (domainCurrent s E) (domainCurrent s D) A +
  letter x D * ((C.map (sp s x)).sum + (E.map (sp s x)).sum) *
    (kdot s C E + (C.map (sp s x)).sum + (E.map (sp s x)).sum) *
      anti (domainCurrent s C) (domainCurrent s E) A -
  letter x E * ((C.map (sp s x)).sum + (D.map (sp s x)).sum) *
    (kdot s C D + (C.map (sp s x)).sum + (D.map (sp s x)).sum) *
      convolution (domainCurrent s C) (domainCurrent s D) A

def g2Kernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : K :=
  -letter x C * (D.map (sp s x)).sum * (E.map (sp s x)).sum *
    commutator (domainCurrent s D) (domainCurrent s E) A +
  letter x E * (C.map (sp s x)).sum * (D.map (sp s x)).sum *
    commutator (domainCurrent s C) (domainCurrent s D) A

def g3Kernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : K :=
  -letter x C * (E.map (sp s x)).sum^2 *
    commutator (domainCurrent s D) (domainCurrent s E) A +
  letter x D * ((E.map (sp s x)).sum^2 - (C.map (sp s x)).sum^2) *
    commutator (domainCurrent s C) (domainCurrent s E) A +
  letter x E * (C.map (sp s x)).sum^2 *
    commutator (domainCurrent s C) (domainCurrent s D) A

def t1Kernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : K :=
  letter x C * (D.map (sp s x)).sum * (E.map (sp s x)).sum *
    convolution (domainCurrent s E) (domainCurrent s D) A -
  letter x D * (C.map (sp s x)).sum * (E.map (sp s x)).sum *
    anti (domainCurrent s C) (domainCurrent s E) A +
  letter x E * (C.map (sp s x)).sum * (D.map (sp s x)).sum *
    convolution (domainCurrent s C) (domainCurrent s D) A

def t2Kernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : K :=
  letter x C * (E.map (sp s x)).sum^2 *
    convolution (domainCurrent s E) (domainCurrent s D) A -
  letter x D * ((C.map (sp s x)).sum^2 *
    convolution (domainCurrent s C) (domainCurrent s E) A +
    (E.map (sp s x)).sum^2 *
    convolution (domainCurrent s E) (domainCurrent s C) A) +
  letter x E * (C.map (sp s x)).sum^2 *
    convolution (domainCurrent s C) (domainCurrent s D) A

theorem three_local_identity (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) :
    weightedThreeKernel s x C D E A =
      scaledCross s x C D E A - 2 * g2Kernel s x C D E A -
      g3Kernel s x C D E A + 3 * t1Kernel s x C D E A +
      3 * t2Kernel s x C D E A := by
  unfold weightedThreeKernel scaledCross g2Kernel g3Kernel t1Kernel t2Kernel
  unfold weightedExtra0 weightedExtra1 weightedExtra2
  unfold anti DiskWordConvolution.commutator
  have hkl (U : List ℕ) : kdot s [x] U = (U.map (sp s x)).sum := by
    rw [DiskDomainCubic.kdot_comm s [x] U, kdot_singleton_right]
  by_cases hC : C = [x] <;> by_cases hD : D = [x] <;>
    by_cases hE : E = [x]
  all_goals try simp only [hC, hD, hE, letter, ite_true, if_false,
    one_mul, zero_mul, add_zero, zero_add, kdot_singleton_right, hkl]
  all_goals try simp only [List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  all_goals ring

theorem cubic_weighted_part_expanded (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    cubicWeightedPart s x B A =
      triSum (fun C D E =>
        scaledCross s x C D E A - 2 * g2Kernel s x C D E A -
        g3Kernel s x C D E A + 3 * t1Kernel s x C D E A +
        3 * t2Kernel s x C D E A) B := by
  unfold cubicWeightedPart
  apply triSum_congr
  intro C D E _
  exact three_local_identity s x C D E A

end YMEYM.DiskSineCubicThree077
