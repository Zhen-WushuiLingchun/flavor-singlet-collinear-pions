import YMEYM.DiskCosineEndpointCuts

/-! The actual cubic source and weighted quadratic forcing agree with the contact mass. -/
set_option autoImplicit false
namespace YMEYM.DiskCosineForcing
open DiskPeriodBG DiskDomainCubic DiskCosineCubic DiskCosineOperators DiskCosineLinear
open DiskCosineEndpointCuts DiskCosineLocal DiskCosineQuartic
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion DiskEndpointOperator DiskInsertionQuadratic
open DiskContactCuts DiskContactMulticuts DiskCorrectionContactCalculus CayleyRowIdentity
variable {K : Type*} [Field K]

def gradientCurrent (s : ℕ → ℕ → K) (x : ℕ) (C : List ℕ) : List ℕ → K :=
  gradient (sp s x) (domainCurrent s C)

def gradientCross (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  bracketSum (gradientCurrent s x) (edge (domainCurrent s) x) B A +
  bracketSum (edge (domainCurrent s) x) (gradientCurrent s x) B A

def quadraticCross (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  cutSum (fun C D => convolution (gradientCurrent s x C) (edge (domainCurrent s) x D) A -
    convolution (gradientCurrent s x D) (edge (domainCurrent s) x C) A) B

def gradientKernel (s : ℕ → ℕ → K) (x : ℕ) (C D E A : List ℕ) : K :=
  letter x E*(C.map (sp s x)).sum*DiskWordConvolution.commutator (domainCurrent s C) (domainCurrent s D) A +
  letter x D*((E.map (sp s x)).sum-(C.map (sp s x)).sum)*
    DiskWordConvolution.commutator (domainCurrent s C) (domainCurrent s E) A -
  letter x C*(E.map (sp s x)).sum*DiskWordConvolution.commutator (domainCurrent s D) (domainCurrent s E) A

def quadraticKernel (s : ℕ → ℕ → K) (x : ℕ) (C D E A : List ℕ) : K :=
  letter x E*(C.map (sp s x)).sum*convolution (domainCurrent s C) (domainCurrent s D) A -
  letter x D*((C.map (sp s x)).sum*convolution (domainCurrent s C) (domainCurrent s E) A +
    (E.map (sp s x)).sum*convolution (domainCurrent s E) (domainCurrent s C) A) +
  letter x C*(E.map (sp s x)).sum*convolution (domainCurrent s E) (domainCurrent s D) A

theorem gradientCurrent_fun (s : ℕ → ℕ → K) (x : ℕ) (C : List ℕ) :
    gradientCurrent s x C = fun A => (C.map (sp s x)).sum*domainCurrent s C A :=
  funext (gradient_domain s x C)

theorem gradientCross_expanded (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) :
    gradientCross s x B A = triSum (fun C D E => gradientKernel s x C D E A) B := by
  unfold gradientCross
  rw [bracket_edge_right,bracket_edge_left]
  simp only [gradientCurrent_fun,commutator_smul_left,commutator_smul_right,← triSum_add]
  congr 1
  funext C D E
  unfold gradientKernel
  ring

theorem quadraticCross_expanded (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) :
    quadraticCross s x B A = triSum (fun C D E => quadraticKernel s x C D E A) B := by
  unfold quadraticCross
  rw [cutSum_sub,convolution_edge_right,convolution_edge_left]
  simp only [gradientCurrent_fun,convolution_smul_left,← triSum_sub]
  congr 1
  funext C D E
  unfold quadraticKernel
  ring

theorem cubic_forcing_local (s : ℕ → ℕ → K) (x : ℕ) (C D E A : List ℕ) :
    contactCrossKernel s x C D E A-3*gradientKernel s x C D E A =
      cubicDomainBoundary s x C D E A-6*quadraticKernel s x C D E A := by
  rw [cubicKernel_actual]
  unfold contactCrossKernel gradientKernel quadraticKernel cubicKernel
  unfold anti DiskWordConvolution.commutator
  ring

theorem cubic_boundary_allcuts (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) :
    triSum (fun C D E => cubicDomainBoundary s x C D E A) B =
      ((decomp3 B).map fun p => cubicDomainBoundary s x p.1 p.2.1 p.2.2 A).sum := by
  have hn : domainCurrent s [] = (fun _ => (0:K)) := funext (domain_empty s)
  apply triSum_decomp
  all_goals intro U V
  all_goals simp [cubicKernel_actual,cubicKernel,anti,hn,letter,
    convolution_zero_left,convolution_zero_right]

theorem cubic_forcing (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) :
    triSum (fun C D E => contactCrossKernel s x C D E A) B-3*gradientCross s x B A =
      ((decomp3 B).map fun p => cubicDomainBoundary s x p.1 p.2.1 p.2.2 A).sum-
      6*quadraticCross s x B A := by
  rw [gradientCross_expanded,quadraticCross_expanded,← cubic_boundary_allcuts s x B A,
    ← triSum_smul,← triSum_sub,← triSum_smul,← triSum_sub]
  congr 1
  funext C D E
  exact cubic_forcing_local s x C D E A

end YMEYM.DiskCosineForcing
