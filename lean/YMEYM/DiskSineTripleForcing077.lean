import YMEYM.DiskSineSourceGradient077

/-! Global three-cut forcing: the four explicit kernels from the literal
cubic vertex are the actual endpoint/gradient brackets and skew products. -/
set_option autoImplicit false
namespace YMEYM.DiskSineTripleForcing077

open DiskPeriodBG DiskDomainCubic DiskCosineLocal DiskCosineOperators
open DiskCosineForcing DiskCosineEndpointCuts DiskSineCubicThree077
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion
open DiskEndpointOperator DiskInsertionQuadratic DiskInsertionMoments
open DiskContactCuts DiskContactMulticuts DiskLeadingInsertion
open DiskCorrectionContactCalculus
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

def secondGradientCurrent (s : ℕ → ℕ → K) (x : ℕ)
    (C : List ℕ) : List ℕ → K :=
  gradient2 (sp s x) (domainCurrent s C)

theorem secondGradientCurrent_fun (s : ℕ → ℕ → K) (x : ℕ)
    (C : List ℕ) :
    secondGradientCurrent s x C = fun A =>
      (C.map (sp s x)).sum^2 * domainCurrent s C A := by
  funext A
  unfold secondGradientCurrent gradient2 domainCurrent
  by_cases hp : C.Perm A
  · rw [(hp.map (sp s x)).sum_eq]
  · simp only [phi_zero_of_not_perm s hp, mul_zero]

def skewConvolution (f g : List ℕ → List ℕ → K)
    (B A : List ℕ) : K :=
  cutSum (fun C D => convolution (f C) (g D) A -
    convolution (f D) (g C) A) B

theorem g2_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    bracketSum (edge (gradientCurrent s x) x) (gradientCurrent s x) B A +
      bracketSum (gradientCurrent s x) (edge (gradientCurrent s x) x) B A =
      triSum (fun C D E => g2Kernel s x C D E A) B := by
  rw [bracket_edge_left, bracket_edge_right, ← triSum_add]
  apply triSum_congr
  intro C D E _
  simp only [gradientCurrent_fun, commutator_smul_left,
    commutator_smul_right]
  unfold g2Kernel
  ring

theorem g3_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    bracketSum (edge (domainCurrent s) x) (secondGradientCurrent s x) B A +
      bracketSum (secondGradientCurrent s x) (edge (domainCurrent s) x) B A =
      triSum (fun C D E => g3Kernel s x C D E A) B := by
  rw [bracket_edge_left, bracket_edge_right, ← triSum_add]
  apply triSum_congr
  intro C D E _
  simp only [secondGradientCurrent_fun, commutator_smul_left,
    commutator_smul_right]
  unfold g3Kernel
  ring

theorem t1_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    skewConvolution (gradientCurrent s x)
      (edge (gradientCurrent s x) x) B A =
      triSum (fun C D E => t1Kernel s x C D E A) B := by
  unfold skewConvolution
  rw [cutSum_sub,
    convolution_edge_right, convolution_edge_left]
  simp only [gradientCurrent_fun, convolution_smul_left,
    convolution_smul_right, ← triSum_sub]
  apply triSum_congr
  intro C D E _
  unfold t1Kernel anti
  ring

theorem t2_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    skewConvolution (secondGradientCurrent s x)
      (edge (domainCurrent s) x) B A =
      triSum (fun C D E => t2Kernel s x C D E A) B := by
  unfold skewConvolution
  rw [cutSum_sub,
    convolution_edge_right, convolution_edge_left]
  simp only [secondGradientCurrent_fun, convolution_smul_left,
    ← triSum_sub]
  apply triSum_congr
  intro C D E _
  unfold t2Kernel
  ring

def tripleForcing (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) : K :=
  -2 * (bracketSum (edge (gradientCurrent s x) x)
      (gradientCurrent s x) B A +
    bracketSum (gradientCurrent s x)
      (edge (gradientCurrent s x) x) B A) -
  (bracketSum (edge (domainCurrent s) x)
      (secondGradientCurrent s x) B A +
    bracketSum (secondGradientCurrent s x)
      (edge (domainCurrent s) x) B A) +
  3 * skewConvolution (gradientCurrent s x)
    (edge (gradientCurrent s x) x) B A +
  3 * skewConvolution (secondGradientCurrent s x)
    (edge (domainCurrent s) x) B A

theorem triple_forcing_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    tripleForcing s x B A =
      triSum (fun C D E =>
        -2 * g2Kernel s x C D E A - g3Kernel s x C D E A +
        3 * t1Kernel s x C D E A + 3 * t2Kernel s x C D E A) B := by
  unfold tripleForcing
  rw [g2_allcuts, g3_allcuts, t1_allcuts, t2_allcuts]
  simp only [← triSum_smul, ← triSum_add, ← triSum_sub]

end YMEYM.DiskSineTripleForcing077
