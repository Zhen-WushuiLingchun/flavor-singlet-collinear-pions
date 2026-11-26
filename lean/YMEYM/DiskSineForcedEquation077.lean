import YMEYM.DiskSineQuadraticMass077

/-! Forced mass equation for the proposed sine expression. This file compares
the literal all-length source identity with the exact quadratic numerator. -/
set_option autoImplicit false
namespace YMEYM.DiskSineForcedEquation077

open DiskPeriodBG DiskDomainCubic DiskDomainQuadratic DiskDomainSine
open DiskCosineLocal DiskCosineOperators DiskCosineForcing
open DiskCosineEndpointCuts DiskCosineQuartic DiskCosineClosedEquation
open DiskSineCandidate074 DiskSineActualEquation074
open DiskSineContactMass077 DiskSineClosedMass077
open DiskSineSourceForcing077 DiskSineTripleForcing077
open DiskSineQuarticForcing077 DiskSineQuadraticCalculus077
open DiskSineQuadraticMass077
open DiskWordConvolution DiskShufflePrimitive DiskWeightedInsertion
open DiskEndpointOperator DiskInsertionQuadratic DiskInsertionMoments
open DiskContactCuts DiskContactMulticuts DiskCorrectionContactCalculus
open DiskCorrectionInsertionRecursion
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

theorem gradient_higher_split (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    gradient (sp s x) (higherSineContact s x B) A =
      gradient (sp s x) (fun v =>
        higherSineContact s x B v -
        bracketSum (domainCurrent s) (sineContact s x) B v -
        bracketSum (sineContact s x) (domainCurrent s) B v) A +
      bracketSum (gradientCurrent s x) (sineContact s x) B A +
      bracketSum (domainCurrent s)
        (fun C => gradient (sp s x) (sineContact s x C)) B A +
      bracketSum (fun C => gradient (sp s x) (sineContact s x C))
        (domainCurrent s) B A +
      bracketSum (sineContact s x) (gradientCurrent s x) B A := by
  have h1 := gradient_bracket_inner (sp s x)
    (domainCurrent s) (sineContact s x) B A
  have h2 := gradient_bracket_inner (sp s x)
    (sineContact s x) (domainCurrent s) B A
  have h3 : gradient (sp s x) (higherSineContact s x B) A =
      gradient (sp s x) (fun v =>
        higherSineContact s x B v -
        bracketSum (domainCurrent s) (sineContact s x) B v -
        bracketSum (sineContact s x) (domainCurrent s) B v) A +
      gradient (sp s x) (bracketSum (domainCurrent s)
        (sineContact s x) B) A +
      gradient (sp s x) (bracketSum (sineContact s x)
        (domainCurrent s) B) A := by
    unfold gradient
    ring
  rw [h1, h2] at h3
  have hg : (fun C => gradient (sp s x) (domainCurrent s C)) =
      gradientCurrent s x := rfl
  rw [hg] at h3
  linear_combination h3

theorem skew_add_right (f g h : List ℕ → List ℕ → K)
    (B A : List ℕ) :
    skewConvolution f (fun C v => g C v + h C v) B A =
      skewConvolution f g B A + skewConvolution f h B A := by
  unfold skewConvolution
  simp only [convolution_add_right, ← cutSum_add]
  apply cutSum_congr
  intro C D _
  ring

theorem skew_smul_right (c : K) (f g : List ℕ → List ℕ → K)
    (B A : List ℕ) :
    skewConvolution f (fun C v => c * g C v) B A =
      c * skewConvolution f g B A := by
  unfold skewConvolution
  simp only [convolution_smul_right, ← cutSum_smul]
  apply cutSum_congr
  intro C D _
  ring

theorem skew_cosine_split (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    skewConvolution (gradientCurrent s x) (cosineClosed s x) B A =
      -3 * skewConvolution (gradientCurrent s x)
        (edge (gradientCurrent s x) x) B A +
      skewConvolution (gradientCurrent s x) (cosineContact s x) B A := by
  have hc : cosineClosed s x = fun C v =>
      -3 * edge (gradientCurrent s x) x C v + cosineContact s x C v := by
    funext C v
    rfl
  rw [hc, skew_add_right, skew_smul_right]

theorem bracket_sine_split (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    bracketSum (domainCurrent s) (sineClosed s x) B A +
      bracketSum (sineClosed s x) (domainCurrent s) B A =
      bracketSum (domainCurrent s) (edge (correctionCurrent s) x) B A +
      bracketSum (edge (correctionCurrent s) x) (domainCurrent s) B A -
      bracketSum (domainCurrent s)
        (edge (secondGradientCurrent s x) x) B A -
      bracketSum (edge (secondGradientCurrent s x) x)
        (domainCurrent s) B A +
      bracketSum (domainCurrent s)
        (fun C => gradient (sp s x) (sineContact s x C)) B A +
      bracketSum (fun C => gradient (sp s x) (sineContact s x C))
        (domainCurrent s) B A := by
  have hs : sineClosed s x = fun C v =>
      edge (correctionCurrent s) x C v -
      edge (secondGradientCurrent s x) x C v +
      gradient (sp s x) (sineContact s x C) v := by
    funext C v
    rfl
  rw [hs]
  simp only [bracket_add_right, bracket_add_left,
    bracketSum_sub_right, bracketSum_sub_left]
  ring

theorem sine_closed_forced_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : DiskLeadingInsertion.Regular s B) :
    sA s B * sineClosed s x B A =
      cutSum (fun C D => sineQuadraticCandidate s x C D A) B +
      weighted (sp s x) x (fun w => cubPart s (phi s) w B) A +
      weighted (sp s x) x (fun w => quartPart (phi s) w B) A := by
  rw [sine_closed_mass s x B A hr,
    endpoint_numer2_sources s x B A,
    endpoint_quadratic_part s x B A,
    endpoint_gradient2_leading s x B A,
    candidate_quadratic_allcuts s x B A,
    gradient_higher_split s x B A,
    bracket_sine_split s x B A,
    skew_cosine_split s x B A]
  have hs := actual_source_forcing s x B A hr
  unfold tripleForcing at hs
  linear_combination -hs

theorem candidate_quadratic_empty_left (s : ℕ → ℕ → K) (x : ℕ)
    (D A : List ℕ) : sineQuadraticCandidate s x [] D A = 0 := by
  have hf : domainCurrent s [] = fun _ => (0:K) :=
    funext (DiskCosineLinear.domain_empty s)
  have hg : correctionCurrent s [] = fun _ => (0:K) :=
    funext (correction_empty s)
  have hs : sineClosed s x [] = fun _ => (0:K) :=
    funext (fun v => sine_closed_short s x [] v (by simp))
  have hc : cosineClosed s x [] = fun _ => (0:K) :=
    funext (DiskCosineInduction.closed_empty s x)
  have he : edge (domainCurrent s) x [] = fun _ => (0:K) :=
    funext (fun v => endpoint_nil x (fun C => domainCurrent s C v))
  have hz1 : gradient (sp s x) (fun _ : List ℕ => (0:K)) =
      fun _ => 0 := funext (by intro v; simp [gradient])
  have hz2 : gradient2 (sp s x) (fun _ : List ℕ => (0:K)) =
      fun _ => 0 := funext (by intro v; simp [gradient2])
  unfold sineQuadraticCandidate
  simp [hf, hg, hs, hc, he, hz1, hz2, gradient, gradient3,
    convolution_zero_left, convolution_zero_right,
    DiskWordConvolution.commutator]

theorem candidate_quadratic_empty_right (s : ℕ → ℕ → K) (x : ℕ)
    (C A : List ℕ) : sineQuadraticCandidate s x C [] A = 0 := by
  have hf : domainCurrent s [] = fun _ => (0:K) :=
    funext (DiskCosineLinear.domain_empty s)
  have hg : correctionCurrent s [] = fun _ => (0:K) :=
    funext (correction_empty s)
  have hs : sineClosed s x [] = fun _ => (0:K) :=
    funext (fun v => sine_closed_short s x [] v (by simp))
  have hc : cosineClosed s x [] = fun _ => (0:K) :=
    funext (DiskCosineInduction.closed_empty s x)
  have he : edge (domainCurrent s) x [] = fun _ => (0:K) :=
    funext (fun v => endpoint_nil x (fun C => domainCurrent s C v))
  have hz1 : gradient (sp s x) (fun _ : List ℕ => (0:K)) =
      fun _ => 0 := funext (by intro v; simp [gradient])
  have hz2 : gradient2 (sp s x) (fun _ : List ℕ => (0:K)) =
      fun _ => 0 := funext (by intro v; simp [gradient2])
  unfold sineQuadraticCandidate
  simp [hf, hg, hs, hc, he, hz1, hz2, gradient, gradient3,
    convolution_zero_left, convolution_zero_right,
    DiskWordConvolution.commutator]

theorem candidate_quadratic_decomp (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    cutSum (fun C D => sineQuadraticCandidate s x C D A) B =
      ((decomp2 B).map fun p =>
        sineQuadraticCandidate s x p.1 p.2 A).sum := by
  exact cutSum_decomp _ (candidate_quadratic_empty_left s x · A)
    (candidate_quadratic_empty_right s x · A) B

theorem sine_closed_forced (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : DiskLeadingInsertion.Regular s B) :
    sA s B * sineClosed s x B A =
      ((decomp2 B).map fun p =>
        sineQuadraticCandidate s x p.1 p.2 A).sum +
      ((decomp3 B).map fun p =>
        DiskSineSource074.cubicSource s x p.1 p.2.1 p.2.2 A).sum +
      ((decomp4 B).map fun p =>
        DiskSineSource074.quarticSource s x p.1 p.2.1 p.2.2.1 p.2.2.2 A).sum := by
  rw [sine_closed_forced_allcuts s x B A hr,
    candidate_quadratic_decomp,
    DiskSineSource074.weighted_cubic_source,
    DiskSineSource074.weighted_quartic_source]

end YMEYM.DiskSineForcedEquation077
