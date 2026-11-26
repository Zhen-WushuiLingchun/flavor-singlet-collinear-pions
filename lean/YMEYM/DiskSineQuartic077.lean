import YMEYM.DiskSineContactMass077

/-! The four-block remainder of the sine contact, before matching it to the
literal weighted quartic vertex.  The ordered products are retained, including
the reversed `E,D` product in the first-slot kernel. -/
set_option autoImplicit false
namespace YMEYM.DiskSineQuartic077

open DiskPeriodBG DiskDomainCubic DiskCosineLocal DiskCosineQuartic
open DiskSineCandidate074 DiskSineContactMass077
open DiskShufflePrimitive DiskWordConvolution DiskContactCuts DiskContactMulticuts
open DiskCosineCutAlgebra DiskInsertionQuadratic DiskEndpointOperator
open CayleyRowIdentity CayleyShuffleSplits
open DiskCorrectionContactCalculus

variable {K : Type*} [Field K]

def contact (f : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  triSum (fun C D E =>
    letter x D * anti (f C) (f E) A -
    letter x E * convolution (f C) (f D) A -
    letter x C * convolution (f E) (f D) A) B

def higher (f : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  triSum (fun C D E =>
    letter x D *
      (anti (bracketSum f f C) (f E) A +
       anti (f C) (bracketSum f f E) A) -
    letter x E *
      (convolution (bracketSum f f C) (f D) A +
       convolution (f C) (bracketSum f f D) A) -
    letter x C *
      (convolution (bracketSum f f E) (f D) A +
       convolution (f E) (bracketSum f f D) A)) B

theorem higher_expanded (f : List ℕ → List ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    higher f x B A =
      quadSum (fun C D E H => letter x E *
        anti (commutator (f C) (f D)) (f H) A) B +
      quadSum (fun C D E H => letter x D *
        anti (f C) (commutator (f E) (f H)) A) B -
      (quadSum (fun C D E H => letter x H *
        convolution (commutator (f C) (f D)) (f E) A) B +
       quadSum (fun C D E H => letter x H *
        convolution (f C) (commutator (f D) (f E)) A) B) -
      (quadSum (fun C D E H => letter x C *
        convolution (commutator (f E) (f H)) (f D) A) B +
       quadSum (fun C D E H => letter x C *
        convolution (f H) (commutator (f D) (f E)) A) B) := by
  unfold higher
  simp only [bracketSum_fun, anti_cutSum_left, anti_cutSum_right,
    convolution_cutSum_left, convolution_cutSum_right, mul_add,
    triSum_sub, triSum_add, ← cutSum_smul]
  rw [triSum_cut_first, triSum_cut_last,
    triSum_cut_first, triSum_cut_middle,
    triSum_cut_middle, triSum_cut_last]

theorem bracket_contact_right (f : List ℕ → List ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    bracketSum f (contact f x) B A =
      quadSum (fun C D E H =>
        letter x E * commutator (f C) (anti (f D) (f H)) A -
        letter x H * commutator (f C) (convolution (f D) (f E)) A -
        letter x D * commutator (f C) (convolution (f H) (f E)) A) B := by
  unfold contact
  simp only [bracketSum_cut, commutator_triSum_right,
    commutator_sub_right, commutator_smul_right]
  rfl

theorem bracket_contact_left (f : List ℕ → List ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    bracketSum (contact f x) f B A =
      quadSum (fun C D E H =>
        letter x D * commutator (anti (f C) (f E)) (f H) A -
        letter x E * commutator (convolution (f C) (f D)) (f H) A -
        letter x C * commutator (convolution (f E) (f D)) (f H) A) B := by
  unfold contact
  simp only [bracketSum_cut, commutator_triSum_left,
    commutator_sub_left, commutator_smul_left]
  exact cutSum_tri_first _ B

def quarticKernel (f : List ℕ → List ℕ → K) (x : ℕ)
    (C D E H A : List ℕ) : K :=
  letter x C *
    (-convolution (f H) (commutator (f D) (f E)) A -
      convolution (commutator (f E) (f H)) (f D) A +
      commutator (convolution (f E) (f D)) (f H) A) +
  letter x D *
    (anti (f C) (commutator (f E) (f H)) A +
      commutator (f C) (convolution (f H) (f E)) A -
      commutator (anti (f C) (f E)) (f H) A) +
  letter x E *
    (anti (commutator (f C) (f D)) (f H) A -
      commutator (f C) (anti (f D) (f H)) A +
      commutator (convolution (f C) (f D)) (f H) A) +
  letter x H *
    (-convolution (commutator (f C) (f D)) (f E) A -
      convolution (f C) (commutator (f D) (f E)) A +
      commutator (f C) (convolution (f D) (f E)) A)

theorem higher_remainder (f : List ℕ → List ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    higher f x B A - bracketSum f (contact f x) B A -
      bracketSum (contact f x) f B A =
      quadSum (fun C D E H => quarticKernel f x C D E H A) B := by
  rw [higher_expanded, bracket_contact_right, bracket_contact_left]
  simp only [← quadSum_add, ← quadSum_sub]
  congr 1
  funext C D E H
  unfold quarticKernel
  ring

theorem actual_higher_remainder (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    higherSineContact s x B A -
      bracketSum (domainCurrent s) (sineContact s x) B A -
      bracketSum (sineContact s x) (domainCurrent s) B A =
      quadSum (fun C D E H =>
        quarticKernel (domainCurrent s) x C D E H A) B := by
  change higher (domainCurrent s) x B A -
      bracketSum (domainCurrent s) (contact (domainCurrent s) x) B A -
      bracketSum (contact (domainCurrent s) x) (domainCurrent s) B A = _
  exact higher_remainder (domainCurrent s) x B A

end YMEYM.DiskSineQuartic077
