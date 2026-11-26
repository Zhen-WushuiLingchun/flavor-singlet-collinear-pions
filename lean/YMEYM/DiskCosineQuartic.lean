import YMEYM.DiskCosineCutAlgebra

/-! Four-block assembly of the universal cosine contact. -/
set_option autoImplicit false
namespace YMEYM.DiskCosineQuartic
open DiskShufflePrimitive DiskWordConvolution DiskCosineLocal DiskCosineCutAlgebra
open DiskContactCuts DiskContactMulticuts DiskInsertionQuadratic DiskEndpointOperator
open DiskCorrectionContactCalculus CayleyRowIdentity
variable {K : Type*} [Field K]

theorem bracketSum_cut (f g : List ℕ → List ℕ → K) (B A : List ℕ) :
    bracketSum f g B A = cutSum (fun C D => DiskWordConvolution.commutator (f C) (g D) A) B := rfl

theorem bracketSum_fun (f g : List ℕ → List ℕ → K) (B : List ℕ) :
    bracketSum f g B = fun A => cutSum (fun C D => DiskWordConvolution.commutator (f C) (g D) A) B := rfl

theorem quadSum_add (F G : List ℕ → List ℕ → List ℕ → List ℕ → K) (B : List ℕ) :
    quadSum (fun C D E H => F C D E H+G C D E H) B = quadSum F B+quadSum G B := by
  simp only [quadSum,triSum_add,cutSum_add]

theorem quadSum_sub (F G : List ℕ → List ℕ → List ℕ → List ℕ → K) (B : List ℕ) :
    quadSum (fun C D E H => F C D E H-G C D E H) B = quadSum F B-quadSum G B := by
  simp only [quadSum,triSum_sub,cutSum_sub]

theorem cutSum_tri_first (F : List ℕ → List ℕ → List ℕ → List ℕ → K) (B : List ℕ) :
    cutSum (fun CDE H => triSum (fun C D E => F C D E H) CDE) B = quadSum F B := by
  unfold triSum quadSum
  rw [cutSum_assoc]
  simp only [cutSum_assoc]
  rfl

def contact (f : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  triSum (fun C D E =>
    2*letter x D*anti (f C) (f E) A - letter x E*anti (f C) (f D) A -
      letter x C*anti (f D) (f E) A) B

def higherContact (f : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  triSum (fun C D E =>
    2*letter x D*(anti (bracketSum f f C) (f E) A+anti (f C) (bracketSum f f E) A) -
    letter x E*(anti (bracketSum f f C) (f D) A+anti (f C) (bracketSum f f D) A) -
    letter x C*(anti (bracketSum f f D) (f E) A+anti (f D) (bracketSum f f E) A)) B

theorem higherContact_expanded (f : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) :
    higherContact f x B A =
      quadSum (fun C D E H => 2*letter x E*anti (DiskWordConvolution.commutator (f C) (f D)) (f H) A) B +
      quadSum (fun C D E H => 2*letter x D*anti (f C) (DiskWordConvolution.commutator (f E) (f H)) A) B -
      (quadSum (fun C D E H => letter x H*anti (DiskWordConvolution.commutator (f C) (f D)) (f E) A) B +
      quadSum (fun C D E H => letter x H*anti (f C) (DiskWordConvolution.commutator (f D) (f E)) A) B) -
      (quadSum (fun C D E H => letter x C*anti (DiskWordConvolution.commutator (f D) (f E)) (f H) A) B +
      quadSum (fun C D E H => letter x C*anti (f D) (DiskWordConvolution.commutator (f E) (f H)) A) B) := by
  unfold higherContact
  simp only [bracketSum_fun,anti_cutSum_left,anti_cutSum_right,mul_add,
    triSum_sub,triSum_add,← cutSum_smul]
  rw [triSum_cut_first,triSum_cut_last,triSum_cut_first,triSum_cut_middle,
    triSum_cut_middle,triSum_cut_last]

theorem bracket_contact_right (f : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) :
    bracketSum f (contact f x) B A =
      quadSum (fun C D E H => 2*letter x E*DiskWordConvolution.commutator (f C) (anti (f D) (f H)) A -
        letter x H*DiskWordConvolution.commutator (f C) (anti (f D) (f E)) A -
        letter x D*DiskWordConvolution.commutator (f C) (anti (f E) (f H)) A) B := by
  unfold contact
  simp only [bracketSum_cut,commutator_triSum_right,
    commutator_sub_right,commutator_smul_right]
  rfl

theorem bracket_contact_left (f : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) :
    bracketSum (contact f x) f B A =
      quadSum (fun C D E H => 2*letter x D*DiskWordConvolution.commutator (anti (f C) (f E)) (f H) A -
        letter x E*DiskWordConvolution.commutator (anti (f C) (f D)) (f H) A -
        letter x C*DiskWordConvolution.commutator (anti (f D) (f E)) (f H) A) B := by
  unfold contact
  simp only [bracketSum_cut,commutator_triSum_left,
    commutator_sub_left,commutator_smul_left]
  exact cutSum_tri_first _ B

def quarticContactKernel (f : List ℕ → List ℕ → K) (x : ℕ) (C D E H A : List ℕ) : K :=
  letter x C*(-anti (f D) (DiskWordConvolution.commutator (f E) (f H)) A -
    anti (DiskWordConvolution.commutator (f D) (f E)) (f H) A +
    DiskWordConvolution.commutator (anti (f D) (f E)) (f H) A) +
  letter x D*(2*anti (f C) (DiskWordConvolution.commutator (f E) (f H)) A +
    DiskWordConvolution.commutator (f C) (anti (f E) (f H)) A -
    2*DiskWordConvolution.commutator (anti (f C) (f E)) (f H) A) +
  letter x E*(2*anti (DiskWordConvolution.commutator (f C) (f D)) (f H) A -
    2*DiskWordConvolution.commutator (f C) (anti (f D) (f H)) A +
    DiskWordConvolution.commutator (anti (f C) (f D)) (f H) A) +
  letter x H*(-anti (f C) (DiskWordConvolution.commutator (f D) (f E)) A -
    anti (DiskWordConvolution.commutator (f C) (f D)) (f E) A +
    DiskWordConvolution.commutator (f C) (anti (f D) (f E)) A)

theorem higherContact_identity (f : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) :
    higherContact f x B A - bracketSum f (contact f x) B A -
      bracketSum (contact f x) f B A =
      quadSum (fun C D E H => quarticContactKernel f x C D E H A) B := by
  rw [higherContact_expanded,bracket_contact_right,bracket_contact_left]
  simp only [← quadSum_add,← quadSum_sub]
  congr 1
  funext C D E H
  unfold quarticContactKernel
  ring

open DiskPeriodBG DiskLeadingDuality DiskInsertionMass DiskDomainCubic DiskDomainQuartic
open DiskCosineLinear DiskCosineOperators

theorem actual_singleton (s : ℕ → ℕ → K) (x : ℕ) (C : List ℕ) :
    (phi s [x] C).1 = letter x C := by
  rw [phi_fst_transpose,current_singleton]

theorem quarticKernel_actual (s : ℕ → ℕ → K) (x : ℕ) (C D E H A : List ℕ) :
    quarticContactKernel (domainCurrent s) x C D E H A =
      quarticDomainBoundary s x C D E H A := by
  unfold quarticContactKernel
  rw [quartic_first,quartic_second,quartic_third,quartic_last]
  simp only [quarticDomainBoundary,actual_singleton,tripleProduct,triple]

theorem quartic_boundary_allcuts (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) :
    quadSum (fun C D E H => quarticDomainBoundary s x C D E H A) B =
      ((decomp4 B).map fun p => quarticDomainBoundary s x p.1 p.2.1 p.2.2.1 p.2.2.2 A).sum := by
  have hn : domainCurrent s [] = (fun _ => (0:K)) := funext (domain_empty s)
  have hz1 (f : List ℕ → K) : convolution (fun _ => (0:K)) f = (fun _ => 0) :=
    funext (convolution_zero_left f)
  have hz2 (f : List ℕ → K) : convolution f (fun _ => (0:K)) = (fun _ => 0) :=
    funext (convolution_zero_right f)
  apply quadSum_decomp
  all_goals intro U V W
  all_goals simp [quarticDomainBoundary,actual_singleton,letter,triple,hn,
    hz1,hz2]

theorem actual_higherContact_identity (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) :
    higherContact (domainCurrent s) x B A -
      bracketSum (domainCurrent s) (cosineContact s x) B A -
      bracketSum (cosineContact s x) (domainCurrent s) B A =
      ((decomp4 B).map fun p => quarticDomainBoundary s x p.1 p.2.1 p.2.2.1 p.2.2.2 A).sum := by
  change higherContact (domainCurrent s) x B A -
      bracketSum (domainCurrent s) (contact (domainCurrent s) x) B A -
      bracketSum (contact (domainCurrent s) x) (domainCurrent s) B A = _
  rw [higherContact_identity]
  simp_rw [quarticKernel_actual]
  exact quartic_boundary_allcuts s x B A

end YMEYM.DiskCosineQuartic
