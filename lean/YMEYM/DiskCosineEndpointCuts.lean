import YMEYM.DiskCosineCubic

/-! Exact three-block expansions of endpoint forcing. -/
set_option autoImplicit false
namespace YMEYM.DiskCosineEndpointCuts
open DiskShufflePrimitive DiskWordConvolution DiskCosineLocal DiskCosineCutAlgebra
open DiskContactCuts DiskContactMulticuts DiskInsertionQuadratic DiskEndpointOperator
open DiskCorrectionContactCalculus DiskCosineQuartic CayleyRowIdentity
variable {K : Type*} [Field K]

def edge (f : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  endpoint x (fun C => f C A) B

theorem edge_fun (f : List ℕ → List ℕ → K) (x : ℕ) (B : List ℕ) :
    edge f x B = fun A => cutSum (fun C D => letter x D*f C A-letter x C*f D A) B := by
  funext A
  unfold edge endpoint convolution
  rw [← cutSum_sub]
  congr 1
  funext C D
  ring

theorem bracket_edge_right (f g : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) :
    bracketSum f (edge g x) B A = triSum (fun C D E =>
      letter x E*DiskWordConvolution.commutator (f C) (g D) A -
      letter x D*DiskWordConvolution.commutator (f C) (g E) A) B := by
  simp only [bracketSum_cut,edge_fun,commutator_cutSum_right,
    commutator_sub_right,commutator_smul_right]
  rfl

theorem bracket_edge_left (f g : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) :
    bracketSum (edge f x) g B A = triSum (fun C D E =>
      letter x D*DiskWordConvolution.commutator (f C) (g E) A -
      letter x C*DiskWordConvolution.commutator (f D) (g E) A) B := by
  simp only [bracketSum_cut,edge_fun,commutator_cutSum_left,
    commutator_sub_left,commutator_smul_left]
  exact cutSum_assoc _ B

theorem convolution_edge_right (f g : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) :
    cutSum (fun C D => convolution (f C) (edge g x D) A) B =
      triSum (fun C D E => letter x E*convolution (f C) (g D) A -
        letter x D*convolution (f C) (g E) A) B := by
  simp only [edge_fun,convolution_cutSum_right,convolution_sub_right,convolution_smul_right]
  rfl

theorem convolution_edge_left (f g : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) :
    cutSum (fun C D => convolution (g D) (edge f x C) A) B =
      triSum (fun C D E => letter x D*convolution (g E) (f C) A -
        letter x C*convolution (g E) (f D) A) B := by
  simp only [edge_fun,convolution_cutSum_right,convolution_sub_right,convolution_smul_right]
  exact cutSum_assoc _ B

end YMEYM.DiskCosineEndpointCuts
