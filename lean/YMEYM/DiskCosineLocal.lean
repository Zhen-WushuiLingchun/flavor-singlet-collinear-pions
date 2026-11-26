import YMEYM.DiskDomainQuartic

/-! Local three/four-block polynomial identities for the proposed cosine solution.
These are universal convolution identities, not a hypothesis asserting monodromy. -/
set_option autoImplicit false
namespace YMEYM.DiskCosineLocal
open DiskShufflePrimitive DiskWordConvolution
variable {K : Type*} [CommRing K]

def anti (f g : List ℕ → K) (A : List ℕ) : K :=
  convolution f g A + convolution g f A

def tripleProduct (f g h : List ℕ → K) (A : List ℕ) : K :=
  convolution f (convolution g h) A

theorem cubic_first (a b k : K) (f g : List ℕ → K) (A : List ℕ) :
    (2*b-a-k)*anti f g A - 6*b*convolution g f A =
      3*b*DiskWordConvolution.commutator f g A - (k+a+b)*anti f g A := by
  unfold anti DiskWordConvolution.commutator
  ring

theorem cubic_middle (a b k : K) (f g : List ℕ → K) (A : List ℕ) :
    (2*k-a-b)*anti f g A + 6*a*convolution f g A + 6*b*convolution g f A =
      3*(a-b)*DiskWordConvolution.commutator f g A + 2*(k+a+b)*anti f g A := by
  unfold anti DiskWordConvolution.commutator
  ring

theorem cubic_last (a b k : K) (f g : List ℕ → K) (A : List ℕ) :
    (2*a-b-k)*anti f g A - 6*a*convolution f g A =
      -3*a*DiskWordConvolution.commutator f g A - (k+a+b)*anti f g A := by
  unfold anti DiskWordConvolution.commutator
  ring

theorem quartic_first (f g h : List ℕ → K) (A : List ℕ) :
    -anti f (DiskWordConvolution.commutator g h) A -
      anti (DiskWordConvolution.commutator f g) h A +
      DiskWordConvolution.commutator (anti f g) h A =
    tripleProduct f h g A - tripleProduct f g h A + 2*tripleProduct g f h A -
      2*tripleProduct h f g A - tripleProduct g h f A + tripleProduct h g f A := by
  unfold anti DiskWordConvolution.commutator tripleProduct
  simp only [convolution_add_left,convolution_add_right,convolution_sub_left,
    convolution_sub_right,convolution_assoc]
  ring

theorem quartic_second (f g h : List ℕ → K) (A : List ℕ) :
    2*anti f (DiskWordConvolution.commutator g h) A +
      DiskWordConvolution.commutator f (anti g h) A -
      2*DiskWordConvolution.commutator (anti f g) h A =
    -tripleProduct f h g A + tripleProduct f g h A - 2*tripleProduct g f h A +
      2*tripleProduct h f g A + tripleProduct g h f A - tripleProduct h g f A := by
  unfold anti DiskWordConvolution.commutator tripleProduct
  simp only [convolution_add_left,convolution_add_right,convolution_sub_left,
    convolution_sub_right,convolution_assoc]
  ring

theorem quartic_third (f g h : List ℕ → K) (A : List ℕ) :
    2*anti (DiskWordConvolution.commutator f g) h A -
      2*DiskWordConvolution.commutator f (anti g h) A +
      DiskWordConvolution.commutator (anti f g) h A =
    tripleProduct f g h A - 2*tripleProduct f h g A - tripleProduct g f h A +
      2*tripleProduct g h f A + tripleProduct h f g A - tripleProduct h g f A := by
  unfold anti DiskWordConvolution.commutator tripleProduct
  simp only [convolution_add_left,convolution_add_right,convolution_sub_left,
    convolution_sub_right,convolution_assoc]
  ring

theorem quartic_last (f g h : List ℕ → K) (A : List ℕ) :
    -anti f (DiskWordConvolution.commutator g h) A -
      anti (DiskWordConvolution.commutator f g) h A +
      DiskWordConvolution.commutator f (anti g h) A =
    -tripleProduct f g h A + 2*tripleProduct f h g A + tripleProduct g f h A -
      2*tripleProduct g h f A - tripleProduct h f g A + tripleProduct h g f A := by
  unfold anti DiskWordConvolution.commutator tripleProduct
  simp only [convolution_add_left,convolution_add_right,convolution_sub_left,
    convolution_sub_right,convolution_assoc]
  ring

end YMEYM.DiskCosineLocal
