import YMEYM.DiskSineQuartic077

/-! Four local free-convolution identities for the literal sixteen-term
quartic table.  The `weightedSlot` coefficients are obtained by deleting the
distinguished factor from each signed quartic monomial and summing the prefix
weights of factors to its left.  These are identities in the actual ordered
first-word convolution algebra, not commutative replacements of products. -/
set_option autoImplicit false
namespace YMEYM.DiskSineQuarticLocal077

open DiskShufflePrimitive DiskWordConvolution DiskDomainCubic DiskCosineLocal

variable {K : Type*} [Field K]

def cubicP (f g h : List ℕ → K) (A : List ℕ) : K :=
  tripleProduct f h g A + tripleProduct h f g A +
  tripleProduct g f h A + tripleProduct g h f A

def cubicQ (f g h : List ℕ → K) (A : List ℕ) : K :=
  tripleProduct f g h A + tripleProduct h g f A

def weightedSlot0 (a b c : K) (f g h : List ℕ → K) (A : List ℕ) : K :=
  c * tripleProduct f h g A - b * tripleProduct f g h A +
  (a+b+c) * tripleProduct g f h A - (a+b+c) * tripleProduct h f g A -
  (a+b) * tripleProduct g h f A + (a+c) * tripleProduct h g f A

def weightedSlot1 (a b c : K) (f g h : List ℕ → K) (A : List ℕ) : K :=
  -c * tripleProduct f h g A + b * tripleProduct f g h A -
  (a+b+c) * tripleProduct g f h A + (a+b+c) * tripleProduct h f g A +
  (a+b) * tripleProduct g h f A - (a+c) * tripleProduct h g f A

def weightedSlot2 (a b c : K) (f g h : List ℕ → K) (A : List ℕ) : K :=
  (a+c) * tripleProduct f g h A - (a+b+c) * tripleProduct f h g A -
  (b+c) * tripleProduct g f h A + (a+b+c) * tripleProduct g h f A +
  a * tripleProduct h f g A - b * tripleProduct h g f A

def weightedSlot3 (a b c : K) (f g h : List ℕ → K) (A : List ℕ) : K :=
  -(a+c) * tripleProduct f g h A + (a+b+c) * tripleProduct f h g A +
  (b+c) * tripleProduct g f h A - (a+b+c) * tripleProduct g h f A -
  a * tripleProduct h f g A + b * tripleProduct h g f A

def kernel0 (f g h : List ℕ → K) (A : List ℕ) : K :=
  -convolution h (commutator f g) A -
  convolution (commutator g h) f A +
  commutator (convolution g f) h A

def kernel1 (f g h : List ℕ → K) (A : List ℕ) : K :=
  anti f (commutator g h) A +
  commutator f (convolution h g) A -
  commutator (anti f g) h A

def kernel2 (f g h : List ℕ → K) (A : List ℕ) : K :=
  anti (commutator f g) h A -
  commutator f (anti g h) A +
  commutator (convolution f g) h A

def kernel3 (f g h : List ℕ → K) (A : List ℕ) : K :=
  -convolution (commutator f g) h A -
  convolution f (commutator g h) A +
  commutator f (convolution g h) A

theorem slot0_identity (a b c : K) (f g h : List ℕ → K) (A : List ℕ) :
    weightedSlot0 a b c f g h A - c * cubicP f g h A + b * cubicQ f g h A =
      (a+b+c) * kernel0 f g h A -
      c * commutator (convolution g f) h A -
      c * convolution h (anti f g) A := by
  unfold weightedSlot0 cubicP cubicQ kernel0 anti DiskWordConvolution.commutator tripleProduct
  simp only [convolution_add_right,
    convolution_sub_left, convolution_sub_right, convolution_assoc]
  ring

theorem slot1_identity (a b c : K) (f g h : List ℕ → K) (A : List ℕ) :
    weightedSlot1 a b c f g h A + c * cubicP f g h A +
      (a+c-b) * cubicQ f g h A =
      (a+b+c) * kernel1 f g h A -
      a * commutator f (convolution h g) A +
      c * commutator (anti f g) h A +
      a * convolution f (anti g h) A +
      2*c * convolution h (anti f g) A := by
  unfold weightedSlot1 cubicP cubicQ kernel1 anti DiskWordConvolution.commutator tripleProduct
  simp only [convolution_add_left, convolution_add_right,
    convolution_sub_left, convolution_sub_right, convolution_assoc]
  ring

theorem slot2_identity (a b c : K) (f g h : List ℕ → K) (A : List ℕ) :
    weightedSlot2 a b c f g h A - a * cubicP f g h A +
      (b-a-c) * cubicQ f g h A =
      (a+b+c) * kernel2 f g h A +
      a * commutator f (anti g h) A -
      c * commutator (convolution f g) h A -
      2*a * convolution f (anti g h) A -
      c * convolution h (anti f g) A := by
  unfold weightedSlot2 cubicP cubicQ kernel2 anti DiskWordConvolution.commutator tripleProduct
  simp only [convolution_add_left, convolution_add_right,
    convolution_sub_left, convolution_sub_right, convolution_assoc]
  ring

theorem slot3_identity (a b c : K) (f g h : List ℕ → K) (A : List ℕ) :
    weightedSlot3 a b c f g h A + a * cubicP f g h A - b * cubicQ f g h A =
      (a+b+c) * kernel3 f g h A -
      a * commutator f (convolution g h) A +
      a * convolution f (anti g h) A := by
  unfold weightedSlot3 cubicP cubicQ kernel3 anti DiskWordConvolution.commutator tripleProduct
  simp only [convolution_add_right,
    convolution_sub_left, convolution_sub_right, convolution_assoc]
  ring

end YMEYM.DiskSineQuarticLocal077
