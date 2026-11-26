import YMEYM.DiskCosineInduction

/-! Prefix-weighted insertion through noncommutative products of leading currents. -/
set_option autoImplicit false
namespace YMEYM.DiskSineProductInsertion
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion DiskDomainCubic
open DiskCosineLocal
variable {K : Type*} [Field K]

theorem insert_pair (x : ℕ) (f g : List ℕ → K)
    (hf : Primitive f) (hg : Primitive g) (A : List ℕ) :
    insert x (convolution f g) A = f [x]*g A+g [x]*f A := by
  rw [insert_convolution,insertion_convolution_left x f g hf,convolution_insert_primitive x f g hg]
  ring

theorem insert_triple (x : ℕ) (f g h : List ℕ → K)
    (hf : Primitive f) (hg : Primitive g) (hh : Primitive h) (A : List ℕ) :
    insert x (tripleProduct f g h) A =
      f [x]*convolution g h A+g [x]*convolution f h A+h [x]*convolution f g A := by
  unfold tripleProduct
  rw [insert_convolution,insertion_convolution_left x f _ hf]
  have hp : insert x (convolution g h) = fun v => g [x]*h v+h [x]*g v :=
    funext (insert_pair x g h hg hh)
  rw [hp,convolution_add_right,convolution_smul_right,convolution_smul_right]
  ring

theorem weighted_pair (wt : ℕ → K) (x : ℕ) (f g : List ℕ → K)
    (hg : Primitive g) (A : List ℕ) :
    weighted wt x (convolution f g) A =
      convolution (weighted wt x f) g A+convolution f (weighted wt x g) A+
      g [x]*gradient wt f A := by
  rw [weighted_convolution,convolution_insert_primitive x _ g hg]
  ring

theorem weighted_triple (wt : ℕ → K) (x : ℕ) (f g h : List ℕ → K)
    (hg : Primitive g) (hh : Primitive h) (A : List ℕ) :
    weighted wt x (tripleProduct f g h) A =
      tripleProduct (weighted wt x f) g h A + tripleProduct f (weighted wt x g) h A +
      tripleProduct f g (weighted wt x h) A +
      g [x]*convolution (gradient wt f) h A +
      h [x]*convolution (gradient wt f) g A +
      h [x]*convolution f (gradient wt g) A := by
  unfold tripleProduct
  rw [weighted_convolution]
  have hw : weighted wt x (convolution g h) = fun v =>
      convolution (weighted wt x g) h v+convolution g (weighted wt x h) v+
      h [x]*gradient wt g v := funext (weighted_pair wt x g h hh)
  have hi : insert x (convolution g h) = fun v => g [x]*h v+h [x]*g v :=
    funext (insert_pair x g h hg hh)
  rw [hw,hi]
  simp only [convolution_add_right,convolution_smul_right]
  ring

theorem weighted_four (wt : ℕ → K) (x : ℕ) (f g h j : List ℕ → K)
    (hg : Primitive g) (hh : Primitive h) (hj : Primitive j) (A : List ℕ) :
    weighted wt x (convolution f (tripleProduct g h j)) A =
      convolution (weighted wt x f) (tripleProduct g h j) A +
      convolution f (tripleProduct (weighted wt x g) h j) A +
      convolution f (tripleProduct g (weighted wt x h) j) A +
      convolution f (tripleProduct g h (weighted wt x j)) A +
      g [x]*tripleProduct (gradient wt f) h j A +
      h [x]*tripleProduct (gradient wt f) g j A +
      h [x]*tripleProduct f (gradient wt g) j A +
      j [x]*tripleProduct (gradient wt f) g h A +
      j [x]*tripleProduct f (gradient wt g) h A +
      j [x]*tripleProduct f g (gradient wt h) A := by
  rw [weighted_convolution]
  have hw := funext (weighted_triple wt x g h j hh hj)
  have hi := funext (insert_triple x g h j hg hh hj)
  rw [hw,hi]
  simp only [convolution_add_right,convolution_smul_right,tripleProduct]
  unfold tripleProduct
  ring

end YMEYM.DiskSineProductInsertion
