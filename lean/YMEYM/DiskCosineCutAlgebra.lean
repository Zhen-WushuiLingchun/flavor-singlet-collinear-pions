import YMEYM.DiskCosineContactMass

/-! Interchange of the domain convolution with integrand-word cuts. -/
set_option autoImplicit false
namespace YMEYM.DiskCosineCutAlgebra
open DiskShufflePrimitive DiskWordConvolution DiskCosineLocal
open DiskContactCuts DiskContactMulticuts CayleyRowIdentity DiskLeadingDuality
variable {K : Type*} [Field K]

theorem convolution_cutSum_left (F : List ℕ → List ℕ → List ℕ → K)
    (g : List ℕ → K) (B A : List ℕ) :
    convolution (fun v => cutSum (fun C D => F C D v) B) g A =
      cutSum (fun C D => convolution (F C D) g A) B := by
  unfold convolution cutSum
  simp only [← List.sum_map_mul_right]
  rw [double_sum_swap]

theorem convolution_cutSum_right (f : List ℕ → K)
    (G : List ℕ → List ℕ → List ℕ → K) (B A : List ℕ) :
    convolution f (fun v => cutSum (fun C D => G C D v) B) A =
      cutSum (fun C D => convolution f (G C D) A) B := by
  unfold convolution cutSum
  simp only [← List.sum_map_mul_left]
  rw [double_sum_swap]

theorem anti_cutSum_left (F : List ℕ → List ℕ → List ℕ → K)
    (g : List ℕ → K) (B A : List ℕ) :
    anti (fun v => cutSum (fun C D => F C D v) B) g A =
      cutSum (fun C D => anti (F C D) g A) B := by
  simp only [anti,convolution_cutSum_left,convolution_cutSum_right,cutSum_add]

theorem anti_cutSum_right (f : List ℕ → K)
    (G : List ℕ → List ℕ → List ℕ → K) (B A : List ℕ) :
    anti f (fun v => cutSum (fun C D => G C D v) B) A =
      cutSum (fun C D => anti f (G C D) A) B := by
  simp only [anti,convolution_cutSum_left,convolution_cutSum_right,cutSum_add]

theorem commutator_cutSum_left (F : List ℕ → List ℕ → List ℕ → K)
    (g : List ℕ → K) (B A : List ℕ) :
    DiskWordConvolution.commutator (fun v => cutSum (fun C D => F C D v) B) g A =
      cutSum (fun C D => DiskWordConvolution.commutator (F C D) g A) B := by
  simp only [DiskWordConvolution.commutator,convolution_cutSum_left,
    convolution_cutSum_right,cutSum_sub]

theorem commutator_cutSum_right (f : List ℕ → K)
    (G : List ℕ → List ℕ → List ℕ → K) (B A : List ℕ) :
    DiskWordConvolution.commutator f (fun v => cutSum (fun C D => G C D v) B) A =
      cutSum (fun C D => DiskWordConvolution.commutator f (G C D) A) B := by
  simp only [DiskWordConvolution.commutator,convolution_cutSum_left,
    convolution_cutSum_right,cutSum_sub]

theorem commutator_triSum_left (F : List ℕ → List ℕ → List ℕ → List ℕ → K)
    (g : List ℕ → K) (B A : List ℕ) :
    DiskWordConvolution.commutator (fun v => triSum (fun C D E => F C D E v) B) g A =
      triSum (fun C D E => DiskWordConvolution.commutator (F C D E) g A) B := by
  simp only [triSum,commutator_cutSum_left]

theorem commutator_triSum_right (f : List ℕ → K)
    (G : List ℕ → List ℕ → List ℕ → List ℕ → K) (B A : List ℕ) :
    DiskWordConvolution.commutator f (fun v => triSum (fun C D E => G C D E v) B) A =
      triSum (fun C D E => DiskWordConvolution.commutator f (G C D E) A) B := by
  simp only [triSum,commutator_cutSum_right]

end YMEYM.DiskCosineCutAlgebra
