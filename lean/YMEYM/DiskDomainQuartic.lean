import YMEYM.DiskDomainCubic

/-! The actual quartic correction and its domain-word insertion boundary. -/
set_option autoImplicit false
namespace YMEYM.DiskDomainQuartic
open DiskPeriodBG DiskLeadingDuality DiskDomainCubic DiskShufflePrimitive
open DiskWordConvolution CayleyRowIdentity CayleyShuffleSplits
variable {K : Type*} [Field K]

def quadruple (s : ℕ → ℕ → K) (C D E F : List ℕ) : List ℕ → K :=
  convolution (domainCurrent s C) (triple s D E F)

theorem quadruple_decomp (s : ℕ → ℕ → K) (C D E F A : List ℕ) :
    quadruple s C D E F A = ((decomp4 A).map fun a =>
      (phi s a.1 C).1 * (phi s a.2.1 D).1 *
        (phi s a.2.2.1 E).1 * (phi s a.2.2.2 F).1).sum :=
  convolution_four (domainCurrent s C) (domainCurrent s D) (domainCurrent s E)
    (domainCurrent s F) (domainCurrent_primitive s C).1 (domainCurrent_primitive s D).1
    (domainCurrent_primitive s E).1 (domainCurrent_primitive s F).1 A

def quarticDomainVertex (s : ℕ → ℕ → K) (C D E F A : List ℕ) : K :=

  quadruple s C D F E A - quadruple s C D E F A + quadruple s C E D F A - quadruple s C F D E A + quadruple s D C E F A - quadruple s D C F E A - quadruple s D E C F A + quadruple s D F C E A - quadruple s E C F D A + quadruple s E D F C A + quadruple s E F C D A - quadruple s E F D C A + quadruple s F C E D A - quadruple s F D E C A - quadruple s F E C D A + quadruple s F E D C A

theorem quartic_domain (s : ℕ → ℕ → K) (A B : List ℕ) :
    quartPart (phi s) A B = ((decomp4 B).map fun b =>
      quarticDomainVertex s b.1 b.2.1 b.2.2.1 b.2.2.2 A).sum := by
  unfold quartPart
  rw [double_sum_swap]
  congr 1
  apply List.map_congr_left
  intro b _
  unfold quarticDomainVertex
  simp only [quadruple_decomp,← sum_map_add,← sum_map_sub]

theorem insert_quadruple (s : ℕ → ℕ → K) (x : ℕ) (C D E F A : List ℕ) :
    DiskWeightedInsertion.insert x (quadruple s C D E F) A =
      (phi s [x] C).1 * triple s D E F A +
      (phi s [x] D).1 * triple s C E F A +
      (phi s [x] E).1 * triple s C D F A +
      (phi s [x] F).1 * triple s C D E A := by
  unfold quadruple
  rw [DiskWeightedInsertion.insert_convolution,
    insertion_convolution_left x _ _ (domainCurrent_primitive s C)]
  have hi : DiskWeightedInsertion.insert x (triple s D E F) =
      tripleBoundary s x D E F := funext (fun v => insert_triple s x D E F v)
  rw [hi]
  unfold tripleBoundary
  rw [convolution_add_right,convolution_add_right,
    convolution_smul_right,convolution_smul_right,convolution_smul_right]
  simp only [triple,domainCurrent]
  ring

def quarticDomainBoundary (s : ℕ → ℕ → K) (x : ℕ) (C D E F A : List ℕ) : K :=
  (phi s [x] C).1 * (triple s D F E A - triple s D E F A + 2 * triple s E D F A - 2 * triple s F D E A - triple s E F D A + triple s F E D A) +
  (phi s [x] D).1 * (- triple s C F E A + triple s C E F A - 2 * triple s E C F A + 2 * triple s F C E A + triple s E F C A - triple s F E C A) +
  (phi s [x] E).1 * (triple s C D F A - 2 * triple s C F D A - triple s D C F A + 2 * triple s D F C A + triple s F C D A - triple s F D C A) +
  (phi s [x] F).1 * (- triple s C D E A + 2 * triple s C E D A + triple s D C E A - 2 * triple s D E C A - triple s E C D A + triple s E D C A)

theorem insert_quartic_vertex (s : ℕ → ℕ → K) (x : ℕ) (C D E F A : List ℕ) :
    DiskWeightedInsertion.insert x (quarticDomainVertex s C D E F) A =
      quarticDomainBoundary s x C D E F A := by
  unfold quarticDomainVertex
  simp only [DiskWeightedInsertion.insert_add,DiskWeightedInsertion.insert_sub,insert_quadruple]
  unfold quarticDomainBoundary
  ring

theorem quartic_domain_insertion (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    DiskWeightedInsertion.insert x (fun w => quartPart (phi s) w B) A =
      ((decomp4 B).map fun b =>
        quarticDomainBoundary s x b.1 b.2.1 b.2.2.1 b.2.2.2 A).sum := by
  have hq : (fun w => quartPart (phi s) w B) =
      (fun w => ((decomp4 B).map fun b =>
        quarticDomainVertex s b.1 b.2.1 b.2.2.1 b.2.2.2 w).sum) :=
    funext (fun w => quartic_domain s w B)
  rw [hq,insert_list_sum]
  simp only [insert_quartic_vertex]

end YMEYM.DiskDomainQuartic
