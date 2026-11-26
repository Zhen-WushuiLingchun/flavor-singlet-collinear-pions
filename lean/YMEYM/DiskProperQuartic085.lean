import YMEYM.DiskProperCubic085

/-! The literal sixteen-term quartic vertex remains source-matched when the
whole second-word root is on shell. Every nonzero four-cut term uses only
proper currents; the all-cut boundary terms vanish by multilinearity. -/
set_option autoImplicit false
namespace YMEYM.DiskProperQuartic085

open DiskPeriodBG DiskDomainCubic DiskDomainQuartic
open DiskSineQuarticVertex077 DiskSineQuarticLocal077
open DiskSineQuarticAssembly077 DiskSineSource074
open DiskProperCubic085 DiskAmputatedSine085
open DiskCosineLinear DiskCosineLocal DiskCosineOperators
open DiskCosineEndpointCuts DiskShufflePrimitive DiskWordConvolution
open DiskWeightedInsertion DiskEndpointOperator DiskContactCuts
open DiskContactMulticuts DiskContactQuartic DiskLeadingInsertion
open DiskInsertionQuadratic CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

theorem quartic_poly_zero_first (g h j : List ℕ → K) (A : List ℕ) :
    quarticPoly (fun _ => (0:K)) g h j A = 0 := by
  simp [quarticPoly, fourth, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left,
    DiskInsertionQuadratic.convolution_zero_right]

theorem quartic_poly_zero_second (f h j : List ℕ → K) (A : List ℕ) :
    quarticPoly f (fun _ => (0:K)) h j A = 0 := by
  simp [quarticPoly, fourth, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left,
    DiskInsertionQuadratic.convolution_zero_right]

theorem quartic_poly_zero_third (f g j : List ℕ → K) (A : List ℕ) :
    quarticPoly f g (fun _ => (0:K)) j A = 0 := by
  simp [quarticPoly, fourth, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left,
    DiskInsertionQuadratic.convolution_zero_right]

theorem quartic_poly_zero_fourth (f g h : List ℕ → K) (A : List ℕ) :
    quarticPoly f g h (fun _ => (0:K)) A = 0 := by
  simp [quarticPoly, fourth, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left,
    DiskInsertionQuadratic.convolution_zero_right]

theorem quartic_vertex_empty_first (s : ℕ → ℕ → K)
    (D E H A : List ℕ) : quarticDomainVertex s [] D E H A = 0 := by
  rw [quartic_poly_actual]
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  rw [hn, quartic_poly_zero_first]

theorem quartic_vertex_empty_second (s : ℕ → ℕ → K)
    (C E H A : List ℕ) : quarticDomainVertex s C [] E H A = 0 := by
  rw [quartic_poly_actual]
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  rw [hn, quartic_poly_zero_second]

theorem quartic_vertex_empty_third (s : ℕ → ℕ → K)
    (C D H A : List ℕ) : quarticDomainVertex s C D [] H A = 0 := by
  rw [quartic_poly_actual]
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  rw [hn, quartic_poly_zero_third]

theorem quartic_vertex_empty_fourth (s : ℕ → ℕ → K)
    (C D E A : List ℕ) : quarticDomainVertex s C D E [] A = 0 := by
  rw [quartic_poly_actual]
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  rw [hn, quartic_poly_zero_fourth]

theorem quartic_weighted_empty_first (s : ℕ → ℕ → K) (x : ℕ)
    (D E H A : List ℕ) : quarticWeightedKernel s x [] D E H A = 0 := by
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  simp [quarticWeightedKernel, weightedSlot0, weightedSlot1,
    weightedSlot2, weightedSlot3, letter, hn, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left,
    DiskInsertionQuadratic.convolution_zero_right]

theorem quartic_weighted_empty_second (s : ℕ → ℕ → K) (x : ℕ)
    (C E H A : List ℕ) : quarticWeightedKernel s x C [] E H A = 0 := by
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  simp [quarticWeightedKernel, weightedSlot0, weightedSlot1,
    weightedSlot2, weightedSlot3, letter, hn, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left,
    DiskInsertionQuadratic.convolution_zero_right]

theorem quartic_weighted_empty_third (s : ℕ → ℕ → K) (x : ℕ)
    (C D H A : List ℕ) : quarticWeightedKernel s x C D [] H A = 0 := by
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  simp [quarticWeightedKernel, weightedSlot0, weightedSlot1,
    weightedSlot2, weightedSlot3, letter, hn, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left,
    DiskInsertionQuadratic.convolution_zero_right]

theorem quartic_weighted_empty_fourth (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : quarticWeightedKernel s x C D E [] A = 0 := by
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  simp [quarticWeightedKernel, weightedSlot0, weightedSlot1,
    weightedSlot2, weightedSlot3, letter, hn, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left,
    DiskInsertionQuadratic.convolution_zero_right]

theorem quartic_source_defect_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    weighted (sp s x) x (fun w => quartPart (phi s) w B) A -
      endpoint x (fun Z => quartPart (phi s) A Z) B =
      quadSum (fun C D E H => quarticWeightedKernel s x C D E H A) B := by
  rw [weighted_quartic_allcuts, endpoint_quartic_allcuts,
    ← DiskCosineQuartic.quadSum_sub]
  apply DiskContactQuartic.quadSum_congr
  intro C D E H he
  by_cases hC : C = []
  · subst C
    rw [quartic_weighted_empty_first, ← weighted_quartic_vertex]
    have hz : quarticDomainVertex s [] D E H = fun _ => (0:K) :=
      funext (quartic_vertex_empty_first s D E H)
    rw [hz, weighted_zero_local]
    have hn : domainCurrent s [] = (fun _ => (0:K)) :=
      funext (DiskCosineLinear.domain_empty s)
    have he : edge (domainCurrent s) x [] = (fun _ => (0:K)) :=
      funext (fun v => endpoint_nil x (fun Z => domainCurrent s Z v))
    simp [hn, he, quartic_poly_zero_first]
  by_cases hD : D = []
  · subst D
    rw [quartic_weighted_empty_second, ← weighted_quartic_vertex]
    have hz : quarticDomainVertex s C [] E H = fun _ => (0:K) :=
      funext (quartic_vertex_empty_second s C E H)
    rw [hz, weighted_zero_local]
    have hn : domainCurrent s [] = (fun _ => (0:K)) :=
      funext (DiskCosineLinear.domain_empty s)
    have he : edge (domainCurrent s) x [] = (fun _ => (0:K)) :=
      funext (fun v => endpoint_nil x (fun Z => domainCurrent s Z v))
    simp [hn, he, quartic_poly_zero_second]
  by_cases hE : E = []
  · subst E
    rw [quartic_weighted_empty_third, ← weighted_quartic_vertex]
    have hz : quarticDomainVertex s C D [] H = fun _ => (0:K) :=
      funext (quartic_vertex_empty_third s C D H)
    rw [hz, weighted_zero_local]
    have hn : domainCurrent s [] = (fun _ => (0:K)) :=
      funext (DiskCosineLinear.domain_empty s)
    have he : edge (domainCurrent s) x [] = (fun _ => (0:K)) :=
      funext (fun v => endpoint_nil x (fun Z => domainCurrent s Z v))
    simp [hn, he, quartic_poly_zero_third]
  by_cases hH : H = []
  · subst H
    rw [quartic_weighted_empty_fourth, ← weighted_quartic_vertex]
    have hz : quarticDomainVertex s C D E [] = fun _ => (0:K) :=
      funext (quartic_vertex_empty_fourth s C D E)
    rw [hz, weighted_zero_local]
    have hn : domainCurrent s [] = (fun _ => (0:K)) :=
      funext (DiskCosineLinear.domain_empty s)
    have he : edge (domainCurrent s) x [] = (fun _ => (0:K)) :=
      funext (fun v => endpoint_nil x (fun Z => domainCurrent s Z v))
    simp [hn, he, quartic_poly_zero_fourth]
  have hCs : C.Sublist B := by
    rw [← he]
    exact (List.sublist_append_left C D).trans
      ((List.sublist_append_left (C ++ D) E).trans
        (List.sublist_append_left (C ++ D ++ E) H))
  have hDs : D.Sublist B := by
    rw [← he]
    exact (List.sublist_append_right C D).trans
      ((List.sublist_append_left (C ++ D) E).trans
        (List.sublist_append_left (C ++ D ++ E) H))
  have hEs : E.Sublist B := by
    rw [← he]
    exact (List.sublist_append_right (C ++ D) E).trans
      (List.sublist_append_left (C ++ D ++ E) H)
  have hHs : H.Sublist B := by
    rw [← he]
    exact List.sublist_append_right (C ++ D ++ E) H
  have hCl : C.length < B.length := by
    rw [← he]
    have hDl : 0 < D.length := List.length_pos_iff.mpr hD
    simp only [List.length_append]
    omega
  have hDl : D.length < B.length := by
    rw [← he]
    have hCl : 0 < C.length := List.length_pos_iff.mpr hC
    simp only [List.length_append]
    omega
  have hEl : E.length < B.length := by
    rw [← he]
    have hCl : 0 < C.length := List.length_pos_iff.mpr hC
    simp only [List.length_append]
    omega
  have hHl : H.length < B.length := by
    rw [← he]
    have hCl : 0 < C.length := List.length_pos_iff.mpr hC
    simp only [List.length_append]
    omega
  rw [actual_quartic_source_vertex s x C D E H A
    (hr C hCs hCl) (hr D hDs hDl) (hr E hEs hEl) (hr H hHs hHl)]
  unfold quarticWeightedKernel
  ring

end YMEYM.DiskProperQuartic085
