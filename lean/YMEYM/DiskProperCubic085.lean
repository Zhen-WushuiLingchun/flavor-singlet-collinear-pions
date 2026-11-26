import YMEYM.DiskProperEndpoint085

/-! The actual cubic source needs regularity only on its nonempty proper
blocks. The exceptional all-cut terms with an empty block vanish. -/
set_option autoImplicit false
namespace YMEYM.DiskProperCubic085

open DiskPeriodBG DiskDomainCubic DiskSineCubicVertex077
open DiskSineQuarticLocal077 DiskShufflePrimitive DiskCosineEndpointCuts
open DiskSineSource074 DiskAmputatedSine085
open DiskCosineLocal DiskCosineOperators DiskCosineLinear
open DiskWeightedInsertion DiskEndpointOperator DiskContactCuts
open DiskContactMulticuts DiskLeadingInsertion DiskWordConvolution
open DiskInsertionQuadratic
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

theorem weighted_zero_local (wt : ℕ → K) (x : ℕ) (B : List ℕ) :
    weighted wt x (fun _ => (0:K)) B = 0 := by
  simpa only [zero_mul] using weighted_mul wt x 0 (fun _ => (0:K)) B

theorem endpoint_zero_local (x : ℕ) (B : List ℕ) :
    endpoint x (fun _ => (0:K)) B = 0 := by
  unfold endpoint
  simp [DiskInsertionQuadratic.convolution_zero_left,
    DiskInsertionQuadratic.convolution_zero_right]

theorem cubic_vertex_empty_first (s : ℕ → ℕ → K)
    (D E A : List ℕ) : cubicDomainVertex s [] D E A = 0 := by
  rw [cubic_poly_actual]
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  simp [cubicPoly, cubicP, cubicQ, hn, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left, DiskInsertionQuadratic.convolution_zero_right]

theorem cubic_vertex_empty_second (s : ℕ → ℕ → K)
    (C E A : List ℕ) : cubicDomainVertex s C [] E A = 0 := by
  rw [cubic_poly_actual]
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  simp [cubicPoly, cubicP, cubicQ, hn, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left, DiskInsertionQuadratic.convolution_zero_right]

theorem cubic_vertex_empty_third (s : ℕ → ℕ → K)
    (C D A : List ℕ) : cubicDomainVertex s C D [] A = 0 := by
  rw [cubic_poly_actual]
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  simp [cubicPoly, cubicP, cubicQ, hn, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left, DiskInsertionQuadratic.convolution_zero_right]

theorem cubic_defect_empty_first (s : ℕ → ℕ → K) (x : ℕ)
    (D E A : List ℕ) : cubicDefectKernel s x [] D E A = 0 := by
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  have he : edge (domainCurrent s) x [] = (fun _ => (0:K)) :=
    funext (fun v => endpoint_nil x (fun C => domainCurrent s C v))
  simp [cubicDefectKernel, weightedExtra0, weightedExtra1, weightedExtra2,
    cubicP, cubicQ, hn, he, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left, DiskInsertionQuadratic.convolution_zero_right, letter]

theorem cubic_defect_empty_second (s : ℕ → ℕ → K) (x : ℕ)
    (C E A : List ℕ) : cubicDefectKernel s x C [] E A = 0 := by
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  have he : edge (domainCurrent s) x [] = (fun _ => (0:K)) :=
    funext (fun v => endpoint_nil x (fun C => domainCurrent s C v))
  simp [cubicDefectKernel, weightedExtra0, weightedExtra1, weightedExtra2,
    cubicP, cubicQ, hn, he, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left, DiskInsertionQuadratic.convolution_zero_right, letter]

theorem cubic_defect_empty_third (s : ℕ → ℕ → K) (x : ℕ)
    (C D A : List ℕ) : cubicDefectKernel s x C D [] A = 0 := by
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  have he : edge (domainCurrent s) x [] = (fun _ => (0:K)) :=
    funext (fun v => endpoint_nil x (fun C => domainCurrent s C v))
  simp [cubicDefectKernel, weightedExtra0, weightedExtra1, weightedExtra2,
    cubicP, cubicQ, hn, he, tripleProduct_fun,
    convolution_zero_left_fun, convolution_zero_right_fun,
    DiskInsertionQuadratic.convolution_zero_left, DiskInsertionQuadratic.convolution_zero_right, letter]

theorem cubic_source_defect_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    weighted (sp s x) x (fun w => cubPart s (phi s) w B) A -
      endpoint x (fun Z => cubPart s (phi s) A Z) B =
      triSum (fun C D E => cubicDefectKernel s x C D E A) B := by
  rw [weighted_cubic_allcuts, endpoint_cubic_allcuts, ← triSum_sub]
  apply triSum_congr
  intro C D E he
  by_cases hC : C = []
  · subst C
    rw [cubic_defect_empty_first]
    rw [← weighted_cubic_vertex]
    simp [endpoint_nil, cubic_vertex_empty_first, endpoint_zero_local]
    have hz : cubicDomainVertex s [] D E = fun _ => (0:K) :=
      funext (cubic_vertex_empty_first s D E)
    rw [hz, weighted_zero_local]
  by_cases hD : D = []
  · subst D
    rw [cubic_defect_empty_second]
    rw [← weighted_cubic_vertex]
    simp [endpoint_nil, cubic_vertex_empty_second, endpoint_zero_local]
    have hz : cubicDomainVertex s C [] E = fun _ => (0:K) :=
      funext (cubic_vertex_empty_second s C E)
    rw [hz, weighted_zero_local]
  by_cases hE : E = []
  · subst E
    rw [cubic_defect_empty_third]
    rw [← weighted_cubic_vertex]
    simp [endpoint_nil, cubic_vertex_empty_third, endpoint_zero_local]
    have hz : cubicDomainVertex s C D [] = fun _ => (0:K) :=
      funext (cubic_vertex_empty_third s C D)
    rw [hz, weighted_zero_local]
  have hCs : C.Sublist B := by
    rw [← he]
    exact (List.sublist_append_left C D).trans
      (List.sublist_append_left (C ++ D) E)
  have hDs : D.Sublist B := by
    rw [← he]
    exact (List.sublist_append_right C D).trans
      (List.sublist_append_left (C ++ D) E)
  have hEs : E.Sublist B := by
    rw [← he]
    exact List.sublist_append_right (C ++ D) E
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
  have hv := cubic_source_defect_vertex s x C D E A
    (hr C hCs hCl) (hr D hDs hDl) (hr E hEs hEl)
  unfold cubicDefectKernel
  linear_combination hv

end YMEYM.DiskProperCubic085
