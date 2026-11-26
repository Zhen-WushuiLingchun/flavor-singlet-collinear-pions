import YMEYM.DiskSineQuarticVertex077

/-! Actual three-block weighted cubic source and its endpoint defect. -/
set_option autoImplicit false
namespace YMEYM.DiskSineCubicVertex077

open DiskPeriodBG DiskDomainCubic DiskCosineLocal DiskCosineOperators
open DiskSineSource074 DiskSineQuarticLocal077 DiskSineQuarticVertex077
open DiskWeightedInsertion DiskShufflePrimitive DiskWordConvolution
open DiskEndpointOperator DiskCosineEndpointCuts DiskContactTransport
open DiskContactCuts DiskContactMulticuts DiskLeadingInsertion
open DiskInsertionQuadratic CayleyRowIdentity CayleyShuffleSplits
open DiskContactVertices

variable {K : Type*} [Field K]

def cubicPoly (u v : K) (f g h : List ℕ → K) (A : List ℕ) : K :=
  u * cubicP f g h A - v * cubicQ f g h A

theorem cubic_poly_actual (s : ℕ → ℕ → K) (C D E A : List ℕ) :
    cubicDomainVertex s C D E A =
      cubicPoly (kdot s C E) (kdot s C D + kdot s D E)
        (domainCurrent s C) (domainCurrent s D) (domainCurrent s E) A := by
  rfl

def weightedExtra0 (u v b c : K) (g h : List ℕ → K) (A : List ℕ) : K :=
  (c*u-(b+c)*v) * convolution h g A + (2*b+c)*u * convolution g h A

def weightedExtra1 (u v a c : K) (f h : List ℕ → K) (A : List ℕ) : K :=
  ((a+c)*u-a*v) * convolution f h A +
  ((a+c)*u-c*v) * convolution h f A

def weightedExtra2 (u v a b : K) (f g : List ℕ → K) (A : List ℕ) : K :=
  (a*u-(a+b)*v) * convolution f g A +
  (a+2*b)*u * convolution g f A

theorem weighted_triple_edge (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ)
    (hC : Regular s C) (hD : Regular s D) (hE : Regular s E) :
    weightedTripleContact s x C D E A =
      tripleProduct (edge (domainCurrent s) x C)
        (domainCurrent s D) (domainCurrent s E) A +
      tripleProduct (domainCurrent s C) (edge (domainCurrent s) x D)
        (domainCurrent s E) A +
      tripleProduct (domainCurrent s C) (domainCurrent s D)
        (edge (domainCurrent s) x E) A +
      letter x D * (C.map (sp s x)).sum *
        convolution (domainCurrent s C) (domainCurrent s E) A +
      letter x E * ((C.map (sp s x)).sum + (D.map (sp s x)).sum) *
        convolution (domainCurrent s C) (domainCurrent s D) A := by
  unfold weightedTripleContact
  rw [funext (fun v => weighted_domain s x C v hC),
    funext (fun v => weighted_domain s x D v hD),
    funext (fun v => weighted_domain s x E v hE),
    funext (gradient_domain s x C), funext (gradient_domain s x D)]
  have heC : (fun v => endpoint x (fun U => domainCurrent s U v) C) =
      edge (domainCurrent s) x C := rfl
  have heD : (fun v => endpoint x (fun U => domainCurrent s U v) D) =
      edge (domainCurrent s) x D := rfl
  have heE : (fun v => endpoint x (fun U => domainCurrent s U v) E) =
      edge (domainCurrent s) x E := rfl
  rw [heC, heD, heE]
  simp only [convolution_smul_left, convolution_smul_right]
  ring

theorem actual_cubic_source_vertex (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ)
    (hC : Regular s C) (hD : Regular s D) (hE : Regular s E) :
    cubicSource s x C D E A =
      cubicPoly (kdot s C E) (kdot s C D + kdot s D E)
        (edge (domainCurrent s) x C)
        (domainCurrent s D) (domainCurrent s E) A +
      cubicPoly (kdot s C E) (kdot s C D + kdot s D E)
        (domainCurrent s C)
        (edge (domainCurrent s) x D) (domainCurrent s E) A +
      cubicPoly (kdot s C E) (kdot s C D + kdot s D E)
        (domainCurrent s C)
        (domainCurrent s D) (edge (domainCurrent s) x E) A +
      letter x C * weightedExtra0 (kdot s C E)
        (kdot s C D + kdot s D E) (D.map (sp s x)).sum
        (E.map (sp s x)).sum (domainCurrent s D) (domainCurrent s E) A +
      letter x D * weightedExtra1 (kdot s C E)
        (kdot s C D + kdot s D E) (C.map (sp s x)).sum
        (E.map (sp s x)).sum (domainCurrent s C) (domainCurrent s E) A +
      letter x E * weightedExtra2 (kdot s C E)
        (kdot s C D + kdot s D E) (C.map (sp s x)).sum
        (D.map (sp s x)).sum (domainCurrent s C) (domainCurrent s D) A := by
  unfold cubicSource
  rw [weighted_triple_edge s x C E D A hC hE hD,
    weighted_triple_edge s x E C D A hE hC hD,
    weighted_triple_edge s x D C E A hD hC hE,
    weighted_triple_edge s x D E C A hD hE hC,
    weighted_triple_edge s x C D E A hC hD hE,
    weighted_triple_edge s x E D C A hE hD hC]
  unfold cubicPoly cubicP cubicQ weightedExtra0 weightedExtra1 weightedExtra2
  ring

theorem endpoint_triple_first (x : ℕ)
    (f : List ℕ → List ℕ → K) (g h : List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => tripleProduct (f Z) g h A) C =
      tripleProduct (fun v => endpoint x (fun Z => f Z v) C) g h A :=
  endpoint_convolution_parameter_left x f (convolution g h) C A

theorem endpoint_triple_second (x : ℕ)
    (f h : List ℕ → K) (g : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => tripleProduct f (g Z) h A) C =
      tripleProduct f (fun v => endpoint x (fun Z => g Z v) C) h A := by
  change endpoint x (fun Z => convolution f (convolution (g Z) h) A) C = _
  rw [endpoint_convolution_parameter_right]
  congr 1
  funext v
  exact endpoint_convolution_parameter_left x g h C v

theorem endpoint_triple_third (x : ℕ)
    (f g : List ℕ → K) (h : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => tripleProduct f g (h Z) A) C =
      tripleProduct f g (fun v => endpoint x (fun Z => h Z v) C) A := by
  change endpoint x (fun Z => convolution f (convolution g (h Z)) A) C = _
  rw [endpoint_convolution_parameter_right]
  congr 1
  funext v
  exact endpoint_convolution_parameter_right x g h C v

theorem endpoint_cubicP_first (x : ℕ)
    (f : List ℕ → List ℕ → K) (g h : List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => cubicP (f Z) g h A) C =
      cubicP (fun v => endpoint x (fun Z => f Z v) C) g h A := by
  unfold cubicP
  simp only [endpoint_add, endpoint_triple_first,
    endpoint_triple_second, endpoint_triple_third]

theorem endpoint_cubicP_second (x : ℕ)
    (f h : List ℕ → K) (g : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => cubicP f (g Z) h A) C =
      cubicP f (fun v => endpoint x (fun Z => g Z v) C) h A := by
  unfold cubicP
  simp only [endpoint_add, endpoint_triple_first,
    endpoint_triple_third]

theorem endpoint_cubicP_third (x : ℕ)
    (f g : List ℕ → K) (h : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => cubicP f g (h Z) A) C =
      cubicP f g (fun v => endpoint x (fun Z => h Z v) C) A := by
  unfold cubicP
  simp only [endpoint_add, endpoint_triple_first,
    endpoint_triple_second, endpoint_triple_third]

theorem endpoint_cubicQ_first (x : ℕ)
    (f : List ℕ → List ℕ → K) (g h : List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => cubicQ (f Z) g h A) C =
      cubicQ (fun v => endpoint x (fun Z => f Z v) C) g h A := by
  unfold cubicQ
  simp only [endpoint_add, endpoint_triple_first, endpoint_triple_third]

theorem endpoint_cubicQ_second (x : ℕ)
    (f h : List ℕ → K) (g : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => cubicQ f (g Z) h A) C =
      cubicQ f (fun v => endpoint x (fun Z => g Z v) C) h A := by
  unfold cubicQ
  simp only [endpoint_add, endpoint_triple_second]

theorem endpoint_cubicQ_third (x : ℕ)
    (f g : List ℕ → K) (h : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => cubicQ f g (h Z) A) C =
      cubicQ f g (fun v => endpoint x (fun Z => h Z v) C) A := by
  unfold cubicQ
  simp only [endpoint_add, endpoint_triple_first, endpoint_triple_third]

theorem endpoint_cubic_first (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) :
    endpoint x (fun Z => cubicDomainVertex s Z D E A) C =
      cubicPoly (kdot s C E - (E.map (sp s x)).sum)
        (kdot s C D - (D.map (sp s x)).sum + kdot s D E)
        (edge (domainCurrent s) x C) (domainCurrent s D)
        (domainCurrent s E) A := by
  change endpoint x (fun Z =>
    cubicPoly (kdot s Z E) (kdot s Z D + kdot s D E)
      (domainCurrent s Z) (domainCurrent s D) (domainCurrent s E) A) C = _
  unfold cubicPoly
  simp only [endpoint_sub, add_mul, endpoint_add, endpoint_mul,
    endpoint_kdot_left, endpoint_cubicP_first, endpoint_cubicQ_first]
  have he : (fun v => endpoint x (fun Z => domainCurrent s Z v) C) =
      edge (domainCurrent s) x C := rfl
  rw [he]

theorem endpoint_cubic_second (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) :
    endpoint x (fun Z => cubicDomainVertex s C Z E A) D =
      cubicPoly (kdot s C E)
        (kdot s C D - (C.map (sp s x)).sum +
          kdot s D E - (E.map (sp s x)).sum)
        (domainCurrent s C) (edge (domainCurrent s) x D)
        (domainCurrent s E) A := by
  change endpoint x (fun Z =>
    cubicPoly (kdot s C E) (kdot s C Z + kdot s Z E)
      (domainCurrent s C) (domainCurrent s Z) (domainCurrent s E) A) D = _
  unfold cubicPoly
  simp only [add_mul, endpoint_sub, endpoint_add, endpoint_mul,
    endpoint_kdot_left, endpoint_kdot_right,
    endpoint_cubicP_second, endpoint_cubicQ_second]
  have he : (fun v => endpoint x (fun Z => domainCurrent s Z v) D) =
      edge (domainCurrent s) x D := rfl
  rw [he]
  ring

theorem endpoint_cubic_third (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) :
    endpoint x (fun Z => cubicDomainVertex s C D Z A) E =
      cubicPoly (kdot s C E - (C.map (sp s x)).sum)
        (kdot s C D + kdot s D E - (D.map (sp s x)).sum)
        (domainCurrent s C) (domainCurrent s D)
        (edge (domainCurrent s) x E) A := by
  change endpoint x (fun Z =>
    cubicPoly (kdot s C Z) (kdot s C D + kdot s D Z)
      (domainCurrent s C) (domainCurrent s D) (domainCurrent s Z) A) E = _
  unfold cubicPoly
  simp only [add_mul, endpoint_sub, endpoint_add, endpoint_mul,
    endpoint_kdot_right,
    endpoint_cubicP_third, endpoint_cubicQ_third]
  have he : (fun v => endpoint x (fun Z => domainCurrent s Z v) E) =
      edge (domainCurrent s) x E := rfl
  rw [he]
  ring

theorem cubic_source_defect_vertex (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ)
    (hC : Regular s C) (hD : Regular s D) (hE : Regular s E) :
    cubicSource s x C D E A -
      endpoint x (fun Z => cubicDomainVertex s Z D E A) C -
      endpoint x (fun Z => cubicDomainVertex s C Z E A) D -
      endpoint x (fun Z => cubicDomainVertex s C D Z A) E =
      letter x C * weightedExtra0 (kdot s C E)
        (kdot s C D + kdot s D E) (D.map (sp s x)).sum
        (E.map (sp s x)).sum (domainCurrent s D) (domainCurrent s E) A +
      letter x D * weightedExtra1 (kdot s C E)
        (kdot s C D + kdot s D E) (C.map (sp s x)).sum
        (E.map (sp s x)).sum (domainCurrent s C) (domainCurrent s E) A +
      letter x E * weightedExtra2 (kdot s C E)
        (kdot s C D + kdot s D E) (C.map (sp s x)).sum
        (D.map (sp s x)).sum (domainCurrent s C) (domainCurrent s D) A +
      (E.map (sp s x)).sum *
        cubicP (edge (domainCurrent s) x C) (domainCurrent s D)
          (domainCurrent s E) A -
      (D.map (sp s x)).sum *
        cubicQ (edge (domainCurrent s) x C) (domainCurrent s D)
          (domainCurrent s E) A -
      ((C.map (sp s x)).sum + (E.map (sp s x)).sum) *
        cubicQ (domainCurrent s C) (edge (domainCurrent s) x D)
          (domainCurrent s E) A +
      (C.map (sp s x)).sum *
        cubicP (domainCurrent s C) (domainCurrent s D)
          (edge (domainCurrent s) x E) A -
      (D.map (sp s x)).sum *
        cubicQ (domainCurrent s C) (domainCurrent s D)
          (edge (domainCurrent s) x E) A := by
  rw [actual_cubic_source_vertex s x C D E A hC hD hE,
    endpoint_cubic_first, endpoint_cubic_second, endpoint_cubic_third]
  unfold cubicPoly
  ring

theorem convolution_zero_left_fun (f : List ℕ → K) :
    convolution (fun _ => (0:K)) f = fun _ => 0 :=
  funext (convolution_zero_left f)

theorem convolution_zero_right_fun (f : List ℕ → K) :
    convolution f (fun _ => (0:K)) = fun _ => 0 :=
  funext (convolution_zero_right f)

theorem tripleProduct_fun (f g h : List ℕ → K) :
    tripleProduct f g h = convolution f (convolution g h) := rfl

theorem cubic_allcuts (s : ℕ → ℕ → K) (B A : List ℕ) :
    cubPart s (phi s) A B =
      triSum (fun C D E => cubicDomainVertex s C D E A) B := by
  rw [cubic_domain]
  symm
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  have hzero1 (C D : List ℕ) : cubicDomainVertex s [] C D A = 0 := by
    rw [cubic_poly_actual]
    simp [cubicPoly, cubicP, cubicQ, hn, tripleProduct_fun,
      convolution_zero_left_fun, convolution_zero_right_fun,
      convolution_zero_left, convolution_zero_right]
  have hzero2 (C D : List ℕ) : cubicDomainVertex s C [] D A = 0 := by
    rw [cubic_poly_actual]
    simp [cubicPoly, cubicP, cubicQ, hn, tripleProduct_fun,
      convolution_zero_left_fun, convolution_zero_right_fun,
      convolution_zero_left, convolution_zero_right]
  have hzero3 (C D : List ℕ) : cubicDomainVertex s C D [] A = 0 := by
    rw [cubic_poly_actual]
    simp [cubicPoly, cubicP, cubicQ, hn, tripleProduct_fun,
      convolution_zero_left_fun, convolution_zero_right_fun,
      convolution_zero_left, convolution_zero_right]
  exact triSum_decomp (fun C D E => cubicDomainVertex s C D E A)
    hzero1 hzero2 hzero3 B

theorem weighted_cubic_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    weighted (sp s x) x (fun w => cubPart s (phi s) w B) A =
      triSum (fun C D E => cubicSource s x C D E A) B := by
  have hq : (fun w => cubPart s (phi s) w B) =
      (fun w => triSum (fun C D E => cubicDomainVertex s C D E w) B) :=
    funext (fun w => cubic_allcuts s B w)
  rw [hq, weighted_triSum_parameter]
  congr 1
  funext C D E
  exact weighted_cubic_vertex s x C D E A

theorem endpoint_cubic_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    endpoint x (fun Z => cubPart s (phi s) A Z) B =
      triSum (fun C D E =>
        endpoint x (fun Z => cubicDomainVertex s Z D E A) C +
        endpoint x (fun Z => cubicDomainVertex s C Z E A) D +
        endpoint x (fun Z => cubicDomainVertex s C D Z A) E) B := by
  have hq : (fun Z => cubPart s (phi s) A Z) =
      (fun Z => triSum (fun C D E => cubicDomainVertex s C D E A) Z) :=
    funext (fun Z => cubic_allcuts s Z A)
  rw [hq, endpoint_triSum]
  simp only [← triSum_add]

def cubicDefectKernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E A : List ℕ) : K :=
  letter x C * weightedExtra0 (kdot s C E)
    (kdot s C D + kdot s D E) (D.map (sp s x)).sum
    (E.map (sp s x)).sum (domainCurrent s D) (domainCurrent s E) A +
  letter x D * weightedExtra1 (kdot s C E)
    (kdot s C D + kdot s D E) (C.map (sp s x)).sum
    (E.map (sp s x)).sum (domainCurrent s C) (domainCurrent s E) A +
  letter x E * weightedExtra2 (kdot s C E)
    (kdot s C D + kdot s D E) (C.map (sp s x)).sum
    (D.map (sp s x)).sum (domainCurrent s C) (domainCurrent s D) A +
  (E.map (sp s x)).sum *
    cubicP (edge (domainCurrent s) x C) (domainCurrent s D)
      (domainCurrent s E) A -
  (D.map (sp s x)).sum *
    cubicQ (edge (domainCurrent s) x C) (domainCurrent s D)
      (domainCurrent s E) A -
  ((C.map (sp s x)).sum + (E.map (sp s x)).sum) *
    cubicQ (domainCurrent s C) (edge (domainCurrent s) x D)
      (domainCurrent s E) A +
  (C.map (sp s x)).sum *
    cubicP (domainCurrent s C) (domainCurrent s D)
      (edge (domainCurrent s) x E) A -
  (D.map (sp s x)).sum *
    cubicQ (domainCurrent s C) (domainCurrent s D)
      (edge (domainCurrent s) x E) A

theorem cubic_source_defect (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    weighted (sp s x) x (fun w => cubPart s (phi s) w B) A -
      endpoint x (fun Z => cubPart s (phi s) A Z) B =
      triSum (fun C D E => cubicDefectKernel s x C D E A) B := by
  rw [weighted_cubic_allcuts, endpoint_cubic_allcuts,
    ← triSum_sub]
  apply triSum_congr
  intro C D E he
  have hr' : Regular s (C++D++E) := by simpa only [he] using hr
  have hC : Regular s C := regular_sublist s hr'
    ((List.sublist_append_left C D).trans
      (List.sublist_append_left (C++D) E))
  have hD : Regular s D := regular_sublist s hr'
    ((List.sublist_append_right C D).trans
      (List.sublist_append_left (C++D) E))
  have hE : Regular s E := regular_sublist s hr'
    (List.sublist_append_right (C++D) E)
  have hv := cubic_source_defect_vertex s x C D E A hC hD hE
  unfold cubicDefectKernel
  linear_combination hv

theorem endpoint_as_cut (x : ℕ) (f : List ℕ → K) (B : List ℕ) :
    endpoint x f B = cutSum (fun C D =>
      letter x D * f C - letter x C * f D) B := by
  unfold endpoint convolution
  rw [← cutSum_sub]
  apply cutSum_congr
  intro C D _
  ring

theorem cubicP_edge_first (f : List ℕ → List ℕ → K)
    (g h : List ℕ → K) (x : ℕ) (B A : List ℕ) :
    cubicP (edge f x B) g h A =
      cutSum (fun C D => letter x D * cubicP (f C) g h A -
        letter x C * cubicP (f D) g h A) B := by
  change cubicP (fun v => endpoint x (fun Z => f Z v) B) g h A = _
  rw [← endpoint_cubicP_first x f g h B A, endpoint_as_cut]

theorem cubicP_edge_second (f h : List ℕ → K)
    (g : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) :
    cubicP f (edge g x B) h A =
      cutSum (fun C D => letter x D * cubicP f (g C) h A -
        letter x C * cubicP f (g D) h A) B := by
  change cubicP f (fun v => endpoint x (fun Z => g Z v) B) h A = _
  rw [← endpoint_cubicP_second x f h g B A, endpoint_as_cut]

theorem cubicP_edge_third (f g : List ℕ → K)
    (h : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) :
    cubicP f g (edge h x B) A =
      cutSum (fun C D => letter x D * cubicP f g (h C) A -
        letter x C * cubicP f g (h D) A) B := by
  change cubicP f g (fun v => endpoint x (fun Z => h Z v) B) A = _
  rw [← endpoint_cubicP_third x f g h B A, endpoint_as_cut]

theorem cubicQ_edge_first (f : List ℕ → List ℕ → K)
    (g h : List ℕ → K) (x : ℕ) (B A : List ℕ) :
    cubicQ (edge f x B) g h A =
      cutSum (fun C D => letter x D * cubicQ (f C) g h A -
        letter x C * cubicQ (f D) g h A) B := by
  change cubicQ (fun v => endpoint x (fun Z => f Z v) B) g h A = _
  rw [← endpoint_cubicQ_first x f g h B A, endpoint_as_cut]

theorem cubicQ_edge_second (f h : List ℕ → K)
    (g : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) :
    cubicQ f (edge g x B) h A =
      cutSum (fun C D => letter x D * cubicQ f (g C) h A -
        letter x C * cubicQ f (g D) h A) B := by
  change cubicQ f (fun v => endpoint x (fun Z => g Z v) B) h A = _
  rw [← endpoint_cubicQ_second x f h g B A, endpoint_as_cut]

theorem cubicQ_edge_third (f g : List ℕ → K)
    (h : List ℕ → List ℕ → K) (x : ℕ) (B A : List ℕ) :
    cubicQ f g (edge h x B) A =
      cutSum (fun C D => letter x D * cubicQ f g (h C) A -
        letter x C * cubicQ f g (h D) A) B := by
  change cubicQ f g (fun v => endpoint x (fun Z => h Z v) B) A = _
  rw [← endpoint_cubicQ_third x f g h B A, endpoint_as_cut]

end YMEYM.DiskSineCubicVertex077
