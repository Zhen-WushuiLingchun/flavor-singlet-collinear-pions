import YMEYM.DiskSineQuarticLocal077
import YMEYM.DiskContactQuartic

/-! The prefix-weighted insertion defect of the actual sixteen-term quartic
vertex.  No desired sine identity is an input. -/
set_option autoImplicit false
namespace YMEYM.DiskSineQuarticVertex077

open DiskShufflePrimitive DiskWordConvolution DiskSineProductInsertion
open DiskSineQuarticLocal077 DiskSineSource074 DiskCosineOperators
open DiskCosineEndpointCuts DiskCosineQuartic DiskDomainQuartic
open DiskDomainCubic DiskPeriodBG DiskLeadingInsertion
open DiskCosineLocal DiskWeightedInsertion DiskEndpointOperator
open DiskContactCuts DiskContactMulticuts DiskInsertionQuadratic
open DiskContactVertices

variable {K : Type*} [Field K]

def fourth (f g h j : List ℕ → K) (A : List ℕ) : K :=
  convolution f (tripleProduct g h j) A

theorem tripleProduct_fun (f g h : List ℕ → K) :
    tripleProduct f g h = convolution f (convolution g h) := rfl

theorem convolution_smul_left_fun (c : K) (f g : List ℕ → K) :
    convolution (fun v => c * f v) g =
      fun v => c * convolution f g v :=
  funext (convolution_smul_left c f g)

theorem convolution_smul_right_fun (c : K) (f g : List ℕ → K) :
    convolution f (fun v => c * g v) =
      fun v => c * convolution f g v :=
  funext (convolution_smul_right c f g)

theorem convolution_zero_left_fun (f : List ℕ → K) :
    convolution (fun _ => (0:K)) f = fun _ => 0 :=
  funext (convolution_zero_left f)

theorem convolution_zero_right_fun (f : List ℕ → K) :
    convolution f (fun _ => (0:K)) = fun _ => 0 :=
  funext (convolution_zero_right f)

def quarticPoly (f g h j : List ℕ → K) (A : List ℕ) : K :=
  fourth f g j h A - fourth f g h j A +
  fourth f h g j A - fourth f j g h A +
  fourth g f h j A - fourth g f j h A -
  fourth g h f j A + fourth g j f h A -
  fourth h f j g A + fourth h g j f A +
  fourth h j f g A - fourth h j g f A +
  fourth j f h g A - fourth j g h f A -
  fourth j h f g A + fourth j h g f A

theorem quartic_poly_actual (s : ℕ → ℕ → K) (C D E H A : List ℕ) :
    quarticDomainVertex s C D E H A =
      quarticPoly (domainCurrent s C) (domainCurrent s D)
        (domainCurrent s E) (domainCurrent s H) A := by
  rfl

theorem weighted_quartic_poly (wt : ℕ → K) (x : ℕ)
    (f g h j : List ℕ → K) (a b c d : K) (A : List ℕ)
    (hf : Primitive f) (hg : Primitive g)
    (hh : Primitive h) (hj : Primitive j)
    (hfa : gradient wt f = fun v => a * f v)
    (hgb : gradient wt g = fun v => b * g v)
    (hhc : gradient wt h = fun v => c * h v)
    (hjd : gradient wt j = fun v => d * j v) :
    weighted wt x (quarticPoly f g h j) A =
      quarticPoly (weighted wt x f) g h j A +
      quarticPoly f (weighted wt x g) h j A +
      quarticPoly f g (weighted wt x h) j A +
      quarticPoly f g h (weighted wt x j) A +
      f [x] * weightedSlot0 b c d g h j A +
      g [x] * weightedSlot1 a c d f h j A +
      h [x] * weightedSlot2 a b d f g j A +
      j [x] * weightedSlot3 a b c f g h A := by
  unfold quarticPoly fourth
  simp only [weighted_add, weighted_sub]
  rw [weighted_four wt x f g j h hg hj hh,
    weighted_four wt x f g h j hg hh hj,
    weighted_four wt x f h g j hh hg hj,
    weighted_four wt x f j g h hj hg hh,
    weighted_four wt x g f h j hf hh hj,
    weighted_four wt x g f j h hf hj hh,
    weighted_four wt x g h f j hh hf hj,
    weighted_four wt x g j f h hj hf hh,
    weighted_four wt x h f j g hf hj hg,
    weighted_four wt x h g j f hg hj hf,
    weighted_four wt x h j f g hj hf hg,
    weighted_four wt x h j g f hj hg hf,
    weighted_four wt x j f h g hf hh hg,
    weighted_four wt x j g h f hg hh hf,
    weighted_four wt x j h f g hh hf hg,
    weighted_four wt x j h g f hh hg hf]
  simp only [hfa, hgb, hhc, hjd,
    weightedSlot0, weightedSlot1, weightedSlot2, weightedSlot3,
    tripleProduct_fun, convolution_smul_left_fun, convolution_smul_right_fun,
    convolution_smul_left, convolution_smul_right]
  ring

theorem actual_quartic_source_vertex (s : ℕ → ℕ → K) (x : ℕ)
    (C D E H A : List ℕ)
    (hC : Regular s C) (hD : Regular s D)
    (hE : Regular s E) (hH : Regular s H) :
    quarticSource s x C D E H A =
      quarticPoly (edge (domainCurrent s) x C) (domainCurrent s D)
        (domainCurrent s E) (domainCurrent s H) A +
      quarticPoly (domainCurrent s C) (edge (domainCurrent s) x D)
        (domainCurrent s E) (domainCurrent s H) A +
      quarticPoly (domainCurrent s C) (domainCurrent s D)
        (edge (domainCurrent s) x E) (domainCurrent s H) A +
      quarticPoly (domainCurrent s C) (domainCurrent s D)
        (domainCurrent s E) (edge (domainCurrent s) x H) A +
      letter x C * weightedSlot0 (D.map (sp s x)).sum
        (E.map (sp s x)).sum (H.map (sp s x)).sum
        (domainCurrent s D) (domainCurrent s E) (domainCurrent s H) A +
      letter x D * weightedSlot1 (C.map (sp s x)).sum
        (E.map (sp s x)).sum (H.map (sp s x)).sum
        (domainCurrent s C) (domainCurrent s E) (domainCurrent s H) A +
      letter x E * weightedSlot2 (C.map (sp s x)).sum
        (D.map (sp s x)).sum (H.map (sp s x)).sum
        (domainCurrent s C) (domainCurrent s D) (domainCurrent s H) A +
      letter x H * weightedSlot3 (C.map (sp s x)).sum
        (D.map (sp s x)).sum (E.map (sp s x)).sum
        (domainCurrent s C) (domainCurrent s D) (domainCurrent s E) A := by
  rw [← weighted_quartic_vertex]
  change weighted (sp s x) x
    (quarticPoly (domainCurrent s C) (domainCurrent s D)
      (domainCurrent s E) (domainCurrent s H)) A = _
  rw [weighted_quartic_poly (sp s x) x _ _ _ _
    (C.map (sp s x)).sum (D.map (sp s x)).sum
    (E.map (sp s x)).sum (H.map (sp s x)).sum A
    (domainCurrent_primitive s C) (domainCurrent_primitive s D)
    (domainCurrent_primitive s E) (domainCurrent_primitive s H)
    (funext (gradient_domain s x C)) (funext (gradient_domain s x D))
    (funext (gradient_domain s x E)) (funext (gradient_domain s x H))]
  simp only [funext (fun v => weighted_domain s x C v hC),
    funext (fun v => weighted_domain s x D v hD),
    funext (fun v => weighted_domain s x E v hE),
    funext (fun v => weighted_domain s x H v hH),
    domain_singleton]
  rfl

theorem endpoint_convolution_parameter_left (x : ℕ)
    (f : List ℕ → List ℕ → K) (g : List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => convolution (f Z) g A) C =
      convolution (fun v => endpoint x (fun Z => f Z v) C) g A := by
  unfold convolution
  rw [endpoint_cutSum_parameter]
  apply cutSum_congr
  intro U V _
  calc
    endpoint x (fun Z => f Z U * g V) C =
        endpoint x (fun Z => g V * f Z U) C := by
          congr 1
          funext Z
          ring
    _ = g V * endpoint x (fun Z => f Z U) C := endpoint_mul x (g V) _ C
    _ = endpoint x (fun Z => f Z U) C * g V := by ring

theorem endpoint_convolution_parameter_right (x : ℕ)
    (f : List ℕ → K) (g : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => convolution f (g Z) A) C =
      convolution f (fun v => endpoint x (fun Z => g Z v) C) A := by
  unfold convolution
  rw [endpoint_cutSum_parameter]
  apply cutSum_congr
  intro U V _
  exact endpoint_mul x (f U) (fun Z => g Z V) C

theorem endpoint_fourth_first (x : ℕ)
    (f : List ℕ → List ℕ → K) (g h j : List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => fourth (f Z) g h j A) C =
      fourth (fun v => endpoint x (fun Z => f Z v) C) g h j A := by
  exact endpoint_convolution_parameter_left x f (tripleProduct g h j) C A

theorem endpoint_fourth_second (x : ℕ)
    (f h j : List ℕ → K) (g : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => fourth f (g Z) h j A) C =
      fourth f (fun v => endpoint x (fun Z => g Z v) C) h j A := by
  unfold fourth
  rw [endpoint_convolution_parameter_right]
  congr 1
  funext v
  exact endpoint_convolution_parameter_left x g (convolution h j) C v

theorem endpoint_fourth_third (x : ℕ)
    (f g j : List ℕ → K) (h : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => fourth f g (h Z) j A) C =
      fourth f g (fun v => endpoint x (fun Z => h Z v) C) j A := by
  unfold fourth
  rw [endpoint_convolution_parameter_right]
  congr 1
  funext v
  change endpoint x (fun Z => convolution g (convolution (h Z) j) v) C =
    convolution g (convolution (fun w => endpoint x (fun Z => h Z w) C) j) v
  rw [endpoint_convolution_parameter_right]
  congr 1
  funext w
  exact endpoint_convolution_parameter_left x h j C w

theorem endpoint_fourth_fourth (x : ℕ)
    (f g h : List ℕ → K) (j : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => fourth f g h (j Z) A) C =
      fourth f g h (fun v => endpoint x (fun Z => j Z v) C) A := by
  unfold fourth
  rw [endpoint_convolution_parameter_right]
  congr 1
  funext v
  change endpoint x (fun Z => convolution g (convolution h (j Z)) v) C =
    convolution g (convolution h (fun w => endpoint x (fun Z => j Z w) C)) v
  rw [endpoint_convolution_parameter_right]
  congr 1
  funext w
  exact endpoint_convolution_parameter_right x h j C w

theorem endpoint_quartic_first (x : ℕ)
    (f : List ℕ → List ℕ → K) (g h j : List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => quarticPoly (f Z) g h j A) C =
      quarticPoly (fun v => endpoint x (fun Z => f Z v) C) g h j A := by
  unfold quarticPoly
  simp only [endpoint_add, endpoint_sub, endpoint_fourth_first,
    endpoint_fourth_second, endpoint_fourth_third, endpoint_fourth_fourth]

theorem endpoint_quartic_second (x : ℕ)
    (f h j : List ℕ → K) (g : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => quarticPoly f (g Z) h j A) C =
      quarticPoly f (fun v => endpoint x (fun Z => g Z v) C) h j A := by
  unfold quarticPoly
  simp only [endpoint_add, endpoint_sub, endpoint_fourth_first,
    endpoint_fourth_second, endpoint_fourth_third, endpoint_fourth_fourth]

theorem endpoint_quartic_third (x : ℕ)
    (f g j : List ℕ → K) (h : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => quarticPoly f g (h Z) j A) C =
      quarticPoly f g (fun v => endpoint x (fun Z => h Z v) C) j A := by
  unfold quarticPoly
  simp only [endpoint_add, endpoint_sub, endpoint_fourth_first,
    endpoint_fourth_second, endpoint_fourth_third, endpoint_fourth_fourth]

theorem endpoint_quartic_fourth (x : ℕ)
    (f g h : List ℕ → K) (j : List ℕ → List ℕ → K)
    (C A : List ℕ) :
    endpoint x (fun Z => quarticPoly f g h (j Z) A) C =
      quarticPoly f g h (fun v => endpoint x (fun Z => j Z v) C) A := by
  unfold quarticPoly
  simp only [endpoint_add, endpoint_sub, endpoint_fourth_first,
    endpoint_fourth_second, endpoint_fourth_third, endpoint_fourth_fourth]

theorem quartic_allcuts (s : ℕ → ℕ → K) (B A : List ℕ) :
    quartPart (phi s) A B =
      quadSum (fun C D E H =>
        quarticPoly (domainCurrent s C) (domainCurrent s D)
          (domainCurrent s E) (domainCurrent s H) A) B := by
  rw [quartic_domain]
  symm
  have hn : domainCurrent s [] = (fun _ => (0:K)) :=
    funext (DiskCosineLinear.domain_empty s)
  rw [quadSum_decomp]
  · rfl
  · intro U V W
    simp [quarticPoly, fourth, hn, tripleProduct_fun,
      convolution_zero_left_fun, convolution_zero_right_fun,
      convolution_zero_left, convolution_zero_right]
  · intro U V W
    simp [quarticPoly, fourth, hn, tripleProduct_fun,
      convolution_zero_left_fun, convolution_zero_right_fun,
      convolution_zero_left, convolution_zero_right]
  · intro U V W
    simp [quarticPoly, fourth, hn, tripleProduct_fun,
      convolution_zero_left_fun, convolution_zero_right_fun,
      convolution_zero_left, convolution_zero_right]
  · intro U V W
    simp [quarticPoly, fourth, hn, tripleProduct_fun,
      convolution_zero_left_fun, convolution_zero_right_fun,
      convolution_zero_left, convolution_zero_right]

theorem endpoint_quartic_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    endpoint x (fun Z => quartPart (phi s) A Z) B =
      quadSum (fun C D E H =>
        quarticPoly (edge (domainCurrent s) x C) (domainCurrent s D)
          (domainCurrent s E) (domainCurrent s H) A +
        quarticPoly (domainCurrent s C) (edge (domainCurrent s) x D)
          (domainCurrent s E) (domainCurrent s H) A +
        quarticPoly (domainCurrent s C) (domainCurrent s D)
          (edge (domainCurrent s) x E) (domainCurrent s H) A +
        quarticPoly (domainCurrent s C) (domainCurrent s D)
          (domainCurrent s E) (edge (domainCurrent s) x H) A) B := by
  have hq : (fun Z => quartPart (phi s) A Z) =
      (fun Z => quadSum (fun C D E H =>
        quarticPoly (domainCurrent s C) (domainCurrent s D)
          (domainCurrent s E) (domainCurrent s H) A) Z) :=
    funext (fun Z => quartic_allcuts s Z A)
  rw [hq, endpoint_quadSum]
  simp only [endpoint_quartic_first, endpoint_quartic_second,
    endpoint_quartic_third, endpoint_quartic_fourth,
    ← DiskCosineQuartic.quadSum_add]
  rfl

theorem weighted_quartic_allcuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    weighted (sp s x) x (fun w => quartPart (phi s) w B) A =
      quadSum (fun C D E H => quarticSource s x C D E H A) B := by
  have hq : (fun w => quartPart (phi s) w B) =
      (fun w => quadSum (fun C D E H =>
        quarticDomainVertex s C D E H w) B) := by
    funext w
    rw [quartic_allcuts]
    simp only [quartic_poly_actual]
  rw [hq, weighted_quadSum_parameter]
  congr 1
  funext C D E H
  exact weighted_quartic_vertex s x C D E H A

theorem quartic_source_defect (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    weighted (sp s x) x (fun w => quartPart (phi s) w B) A -
      endpoint x (fun Z => quartPart (phi s) A Z) B =
      quadSum (fun C D E H =>
        letter x C * weightedSlot0 (D.map (sp s x)).sum
          (E.map (sp s x)).sum (H.map (sp s x)).sum
          (domainCurrent s D) (domainCurrent s E) (domainCurrent s H) A +
        letter x D * weightedSlot1 (C.map (sp s x)).sum
          (E.map (sp s x)).sum (H.map (sp s x)).sum
          (domainCurrent s C) (domainCurrent s E) (domainCurrent s H) A +
        letter x E * weightedSlot2 (C.map (sp s x)).sum
          (D.map (sp s x)).sum (H.map (sp s x)).sum
          (domainCurrent s C) (domainCurrent s D) (domainCurrent s H) A +
        letter x H * weightedSlot3 (C.map (sp s x)).sum
          (D.map (sp s x)).sum (E.map (sp s x)).sum
          (domainCurrent s C) (domainCurrent s D) (domainCurrent s E) A) B := by
  rw [weighted_quartic_allcuts, endpoint_quartic_allcuts,
    ← DiskCosineQuartic.quadSum_sub]
  apply DiskContactQuartic.quadSum_congr
  intro C D E H he
  have hr' : Regular s (C++D++E++H) := by simpa only [he] using hr
  have hC : Regular s C := regular_sublist s hr'
    ((List.sublist_append_left C D).trans
      ((List.sublist_append_left (C++D) E).trans
        (List.sublist_append_left (C++D++E) H)))
  have hD : Regular s D := regular_sublist s hr'
    ((List.sublist_append_right C D).trans
      ((List.sublist_append_left (C++D) E).trans
        (List.sublist_append_left (C++D++E) H)))
  have hE : Regular s E := regular_sublist s hr'
    ((List.sublist_append_right (C++D) E).trans
      (List.sublist_append_left (C++D++E) H))
  have hH : Regular s H := regular_sublist s hr'
    (List.sublist_append_right (C++D++E) H)
  rw [actual_quartic_source_vertex s x C D E H A hC hD hE hH]
  ring

end YMEYM.DiskSineQuarticVertex077
