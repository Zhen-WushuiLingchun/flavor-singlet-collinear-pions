import YMEYM.DiskSineClosedMass077

/-! First-word gradient homogeneity of the four local sine-contact kernels.
Each kernel contains exactly three leading-current factors outside the
distinguished singleton, so its grade is the sum of those three block grades. -/
set_option autoImplicit false
namespace YMEYM.DiskSineQuarticGradient077

open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion
open DiskCosineOperators DiskCosineLocal DiskSineQuarticLocal077
open DiskSineQuartic077
open DiskEndpointOperator
open DiskSineQuarticAssembly077 DiskSineContactMass077
open DiskContactCuts DiskContactMulticuts DiskContactQuartic
open DiskDomainCubic DiskSineCandidate074 DiskShufflePrimitive
open DiskPeriodBG CayleyRowIdentity CayleyShuffleSplits
open DiskInsertionQuadratic
open DiskDomainCubic DiskPeriodBG

variable {K : Type*} [Field K]

theorem gradient_add (wt : ℕ → K) (f g : List ℕ → K) (A : List ℕ) :
    gradient wt (fun v => f v + g v) A =
      gradient wt f A + gradient wt g A := by
  unfold gradient
  ring

theorem gradient_sub (wt : ℕ → K) (f g : List ℕ → K) (A : List ℕ) :
    gradient wt (fun v => f v - g v) A =
      gradient wt f A - gradient wt g A := by
  unfold gradient
  ring

theorem gradient_neg (wt : ℕ → K) (f : List ℕ → K) (A : List ℕ) :
    gradient wt (fun v => -f v) A = -gradient wt f A := by
  unfold gradient
  ring

theorem gradient_convolution_grade (wt : ℕ → K)
    (f g : List ℕ → K) (a b : K) (A : List ℕ)
    (hf : gradient wt f = fun v => a * f v)
    (hg : gradient wt g = fun v => b * g v) :
    gradient wt (convolution f g) A =
      (a+b) * convolution f g A := by
  rw [DiskCosineOperators.gradient_convolution, hf, hg]
  simp only [convolution_smul_left, convolution_smul_right]
  ring

theorem gradient_triple_grade (wt : ℕ → K)
    (f g h : List ℕ → K) (a b c : K) (A : List ℕ)
    (hf : gradient wt f = fun v => a * f v)
    (hg : gradient wt g = fun v => b * g v)
    (hh : gradient wt h = fun v => c * h v) :
    gradient wt (tripleProduct f g h) A =
      (a+b+c) * tripleProduct f g h A := by
  have hgh : gradient wt (convolution g h) =
      fun v => (b+c) * convolution g h v :=
    funext (fun v => gradient_convolution_grade wt g h b c v hg hh)
  change gradient wt (convolution f (convolution g h)) A = _
  rw [gradient_convolution_grade wt f (convolution g h)
    a (b+c) A hf hgh]
  change (a+(b+c))*tripleProduct f g h A = _
  ring

theorem kernel0_normal (f g h : List ℕ → K) (A : List ℕ) :
    kernel0 f g h A =
      tripleProduct g f h A + tripleProduct h g f A -
      tripleProduct g h f A - tripleProduct h f g A := by
  unfold kernel0 DiskWordConvolution.commutator tripleProduct
  simp only [
    convolution_sub_left, convolution_sub_right, convolution_assoc]
  ring

theorem kernel1_normal (f g h : List ℕ → K) (A : List ℕ) :
    kernel1 f g h A =
      tripleProduct g h f A - tripleProduct h g f A -
      tripleProduct g f h A + tripleProduct h f g A := by
  unfold kernel1 anti DiskWordConvolution.commutator tripleProduct
  simp only [convolution_add_left, convolution_add_right,
    convolution_sub_left, convolution_sub_right, convolution_assoc]
  ring

theorem kernel2_normal (f g h : List ℕ → K) (A : List ℕ) :
    kernel2 f g h A =
      tripleProduct f g h A - tripleProduct g f h A -
      tripleProduct f h g A + tripleProduct g h f A := by
  unfold kernel2 anti DiskWordConvolution.commutator tripleProduct
  simp only [convolution_add_left, convolution_add_right,
    convolution_sub_left, convolution_sub_right, convolution_assoc]
  ring

theorem kernel3_normal (f g h : List ℕ → K) (A : List ℕ) :
    kernel3 f g h A =
      -tripleProduct f g h A + tripleProduct g f h A +
      tripleProduct f h g A - tripleProduct g h f A := by
  unfold kernel3 DiskWordConvolution.commutator tripleProduct
  simp only [
    convolution_sub_left, convolution_sub_right, convolution_assoc]
  ring

theorem gradient_four_linear (wt : ℕ → K) (d : K)
    (p q r t : List ℕ → K) (cp cq cr ct : K) (A : List ℕ)
    (hp : gradient wt p = fun v => d * p v)
    (hq : gradient wt q = fun v => d * q v)
    (hr : gradient wt r = fun v => d * r v)
    (ht : gradient wt t = fun v => d * t v) :
    gradient wt (fun v => cp*p v+cq*q v+cr*r v+ct*t v) A =
      d * (cp*p A+cq*q A+cr*r A+ct*t A) := by
  have hpA := congrFun hp A
  have hqA := congrFun hq A
  have hrA := congrFun hr A
  have htA := congrFun ht A
  unfold gradient at hpA hqA hrA htA ⊢
  linear_combination cp*hpA + cq*hqA + cr*hrA + ct*htA

theorem gradient_kernel0 (wt : ℕ → K)
    (f g h : List ℕ → K) (a b c : K) (A : List ℕ)
    (hf : gradient wt f = fun v => a * f v)
    (hg : gradient wt g = fun v => b * g v)
    (hh : gradient wt h = fun v => c * h v) :
    gradient wt (kernel0 f g h) A =
      (a+b+c) * kernel0 f g h A := by
  let d : K := a+b+c
  have h1 : gradient wt (tripleProduct g f h) =
      fun v => d * tripleProduct g f h v := by
    funext v
    simpa [d, add_comm, add_left_comm, add_assoc] using
      (gradient_triple_grade wt g f h b a c v hg hf hh)
  have h2 : gradient wt (tripleProduct h g f) =
      fun v => d * tripleProduct h g f v := by
    funext v
    simpa [d, add_comm, add_left_comm, add_assoc] using
      (gradient_triple_grade wt h g f c b a v hh hg hf)
  have h3 : gradient wt (tripleProduct g h f) =
      fun v => d * tripleProduct g h f v := by
    funext v
    simpa [d, add_comm, add_left_comm, add_assoc] using
      (gradient_triple_grade wt g h f b c a v hg hh hf)
  have h4 : gradient wt (tripleProduct h f g) =
      fun v => d * tripleProduct h f g v := by
    funext v
    simpa [d, add_comm, add_left_comm, add_assoc] using
      (gradient_triple_grade wt h f g c a b v hh hf hg)
  calc
    gradient wt (kernel0 f g h) A =
        gradient wt (fun v => tripleProduct g f h v +
          tripleProduct h g f v - tripleProduct g h f v -
          tripleProduct h f g v) A := by
            congr 1
            funext v
            exact kernel0_normal f g h v
    _ = d * (tripleProduct g f h A + tripleProduct h g f A -
          tripleProduct g h f A - tripleProduct h f g A) := by
            convert gradient_four_linear wt d
              (tripleProduct g f h) (tripleProduct h g f)
              (tripleProduct g h f) (tripleProduct h f g)
              1 1 (-1) (-1) A h1 h2 h3 h4 using 1 <;> ring
    _ = (a+b+c) * kernel0 f g h A := by
      rw [kernel0_normal]

theorem gradient_kernel1 (wt : ℕ → K)
    (f g h : List ℕ → K) (a b c : K) (A : List ℕ)
    (hf : gradient wt f = fun v => a * f v)
    (hg : gradient wt g = fun v => b * g v)
    (hh : gradient wt h = fun v => c * h v) :
    gradient wt (kernel1 f g h) A =
      (a+b+c) * kernel1 f g h A := by
  have hk : kernel1 f g h = fun v =>
      tripleProduct g h f v - tripleProduct h g f v -
      tripleProduct g f h v + tripleProduct h f g v :=
    funext (kernel1_normal f g h)
  rw [hk]
  simp only [gradient_add, gradient_sub]
  rw [gradient_triple_grade wt g h f b c a A hg hh hf,
      gradient_triple_grade wt h g f c b a A hh hg hf,
      gradient_triple_grade wt g f h b a c A hg hf hh,
      gradient_triple_grade wt h f g c a b A hh hf hg]
  ring

theorem gradient_kernel2 (wt : ℕ → K)
    (f g h : List ℕ → K) (a b c : K) (A : List ℕ)
    (hf : gradient wt f = fun v => a * f v)
    (hg : gradient wt g = fun v => b * g v)
    (hh : gradient wt h = fun v => c * h v) :
    gradient wt (kernel2 f g h) A =
      (a+b+c) * kernel2 f g h A := by
  have hk : kernel2 f g h = fun v =>
      tripleProduct f g h v - tripleProduct g f h v -
      tripleProduct f h g v + tripleProduct g h f v :=
    funext (kernel2_normal f g h)
  rw [hk]
  simp only [gradient_add, gradient_sub]
  rw [gradient_triple_grade wt f g h a b c A hf hg hh,
      gradient_triple_grade wt g f h b a c A hg hf hh,
      gradient_triple_grade wt f h g a c b A hf hh hg,
      gradient_triple_grade wt g h f b c a A hg hh hf]
  ring

theorem gradient_kernel3 (wt : ℕ → K)
    (f g h : List ℕ → K) (a b c : K) (A : List ℕ)
    (hf : gradient wt f = fun v => a * f v)
    (hg : gradient wt g = fun v => b * g v)
    (hh : gradient wt h = fun v => c * h v) :
    gradient wt (kernel3 f g h) A =
      (a+b+c) * kernel3 f g h A := by
  have hk : kernel3 f g h = fun v =>
      -tripleProduct f g h v + tripleProduct g f h v +
      tripleProduct f h g v - tripleProduct g h f v :=
    funext (kernel3_normal f g h)
  rw [hk]
  simp only [gradient_add, gradient_sub, gradient_neg]
  rw [gradient_triple_grade wt f g h a b c A hf hg hh,
      gradient_triple_grade wt g f h b a c A hg hf hh,
      gradient_triple_grade wt f h g a c b A hf hh hg,
      gradient_triple_grade wt g h f b c a A hg hh hf]
  ring

theorem gradient_four_scalar (wt : ℕ → K)
    (p q r t : List ℕ → K) (cp cq cr ct : K) (A : List ℕ) :
    gradient wt (fun v => cp*p v+cq*q v+cr*r v+ct*t v) A =
      cp*gradient wt p A+cq*gradient wt q A+
      cr*gradient wt r A+ct*gradient wt t A := by
  unfold gradient
  ring

def quarticGradeKernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E H A : List ℕ) : K :=
  letter x C * ((D.map (sp s x)).sum +
      (E.map (sp s x)).sum + (H.map (sp s x)).sum) *
    kernel0 (domainCurrent s D) (domainCurrent s E) (domainCurrent s H) A +
  letter x D * ((C.map (sp s x)).sum +
      (E.map (sp s x)).sum + (H.map (sp s x)).sum) *
    kernel1 (domainCurrent s C) (domainCurrent s E) (domainCurrent s H) A +
  letter x E * ((C.map (sp s x)).sum +
      (D.map (sp s x)).sum + (H.map (sp s x)).sum) *
    kernel2 (domainCurrent s C) (domainCurrent s D) (domainCurrent s H) A +
  letter x H * ((C.map (sp s x)).sum +
      (D.map (sp s x)).sum + (E.map (sp s x)).sum) *
    kernel3 (domainCurrent s C) (domainCurrent s D) (domainCurrent s E) A

theorem gradient_quarticKernel (s : ℕ → ℕ → K) (x : ℕ)
    (C D E H A : List ℕ) :
    gradient (sp s x)
      (quarticKernel (domainCurrent s) x C D E H) A =
      quarticGradeKernel s x C D E H A := by
  have h0 := gradient_kernel0 (sp s x)
    (domainCurrent s D) (domainCurrent s E) (domainCurrent s H)
    (D.map (sp s x)).sum (E.map (sp s x)).sum
    (H.map (sp s x)).sum A
    (funext (gradient_domain s x D))
    (funext (gradient_domain s x E))
    (funext (gradient_domain s x H))
  have h1 := gradient_kernel1 (sp s x)
    (domainCurrent s C) (domainCurrent s E) (domainCurrent s H)
    (C.map (sp s x)).sum (E.map (sp s x)).sum
    (H.map (sp s x)).sum A
    (funext (gradient_domain s x C))
    (funext (gradient_domain s x E))
    (funext (gradient_domain s x H))
  have h2 := gradient_kernel2 (sp s x)
    (domainCurrent s C) (domainCurrent s D) (domainCurrent s H)
    (C.map (sp s x)).sum (D.map (sp s x)).sum
    (H.map (sp s x)).sum A
    (funext (gradient_domain s x C))
    (funext (gradient_domain s x D))
    (funext (gradient_domain s x H))
  have h3 := gradient_kernel3 (sp s x)
    (domainCurrent s C) (domainCurrent s D) (domainCurrent s E)
    (C.map (sp s x)).sum (D.map (sp s x)).sum
    (E.map (sp s x)).sum A
    (funext (gradient_domain s x C))
    (funext (gradient_domain s x D))
    (funext (gradient_domain s x E))
  change gradient (sp s x) (fun v =>
      letter x C * kernel0 (domainCurrent s D) (domainCurrent s E) (domainCurrent s H) v +
      letter x D * kernel1 (domainCurrent s C) (domainCurrent s E) (domainCurrent s H) v +
      letter x E * kernel2 (domainCurrent s C) (domainCurrent s D) (domainCurrent s H) v +
      letter x H * kernel3 (domainCurrent s C) (domainCurrent s D) (domainCurrent s E) v) A = _
  rw [gradient_four_scalar, h0, h1, h2, h3]
  unfold quarticGradeKernel
  ring

theorem gradient_list_sum {α : Type*} (wt : ℕ → K)
    (L : List α) (F : α → List ℕ → K) (A : List ℕ) :
    gradient wt (fun v => (L.map fun p => F p v).sum) A =
      (L.map fun p => gradient wt (F p) A).sum := by
  unfold gradient
  simp only [← List.sum_map_mul_left]

theorem gradient_cutSum (wt : ℕ → K)
    (F : List ℕ → List ℕ → List ℕ → K) (B A : List ℕ) :
    gradient wt (fun v => cutSum (fun C D => F C D v) B) A =
      cutSum (fun C D => gradient wt (F C D) A) B := by
  exact gradient_list_sum wt (cuts B) (fun p => F p.1 p.2) A

theorem gradient_triSum (wt : ℕ → K)
    (F : List ℕ → List ℕ → List ℕ → List ℕ → K) (B A : List ℕ) :
    gradient wt (fun v => triSum (fun C D E => F C D E v) B) A =
      triSum (fun C D E => gradient wt (F C D E) A) B := by
  unfold triSum
  rw [gradient_cutSum]
  apply cutSum_congr
  intro C D _
  exact gradient_cutSum wt (F C) D A

theorem gradient_quadSum (wt : ℕ → K)
    (F : List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → K)
    (B A : List ℕ) :
    gradient wt (fun v => quadSum (fun C D E H => F C D E H v) B) A =
      quadSum (fun C D E H => gradient wt (F C D E H) A) B := by
  unfold quadSum
  rw [gradient_cutSum]
  apply cutSum_congr
  intro C D _
  exact gradient_triSum wt (F C) D A

theorem gradient_actual_higher_remainder (s : ℕ → ℕ → K)
    (x : ℕ) (B A : List ℕ) :
    gradient (sp s x) (fun v =>
      higherSineContact s x B v -
      bracketSum (domainCurrent s) (sineContact s x) B v -
      bracketSum (sineContact s x) (domainCurrent s) B v) A =
      quadSum (fun C D E H => quarticGradeKernel s x C D E H A) B := by
  have hh : (fun v => higherSineContact s x B v -
      bracketSum (domainCurrent s) (sineContact s x) B v -
      bracketSum (sineContact s x) (domainCurrent s) B v) =
      fun v => quadSum (fun C D E H =>
        quarticKernel (domainCurrent s) x C D E H v) B :=
    funext (actual_higher_remainder s x B)
  rw [hh, gradient_quadSum]
  apply quadSum_congr
  intro C D E H _
  exact gradient_quarticKernel s x C D E H A

end YMEYM.DiskSineQuarticGradient077
